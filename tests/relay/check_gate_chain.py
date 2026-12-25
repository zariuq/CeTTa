#!/usr/bin/env python3
"""Compare six pure gate decisions, then check what their explanations say."""
import argparse
from itertools import product
from pathlib import Path
import subprocess

from conformance import Relay

POLICY = """(= (allow $x) True)
(= (blocked $x) False)
(= (policy () $x) True)
(= (policy (gate $f $gs) $x) (if ($f $x) (policy $gs $x) False))"""

DECLS = """(: Request Type)
(: draft Request)
(: send Request)
(: Policy Type)
(: original Policy)
(: changed Policy)
(: Objection (-> Request Policy Type))
(: old (Objection send original))
(: replay (-> (: $ctx Request) (: $p Policy) (: $e (Objection $ctx $p)) Bool))
(= (replay $ctx $p $e) True)"""


def simple(flags):
    seq = "()"
    for bit in reversed(flags):
        seq = f"(gate {'allow' if bit else 'blocked'} {seq})"
    return f"!(policy {seq} request)"


def run(binary, options, text, want):
    result = subprocess.run([binary, *options, "-e", text], capture_output=True, text=True, timeout=60)
    if result.returncode or result.stdout.splitlines() != want:
        raise AssertionError((options, result.returncode, result.stdout[-500:], result.stderr[-250:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    inputs = list(product((False, True), repeat=6))
    program = "\n".join([POLICY, *map(simple, inputs)])
    verdicts = [all(row) for row in inputs]
    he = ["--lang", "he", "--profile", "he-dtt"]
    run(binary, ["--lang", "petta"], program, [str(v).lower() for v in verdicts])
    for options in (he, ["--lang", "relay"]):
        run(binary, options, program, [f"[{v}]" for v in verdicts])

    # One shared response vs two independent samples. Ask each dialect
    # to do the same ordinary job before comparing the checked program.
    diagonal = """(= (combine pass pass) draft)
(= (combine pass veto) send)
(= (combine veto pass) send)
(= (combine veto veto) draft)
(= (reply) (superpose (pass veto)))
!(let $r (reply) (combine $r $r))
!(combine (reply) (reply))"""
    run(binary, ["--lang", "petta"], diagonal, ["draft"] * 3 + ["send", "send", "draft"])
    expected = ["[draft, draft]", "[draft, send, send, draft]"]
    run(binary, he, diagonal, expected)
    run(binary, ["--lang", "relay"], diagonal.replace("(superpose (pass veto))", "(amb pass veto)"),
        expected)

    # The HE-DTT client checks its indexed premise; the caller
    # supplies the inhabitants as declarations, not checked bodies.
    for ctx, policy in [("send", "original"), ("draft", "original"), ("send", "changed")]:
        call = f"(replay {ctx} {policy} old)"
        want = "[True]" if (ctx, policy) == ("send", "original") else (
            f"[(Error {call} (BadArgType 3 (Objection {ctx} {policy}) (Objection send original)))]")
        run(binary, he, f"{DECLS}\n!{call}", [want])

    # A separate, checked Relay program receives functions as
    # arguments. Demand both the vote and the earliest objection.
    r = Relay(binary)
    for gates in inputs:
        seq = "(nil (Pi s Nat Vote))"
        for gate in reversed(gates):
            value = "pass" if gate else "veto"
            seq = f"(cons (Pi s Nat Vote) (fn s {value}) {seq})"
        result = "policy::pass" if all(gates) else "policy::veto"
        explanation = "Allowed" if all(gates) else f"(Blocked {gates.index(False) + 1})"
        r.check("!(import! &self lists (cons nil)) !(import! &self policy) "
                "!(import! &self policy (decide pass veto Vote)) "
                f"!(Ref decide Nat zero {seq}) !(policy:review Nat zero (quote {seq}))", "()", "()", "()", result, explanation)
    print("PASS 64 decisions in each of PeTTa, HE-DTT and Relay; "
          "shared and independent replies; three HE-DTT premise checks; 64 checked Relay votes and earliest explanations")


if __name__ == "__main__":
    main()
