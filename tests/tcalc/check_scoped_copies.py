#!/usr/bin/env python3
"""Replay an authored binding frame whose copied body has a multi-step image."""

import argparse
import json
import os
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import display, execute, forms

FIXTURE = Path(__file__).with_name("scoped_copies.module").resolve()
BUDGET = 50000
COPY = r'("Copy" "\"Both\"(^a.?f[a],^b.?f[b])")'


def source(name, outer="u", inner="x", nested=False):
    body = f'("Copy" ({inner}. ("{name}" {outer} {inner})))'
    if nested:
        body = f'("Copy" ({inner}. {body}))'
    return f'("Outer" ({outer}. {body}))'


def receiving(name):
    return f'("Outer" (u. ("Both" (v. ("{name}" u v)) (w. ("{name}" u w)))))'


def check(binary, program, claim, status="checked"):
    [reply] = execute(binary, program, f"(check-proof {claim})", BUDGET)
    assert reply.startswith(f"(proof {status} "), (claim, reply)
    return reply


def change(value, old, new):
    assert old in value and new != old, old
    return value.replace(old, new, 1)


def challenge(binary, program, proof, work):
    # The outer result stays fixed even for the disconnected path.
    cases = {
        "domain": ('(sorts "U" "T")', '(sorts "U" "U")'),
        "index": ('(step "T" ("Start" ^1 ^0)', '(step "T" ("Start" ^0 ^0)'),
        "middle": ('("Mid" ^1 ^0)', '("End" ^1 ^0)'),
        "occurrence": ('(rewrite "Lift" (at 0 0)', '(rewrite "Lift" (at 0 0 1 0)'),
        "parent": ('(rewrite "First" (at)', '(rewrite "Last" (at)'),
    }
    for key, (old, new) in cases.items():
        bad = change(proof, old, new)
        assert forms(bad)[0][:5] == forms(proof)[0][:5]
        print(key, check(binary, program, bad, "invalid-witness"))
        (work / f"bad-{key}.proof").write_text(bad + "\n")

    # Each part is a valid proof in isolation, including the last one.
    # Appending the last step twice makes just the second join invalid.
    [tree] = forms(proof)
    witness, first, last = tree[-1]
    check(binary, program, display(first))
    check(binary, program, display(last))
    repeated = display((*tree[:-1], (witness, first, last, last)))
    print("disconnected", check(binary, program, repeated, "invalid-witness"))
    (work / "bad-disconnected.proof").write_text(repeated + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--baseline", action="store_true", help="expect the earlier context-image failure")
    mode.add_argument("--replay", action="store_true", help="recompile the receiver and replay saved evidence")
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    # Compare each executable with its own checkout, including the public ./cetta.
    executable = binary
    if binary == Path(__file__).resolve().with_name("record_calls.py"):
        executable = Path(os.environ["OBSERVED_CETTA"]).resolve(strict=True)
    root = executable.parent.parent if executable.parent.name == "runtime" else executable.parent
    lib = (root / "lib/tcalc_gslt_ind.metta").resolve(strict=True)
    opening = f'!(import! &self {json.dumps(str(lib))})\n'

    def batch(label, commands):
        driver = work / f"{label}.metta"
        driver.write_text(opening + "\n".join(commands) + "\n")
        loaded, *answers = run(binary, driver).splitlines()
        assert loaded == "true" and len(commands) == len(answers), answers
        return answers

    def compile_stage(module, name, label):
        path = work / f"{label}.tcalc"
        [line] = batch(f"compile-{label}", [compile_theory(module, name, path)])
        assert line.startswith(f'(compiled "{name}" '), line
        return path.read_text()

    def carry(module, claim, budget=BUDGET, extra=""):
        file = json.dumps(str(module))
        action = f'(interpret (sorts) (operators {COPY} {extra}) (judgments))'
        return (f'!(ind:carry path (stage {file} "Source") '
                f'(LCons (to (stage {file} "Target") {action}) LNil) {claim} LNil "budget={budget}")')

    def validate(answer, label, program, expected):
        [row] = forms(answer)
        assert row[0] == "Arrived", (label, answer)
        proof = display(row[-1])
        rules = re.findall(r'\(rewrite "([^"]+)"', proof)
        assert rules == expected, (label, rules, proof)
        print(label, rules, check(binary, program, proof))
        (work / f"{label}.proof").write_text(proof + "\n")
        return proof

    target = compile_stage(FIXTURE, "Target", "receiver")
    if args.replay:
        proof = (work / "two.proof").read_text().strip()
        print("saved image", check(binary, target, proof))
        challenge(binary, target, proof, work)
        return

    original = compile_stage(FIXTURE, "Source", "sender")
    claims = []
    for outer, inner, nested in [("u", "x", False), ("a", "b", False), ("u", "x", True)]:
        left, right = (source(name, outer, inner, nested) for name in ("Start", "End"))
        place = "0 0 0 0 0 0" if nested else "0 0 0 0"
        claim = f'(prove "T" {left} ~> {right} (witness (rewrite "Move" (at {place}) {right})))'
        check(binary, original, claim)
        claims.append(claim)
    (work / "source.proof").write_text(claims[0] + "\n")

    # Obtain evidence from the target without the transporter or any of
    # its outputs. A single firing cannot reach the requested endpoint.
    goal = f'(prove "T" {receiving("Start")} ~>* {receiving("End")})'
    witness, status = execute(binary, target, goal, BUDGET)
    assert status.startswith("(proof proved "), status
    independent = f"{goal[:-1]} {witness})"
    check(binary, target, independent)
    (work / "independent.proof").write_text(independent + "\n")
    [short] = execute(binary, target, goal.replace("~>*", "~>"), BUDGET)
    assert short.startswith("(proof refused "), short
    print("receiving path", status, "one firing", short)
    if args.baseline:
        [answer] = batch("baseline", [carry(FIXTURE, claims[0])])
        assert answer == '(TransportPending context-image "Inside")', answer
        print(answer)
        return

    pending, two, alpha, shadow = batch("transport", [carry(FIXTURE, claims[0], 1)] +
                                       [carry(FIXTURE, c) for c in claims])
    assert pending.startswith("(TransportPending "), pending
    print("budget 1", pending)
    actions = ["Lift", "First", "Lift", "Last"]
    proof = validate(two, "two", target, actions)
    assert forms(proof)[0][-1] == forms(independent)[0][-1]
    assert proof.count('(scope (sorts "U" "T") (lam (lam (step "T"') == 2
    assert proof.count('(rewrite "Lift" (at 0 0)') == 2
    renamed = validate(alpha, "renamed", target, actions)
    assert forms(renamed)[0][-1] == forms(proof)[0][-1]
    nested = validate(shadow, "shadow", target, ["Lift", "Lift", "First", "Lift", "Lift", "Last"])
    assert nested.count('(scope (sorts "U" "T" "T")') == 2
    assert '("Start" ^2 ^0)' in nested
    challenge(binary, target, proof, work)

    # Keep the source, binder and copying operation fixed and vary the
    # grade of the receiving evidence.
    text = FIXTURE.read_text()
    first = 'First . u:U, x:T |- "Start"(u,x) ~> "Mid"(u,x);'
    last = 'Last . u:U, x:T |- "Mid"(u,x) ~> "End"(u,x);'
    bridge = '} Equations { Bridge . u:U, x:T |- "Start"(u,x) = "Mid"(u,x);'
    variants = [
        ("one", text.replace(first, first.replace("Mid", "End")).replace(last, ""), "", ["Lift", "First"]),
        ("empty", text.replace(first, "").replace(last, ""), r'("End" "\"Start\"(u,x)")', []),
        ("conversion", text.replace(first, bridge.replace("Mid", "End")).replace(last, ""), "", []),
        ("mixed", text.replace(first, bridge + " } Rewrites {"), "", ["Lift", "Last"]),
        ("path", text.replace("scopedStep", "scopedPath"), "", ["Lift", "First", "Last"]),
    ]
    for label, document, extra, rules in variants:
        module = work / f"{label}.module"
        module.write_text(document)
        receiver = compile_stage(module, "Target", label)
        [answer] = batch(f"carry-{label}", [carry(module, claims[0], extra=extra)])
        proof = validate(answer, label, receiver, rules)
        if label == "empty":
            assert forms(proof)[0][-1] == ("witness",)
        if label in ("conversion", "mixed"):
            assert proof.count('(forward "Bridge"') == 2
            assert '(forward "Bridge" (at 0 0 1 0)' in proof
            wrong = change(proof, '(forward "Bridge" (at 0 0 0 0)', '(forward "Bridge" (at 0 0 1 0)')
            print("copy selection", check(binary, receiver, wrong, "invalid-witness"))


if __name__ == "__main__":
    main()
