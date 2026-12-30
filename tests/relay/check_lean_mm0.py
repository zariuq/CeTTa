#!/usr/bin/env python3
"""Replay source-bound receipts, distinguishing theorem labels and cited names."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "lean"))
from perf_ladder import NDJSONBuilder


def export(*, dependency="first", root="second", display="x", inline=False, wrong_body=False):
    b = NDJSONBuilder()
    P, x, h = b.sort(0), b.bvar(1), b.bvar(0)
    statement = b.pi(display, P, b.pi("h", h, x))
    proof = b.lam(display, P, b.lam("h", h, x if wrong_body else h))
    b.add_thm(dependency, statement, proof)
    b.add_thm(root, statement, proof if inline else b.const(dependency))
    return b.encode()


def conditional():
    b = NDJSONBuilder()
    statement = b.pi("p", b.sort(0), b.pi("h", b.bvar(0), b.bvar(1)))
    b._emit({"axiom": {"name": b.name("premise"), "levelParams": [],
                       "type": statement, "isUnsafe": False}})
    b.add_thm("conditional", statement, b.const("premise"))
    return b.encode()


def doc(path):
    data = path.read_bytes()
    return f'(Document "{sha256(data).hexdigest()}" {len(data)})'

def check(binary, work):
    def run(*args):
        proc = subprocess.run([binary, *args], capture_output=True, timeout=60, env=env)
        if proc.returncode or proc.stderr:
            raise AssertionError((args, proc.returncode, proc.stdout[:300], proc.stderr[:300]))
        return proc.stdout.decode().splitlines()

    env = dict(os.environ, PATH="")
    for key in ("CETTA_CHECK", "CETTA_CHECK_REPORT"):
        env.pop(key, None)
    shape = {"source": {}, "alpha": {"display": "z"}, "final": {"root": "third"},
             "dependency": {"dependency": "changed"}, "inline": {"inline": True}}
    docs = {}
    proofs = {}
    for label, kwargs in shape.items():
        path = work / (label + ".ndjson")
        path.write_bytes(export(**kwargs))
        docs[label] = path
        proof = work / (label + ".mmb")
        run("--lang", "lean", "--emit-mmb", proof, path)
        proofs[label] = proof
    assumption = work / "conditional.ndjson"
    assumption.write_bytes(conditional())
    attached = assumption.with_suffix(".mmb")
    run("--lang", "lean", "--profile", "open", "--emit-mmb", attached, assumption)
    mmb = proofs["source"]
    for name in shape:
        if (proofs[name].read_bytes() == mmb.read_bytes()) != (name in ("source", "alpha", "final")):
            raise AssertionError(("proof identity", name))
    if proofs["final"].with_suffix(".mm0").read_bytes() == mmb.with_suffix(".mm0").read_bytes():
        raise AssertionError("renamed root disappeared from the public specification")
    short = work / "early.mmb"
    short.write_bytes(mmb.read_bytes()[:-7])
    inputs = {**docs, "conditional": assumption, "attached": attached,
              "export": docs["source"], "proof": mmb, "short": short,
              "other": proofs["dependency"], "alternate": proofs["inline"],
              "spec": mmb.with_suffix(".mm0"), "new": proofs["dependency"].with_suffix(".mm0")}
    grants = [s for name, path in inputs.items() for s in ("--relay-input", name, path)]
    hashes = [sha256((ROOT / "lib/proof" / file).read_bytes()).hexdigest()
              for file in ("Lean.mm0", "Lean.mmb")]
    basis = '(Basis "{}" "{}")'.format(*hashes)
    example = (ROOT / "examples/relay/receipt_replay.metta").read_text()
    script = example + """
!(lean:replay &alpha &proof standard)
!(lean:replay &final &proof standard)
!(lean:replay &dependency &proof standard)
!(lean:replay &source &other standard)
!(lean:replay &dependency &other standard)
!(lean:replay &inline &proof standard)
!(lean:replay &inline &alternate standard)
!(lean:replay &source &short standard)
!(lean:check-receipt &source &proof fast)
!(lean:check-receipt "missing" &proof)
!(lean:check-receipt &source "missing")
!(lean:live)
!(import-as! &self mm0kernel mm0)
!(mm0:check-mmb &proof &spec)
!(mm0:check-mmb &other &new)
!(lean:replay-for &source &proof standard "second")
!(lean:replay-for &final &proof standard "second")
!(lean:replay-for &dependency &proof standard "second")
!(lean:replay-for &final &proof standard "third")
!(lean:check-receipt &conditional &attached open)
!(lean:check-receipt &conditional &attached standard)
!(lean:check-receipt &conditional &attached sealed)
!(lean:check-receipt &conditional &attached open)
"""
    def accepted(line, name, proof):
        root = shape[name].get("root", "second")
        prefix = f'[(Evidence {doc(docs[name])} {doc(proof)} {basis} "standard" '
        pattern = (re.escape(prefix + f'(Checked (Root "{root}") ') +
                   r'\(Statement "([0-9a-f]{16})"\) \(Proof "([0-9a-f]{16})"\) ' +
                   re.escape('(Declarations 2) (Axioms ())))]'))
        match = re.fullmatch(pattern, line)
        if not match:
            raise AssertionError((name, line, pattern))
        return match.groups()
    result = run("--lang", "relay", *grants, "-e", script)
    if len(result) != 25 or result[0] != "[()]" or result[14] != "[()]":
        raise AssertionError(result)
    if (result[17] != result[1] or result[18] != '[(DifferentRoot "second" "third")]' or
            result[19] != result[4] or result[20] != result[3]):
        raise AssertionError(("root observation", result[17:]))
    if (not result[21].startswith(f'[(Replayed "open" {basis} (Checked (Root "conditional") ') or
            '(Axioms ("premise"))' not in result[21] or
            result[22:24] != ['[(Declined "lean:check-receipt" "axiom policy or statement")]'] * 2 or
            result[21] != result[24]):
        raise AssertionError(("assumption scope", result[21:]))
    original = accepted(result[1], "source", mmb)
    # Ask the installed checker directly. Compare its statement and proof
    # with those independently recovered by the receipt reader.
    example = ROOT / "examples/relay/observations/lean_theorem.indent.metta"

    def inspect(source):
        return run("--quiet", "--lang", "relay", "--syntax", "indent",
                   "--relay-input", "source", source, example)

    bad = work / "wrong-body.ndjson"
    bad.write_bytes(export(wrong_body=True))
    direct = inspect(docs["source"])
    if direct != [f'[(Lean thm "second" (Statement "{original[0]}") '
                  f'(Proof "{original[1]}") (Axioms ()))]']:
        raise AssertionError(("direct and replayed judgments differ", direct, original))
    if not inspect(bad)[0].startswith('[(Refused "first" '):
        raise AssertionError("incorrect proof of universal identity")
    if inspect(assumption) != ['[(Declined "premise" "axiom policy or statement")]']:
        raise AssertionError("standard policy admitted a premise")
    if any(accepted(result[i], name, mmb) != original for i, name in [(2, "alpha"), (3, "final")]):
        raise AssertionError("a display name or final label changed a judgment")
    for i in (4, 5, 7, 9):
        if not result[i].startswith('[(Refused "lean:check-receipt" '):
            raise AssertionError((i, result[i]))
    for i, name in [(6, "dependency"), (8, "inline")]:
        alternative = accepted(result[i], name, proofs[name])
        if alternative[0] != original[0] or alternative[1] == original[1]:
            raise AssertionError((name, original, alternative))
    if (not result[10].startswith('[(Declined "lean:check-receipt" ') or
            result[11:14] != ["[document-required]", "[document-required]",
                              "[(LeanLive (Theories 0) (Theorems 0))]"] or
            any(not re.fullmatch(r"\[\(mm0:verified \d+ \d+ \d+\)\]", row) for row in result[15:17])):
        raise AssertionError(result[10:])
    # The library must ask in all three languages for the same replay.
    for flags in (["--lang", "he"], ["--lang", "he", "--profile", "he-dtt"], ["--lang", "petta"]):
        def ask(path):
            return f"!(lean:check-receipt {json.dumps(str(path))} {json.dumps(str(mmb))})"
        result = run(*flags, "-e", "!(import! &self lib_lean) " + ask(docs["source"]) +
                     " " + ask(docs["dependency"]))
        if (len(result) != 3 or f'(Replayed "standard" {basis} (Checked ' not in result[1] or
                '(Refused "lean:check-receipt" ' not in result[2]):
            raise AssertionError((flags, result))
    print("PASS: Lean source/receipt binding, labels, citations and replay policy")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    with tempfile.TemporaryDirectory() as work:
        check(parser.parse_args().binary.resolve(strict=True), Path(work))
