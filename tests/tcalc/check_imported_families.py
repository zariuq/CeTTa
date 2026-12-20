#!/usr/bin/env python3
"""Replay shared families, including imported sort parameters and scoped observations."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from check_rule_origins import check_citations


def joined_sorts(binary, source, compiler, work):
    """Both imports rename one sort. Their two projections retain distinct origins."""
    program = work / "joined.tcalc"
    driver = work / "joined.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n' +
                      compile_theory(source / "examples/JoinedSortParameters.module", "Both", program) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Both" 7 0)']
    text = program.read_text()
    names = re.findall(r'^\(rewrite "(@Extract@\d+:rewrite)"', text, re.M)
    assert len(set(names)) == len(names) == 2, names
    pair = '("pr.mk" ("Value") ("Exprs") ("Atom") ("Nil"))'
    check_citations(binary, work, text, names, {
        "take-left": f'(prove "Value" ("TakeL" {pair}) ~> ("Atom"))',
        "take-right": f'(prove "Exprs" ("TakeR" {pair}) ~> ("Nil"))',
    })
    print("Two projections of the same renamed family replay only at their own declaration.")


def scoped_observation(binary, source, compiler, work):
    program = work / "positions.tcalc"
    driver = work / "positions.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n' +
                      compile_theory(source / "examples/ScopedInteractions.module", "Tests", program) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Tests" 6 0)']
    text = program.read_text()
    assert re.findall(r'^\(rewrite "([^"]+)"', text, re.M)[2] == "Echo"
    body = '("Bind" (x. ("Return" x)))'
    ask = f'(prove "T" {body} ~> ("Bind" (y. y)))'
    _, ordinary = query(binary, work, "closed", text, ask)
    assert ordinary[0].startswith("(proof refused "), ordinary
    _, answers = query(binary, work, "open", text, f'(compatible (derivations "T" {body}))')
    [edge, status] = answers
    assert status.startswith("(compatible-derivations complete "), answers
    assert edge.startswith("(edge (compatible ") and '(rewrite "Echo" (at 0 0)' in edge, edge
    receipt = edge[len("(edge "):-1]
    _, valid = query(binary, work, "open-replay", text, f"(check-proof {receipt})")
    assert valid[0].startswith("(compatible-proof checked "), valid
    _, moved = query(binary, work, "open-changed", text, receipt.replace("(at 0 0)", "(at 0)"))
    _, blocked = query(binary, work, "no-frame", text, receipt[len("(compatible "):-1])
    assert moved[0].startswith("(compatible-proof invalid-witness "), moved
    assert blocked[0].startswith("(proof invalid-witness "), blocked
    print("Echo under Bind replays only at the declared observation and exact position.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("source", type=Path, help="Mettapedia/metta/gslt")
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    root = args.source.resolve(strict=True)
    folder = root / "examples/imported-families"
    work.mkdir(parents=True, exist_ok=True)
    compiler = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    program = work / "shared.tcalc"
    calls = [f'!(import! &self {json.dumps(str(compiler))})',
             compile_theory(folder / "client.module", "", program)]
    alterations = [
        ("client", "ready(p), useful(q)", "ready(p), useful(p)", "a judgment argument has the wrong sort"),
        ("client", r"Left(x) \/ Right(x)", r"Left(M.Base()) \/ Right(M.Base())", "a join of declarations that collide"),
        ("extras", "useful", "can", "a join of declarations that collide"),
    ]
    for i, (file, old, new, _) in enumerate(alterations):
        case = work / f"case-{i}"
        case.mkdir(exist_ok=True)
        for part in ("base", "client", "extras"):
            source = (folder / f"{part}.module").read_text()
            if part == file:
                assert old in source
                source = source.replace(old, new)
            (case / f"{part}.module").write_text(source)
        calls.append(compile_theory(case / "client.module", "", case / "unexpected.tcalc"))

    driver = work / "read.metta"
    driver.write_text("\n".join(calls) + "\n")
    imported, accepted, *rejected = run(binary, driver).splitlines()
    assert imported == "true" and accepted == '(compiled "" 5 0)', accepted
    assert len(rejected) == len(alterations)
    for result, (_, _, _, expected) in zip(rejected, alterations):
        assert result.startswith(f'(gslt:refused "{expected}"'), result
    assert "(lbl sort " in rejected[1] and "(lbl judgment " in rejected[2], rejected

    text = program.read_text()
    assert re.findall(r'^\(infer (\S+)', text, re.M) == ["Start", "See", "Init", "Pick", "Complete"]
    assert "(fresh ($u \"T\") (with (can $u) (can $u)))" in text
    answers, messages = query(binary, work, "answer", text, '(derive (done ("Seed") ("Fruit")))')
    assert answers == ["(queried done answered)"], answers
    [proof] = [line for line in messages if line.startswith("(derivation ")]
    assert "(assumption " in proof and "(parents 2 4 5)" in proof, proof
    changed = proof.replace("(parents 2 4 5)", "(parents 4 2 5)")
    stale = proof.replace('(binding @0 "T")', '(binding @0 "U")')
    assert stale != proof
    for name, receipt, expected in (("ordered", proof, "checked"), ("swapped", changed, "invalid"),
                                    ("binder", stale, "invalid")):
        _, trace = query(binary, work, name, text, f"(read-judgment {receipt})")
        assert trace[0].startswith(f"(judgment-proof {expected}"), trace
    print("Shared imports and five declaration sites replayed. Changed sorts, scopes, order and collisions refused.")
    scoped_observation(binary, root, compiler, work)
    joined_sorts(binary, root, compiler, work)


if __name__ == "__main__":
    main()
