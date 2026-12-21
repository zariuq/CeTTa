#!/usr/bin/env python3
"""The same diagrams and questions through file syntax and the diagram API."""

import argparse
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
VISITS = "examples/TwoVisits.module"
INDEXED = "examples/IndexedVisits.module"
LINKED = "examples/LinkedVisits.module"
ROWS = "examples/PermissionRows.module"
IMPORT = '!(import! &self "lib/tcalc_gslt_family.metta")'
IDENTITY = '(Ok (prove "Nat" ("Zero") ~>* ("Zero") (witness)))'


def run(binary, work):
    def queries(label, forms, prelude=IMPORT):
        text = prelude + "\n" + "\n".join("!" + form for form in forms) + "\n"
        proc = subprocess.run([binary, "--lang", "petta", "-e", text], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"{label}.metta").write_text(text)
        (work / f"{label}.out").write_text(proc.stdout)
        lines = proc.stdout.splitlines()
        assert lines[0] == "true" and len(lines) == len(forms) + 1, (label, lines, proc.stderr)
        return lines[1:]

    def ask(path, family, name, rank=0, unit=12000):
        return (f'(gslt:run-family {json.dumps(str(path))} "{family}" "{name}" '
                f'LNil (rounds {rank} {rank} {unit}))')

    too_soon, joined, refined, image, later, premise, erased, proper = queries("indexed", [
        ask(INDEXED, "Chain", "join"),
        ask(INDEXED, "Chain", "join", 1),
        ask(INDEXED, "Chain", "refine", 1),
        ask(INDEXED, "Chain", "image"),
        f'(let (Ok (generated $edges) $_) (gslt:read-family "{INDEXED}" "Chain" "join") '
        '(gslt:arrow-at $edges 1009))',
        ask(INDEXED, "Pair", "open"),
        ask(INDEXED, "Erase", "path"),
        ask(INDEXED, "Erase", "single")])
    assert too_soon == proper == "(not-yet 1)", (too_soon, proper)
    assert joined == refined == image == erased == IDENTITY
    assert "(stage-at 1009 " in later and "(stage-at 1010 " in later, later
    assert premise.startswith("(Ok (sequent ") and "(hypothesis 0 0 (arguments @4)" in premise, premise

    source, moved, target = queries("modal", [
        ask(INDEXED, "Erase", what) for what in ("local", "changed", "negative")])
    assert source.startswith("(Ok (modal yes ") and '(rewrite "Reduce" ' in source, source
    assert moved == "(not-yet 1)", moved
    assert target.startswith("(Ok (modal no ") and "(coverage LNil)" in target, target

    before, lost, other = queries("tables", [
        ask(ROWS, "Permissions", what) for what in ("before", "after", "alternative")])
    assert before.startswith("(Ok (prove ") and '(fact "Allowed" (sorts "T") (tuple ("A")))' in before
    assert lost == "(not-yet 1)", lost
    assert other.startswith("(Ok (prove ") and '(fact "Allowed" (sorts "T") (tuple ("B")))' in other
    [receipt] = queries("table-offer", [
        f'(gslt:search-family "{ROWS}" "Permissions" "before" LNil (rounds 0 0 18000))'])
    assert receipt.startswith("(found "), receipt
    valid, stale = queries("table-replay", [
        f'(gslt:check-family "{ROWS}" "Permissions" "{what}" {receipt} LNil 18000)'
        for what in ("before", "after")])
    assert valid.startswith("(Ok ") and stale.startswith("(gslt:refused "), (valid, stale)

    def change(file, name, old, new):
        original = (ROOT / file).read_text()
        assert original.count(old) == 1, old
        path = work / (name + ".module")
        path.write_text(original.replace(old, new))
        return path

    # Resolve relative to the containing file even when the caller uses
    # an absolute path. The provider belongs to the external stage.
    linked, ticket = queries("linked", [ask(ROOT / LINKED, "Linked", q, unit=150000)
                                         for q in ("stepHere", "ticket")])
    assert linked.startswith('(Ok (prove "Nat" ("Alias") ~>* ("Zero")') and '(rewrite "Reduce"' in linked
    assert ticket == '(Ok (finish (arguments ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed"))) arguments))'
    no_grant = change(LINKED, "no-grant", ',"D",tickets)', ',"D")')
    # This copy lives in a separate directory, so supply its relative inputs.
    for dependency in (INDEXED, VISITS):
        dest = work / Path(dependency).name
        dest.write_text((ROOT / dependency).read_text())
    [denied] = queries("no-grant", [ask(no_grant, "Linked", "ticket", unit=150000)])
    assert denied == "(not-yet 1)", denied

    malformed = [
        ("duplicate", 'a = stage("Base");', 'a = stage("Base"); a = stage("Base");', "duplicate family binding"),
        ("missing", "generated(edges), between(p,q);", "generated(edges), between(p,r);", "unknown family name"),
        ("keyword", "ask join", "say join", "expected ask"),
        ("generator", "generated(edges)", "generated(a)", "expected a family listing"),
        ("family", "Family Erase", "Family Pair", "duplicate family"),
        ("call", "next(i)", "unknown(i)", "unknown family constructor"),
    ]
    broken = [change(INDEXED, name, old, new) for name, old, new, _ in malformed]
    results = queries("ill-formed", [ask(p, "Chain", "join", 1) for p in broken])
    for result, (name, _, _, cause) in zip(results, malformed, strict=True):
        assert result.startswith(f'(gslt:refused "{cause}"'), (name, result)

    # A finite miss does not distinguish an invalid square from lack of a
    # proof. Check the maps themselves for a precise negative control.
    controls = [
        (VISITS, "unused", "arrow(c,to(d,interpret(sorts(),merge,judgments())))", "arrow(c,to(d,id))",
         "Visits", "after", "the two routes give different syntax actions"),
        (VISITS, "parent", "hypothesis(1)", "hypothesis(2)", "Visits", "after",
         "the target does not replay the image of the rule"),
        (INDEXED, "missing-law", "edits(use(0,word(),word()))", "edits()", "Pair", "open",
         "the equations do not establish the required route"),
    ]
    questions = []
    for path, name, old, new, fam, q, _ in controls:
        changed = change(path, name, old, new)
        questions.append(f'(let (Ok (fixed $d) $_) (gslt:read-family {json.dumps(str(changed))} '
                         f'"{fam}" "{q}") (gslt:check-transform-cone $d LNil 150000))')
    for got, (_, name, *_, why) in zip(queries("wrong-map", questions), controls, strict=True):
        assert why in got, (name, got)

    # The submitted answer and the independent query must refer to the same stage.
    [receipt] = queries("receipt", [
        f'(gslt:search-family "{INDEXED}" "Pair" "open" LNil (rounds 0 0 12000))'])
    assert receipt.startswith("(found ") and "(hypothesis 0 0" in receipt, receipt
    forged = receipt.replace("(hypothesis 0 0", "(hypothesis 1 0", 1)
    good, bad, different = queries("replay", [
        f'(gslt:check-family "{INDEXED}" "{family}" "{question}" {proof} LNil 15000)'
        for family, question, proof in [("Pair", "open", receipt), ("Pair", "open", forged),
                                        ("Erase", "path", receipt)]])
    assert good == premise and bad.startswith("(gslt:refused ") and different.startswith("(gslt:refused "), (
        good, bad, different)

    prelude = (ROOT / "examples/tcalc_two_visits.metta").read_text().split("!(tv:check", 1)[0]
    prelude = prelude.replace("../lib/tcalc_gslt_ind", "lib/tcalc_gslt_family")
    early, late, direct, checked, reindexed = queries("visits", [
        f'(== (gslt:read-family "{VISITS}" "Visits" "before") '
        '(Ok (fixed (tv:one (tv:a))) (tv:whole (tv:a))))',
        f'(== (gslt:read-family "{VISITS}" "Visits" "after") '
        '(Ok (fixed (tv:square (tv:merge))) (tv:whole (tv:a))))',
        '(tv:check (tv:square (tv:merge)) (tv:whole (tv:a)))',
        ask(VISITS, "Visits", "after", unit=150000),
        ask(VISITS, "Visits", "reindexed", unit=150000)], prelude)
    assert early == late == "true", (early, late)
    assert direct == checked == reindexed and direct.startswith("(Ok (together (prove "), direct
    assert "(finish " in direct
    for i in range(2):
        for action in ('forward "Wake"', 'rewrite "Admit"', 'rewrite "Release"'):
            assert f"({action} (at 0 0 0 0 {i})" in checked, (i, action)
    [before] = queries("before", [ask(VISITS, "Visits", "before", unit=150000)])
    assert before == "(not-yet 1)", before

    print("Family declarations, common receivers, index equations, open assumptions, reindexing and replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    run(args.binary.resolve(strict=True), args.work.resolve())
