#!/usr/bin/env python3
"""Check shared input joins on both sides of a recursive call."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from rulec_compare import MATCH_SOURCES, ROOT, build_space_client, check_facts, read_oracle, run


PROGRAM = """.decl Left(start:number, a:number, b:number)
.input Left
.decl First(a:number, entry:number)
.input First
.decl Edge(source:number, target:number)
.input Edge
.decl Reach(source:number, target:number)
.input Reach
.decl Last(exit:number, b:number)
.input Last
.decl Right(b:number, result:number)
.input Right
.decl Answer(start:number, result:number)
.output Answer

Reach(X,Y) :- Edge(X,Y).
Reach(X,Z) :- Reach(X,Y), Edge(Y,Z).
Answer(X,Y) :- Left(X,A,A), First(A,U), Reach(U,V), Last(V,B), Right(B,Y), A != B.
"""

FACTS = {
    "Left": [(1, 2, 2), (1, 2, 2), (2, 2, 3), (3, 3, 3), (4, 2, 2)],
    "First": [(2, 10), (3, 20)],
    "Edge": [(10, 11), (11, 12)],
    "Reach": [(20, 21)],
    "Last": [(11, 2), (12, 7), (21, 8)],
    "Right": [(2, 99), (7, 13), (8, 14)],
}

def check_no_match_budget(binary, ordinal_input, layout, source, souffle, output):
    # All Left atoms fail the repeated-variable check, although they have the
    # right relation and width. Keep the same admitted program and dictionary.
    relations = layout["relations"]
    values = layout["values"]
    left = relations.index("Left")
    domain = ordinal_input.read_text().splitlines()[0]
    atoms = [(x, 0, b) for x in range(len(values)) for b in (1, 2, 3)]
    empty = output / "no-match"
    facts, observed = empty / "facts", empty / "souffle"
    facts.mkdir(parents=True)
    observed.mkdir()
    for relation in FACTS:
        contents = ""
        if relation == "Left":
            contents = "".join("\t".join(values[i] for i in atom) + "\n" for atom in atoms)
        (facts / f"{relation}.facts").write_text(contents)
    run([souffle, "-F", facts, "-D", observed, source], ROOT, 60)
    path = empty / "input.txt"
    path.write_text(domain + "\n" + "".join(f"{left} {x} {a} {b}\n" for x, a, b in atoms))
    complete, _ = run([binary, path], ROOT, 60)
    check_facts(complete.stdout, layout, read_oracle(observed, layout))
    assert complete.stderr.startswith("complete ") and not complete.stdout
    work = int(complete.stderr.split()[-1])
    assert work >= len(atoms), work
    for allowance in (0, 1, len(atoms) // 2, work - 1):
        limited = subprocess.run([binary, path, str(allowance)], capture_output=True, text=True, timeout=60)
        assert (limited.returncode, limited.stdout) == (3, ""), limited
        assert limited.stderr.startswith("pending "), limited.stderr
        assert int(limited.stderr.split()[-1]) == (allowance + 1 if allowance else 0), limited.stderr
    bounded, _ = run([binary, path, str(work)], ROOT, 60)
    assert bounded.stderr.startswith("complete ") and bounded.stdout == complete.stdout
    for allowance in (12, work - 1):
        limited, _ = run([binary, path, str(allowance), "--quantum", "1"], ROOT, 60, status=3)
        assert not limited.stdout and limited.stderr.startswith("pending ")
    sliced, _ = run([binary, path, str(work), "--quantum", "1"], ROOT, 60)
    assert sliced.stdout == complete.stdout and int(sliced.stderr.split()[-1]) == work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    reader = parser.add_mutually_exclusive_group(required=True)
    reader.add_argument("--cetta", type=Path, help="CeTTa with the checked Datalog language installed")
    reader.add_argument("--packet", type=Path, help="the selected GSLT parser result for this fixture")
    parser.add_argument("--rulec", type=Path, required=True)
    parser.add_argument("--souffle", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    facts = output / "facts"
    facts.mkdir(parents=True)
    source = output / "mixed.dl"
    source.write_text(PROGRAM)
    for relation, atoms in FACTS.items():
        (facts / f"{relation}.facts").write_text("".join("\t".join(map(str, atom)) + "\n" for atom in atoms))
    route = ["--cetta", args.cetta.resolve()] if args.cetta else ["--packet", args.packet.resolve()]
    checked, _ = run([sys.executable, ROOT / "benchmarks/datalog/rulec_compare.py", source, facts,
        output / "checked", *route, "--rulec", args.rulec.resolve(), "--souffle", args.souffle.resolve(),
        "--strategy", "match", "--strategy", "bound", "--trials", "1"], ROOT, 240)
    print(checked.stdout, end="")
    checked_directory = output / "checked"
    plan = checked_directory / "match"
    layout = json.loads((plan / "layout.json").read_text())
    regions = layout["matches"]
    names = [[layout["relations"][read["relation"]] for read in region["reads"]] for region in regions]
    assert names == [["Left", "First"], ["Last", "Right"]], names
    assert [(len(region["inputs"]), len(region["outputs"])) for region in regions] == [(0, 3), (1, 2)]
    assert set((checked_directory / "souffle/Answer.csv").read_text().splitlines()) == {"1\t13", "3\t14", "4\t13"}
    binary = build_space_client(plan / "captured", [plan / "program.c", ROOT / "tools/rulec/datalog_runner.c",
        ROOT / "benchmarks/datalog/captured_input_control.c"], "-O2", "-Werror",
        "-Wl,--wrap=space_head_snapshot_init", refresh=MATCH_SOURCES)
    captured, _ = run([binary, plan / "input.txt"], ROOT, 120)
    assert captured.stderr.startswith("complete "), captured.stderr
    check_facts(captured.stdout, layout, read_oracle(checked_directory / "souffle", layout))
    print("The same compiled query over the capture still returns all three answers after the Space changes")
    for executable in (plan / "candidate", binary):
        all_at_once, _ = run([executable, plan / "input.txt"], ROOT, 60)
        for quantum in (1, 2, 7):
            sliced, _ = run([executable, plan / "input.txt", "--quantum", str(quantum)], ROOT, 60)
            assert sliced.stdout == all_at_once.stdout
            assert sliced.stderr.split()[-1] == all_at_once.stderr.split()[-1]
    print("Sliced table and match cursors preserve the answers and paid work across the recursive call")
    mutated = build_space_client(plan / "change-during-cursor", [plan / "program.c",
        ROOT / "tools/rulec/datalog_runner.c", ROOT / "benchmarks/datalog/captured_input_control.c"],
        "-O2", "-Werror", "-DCHANGE_DURING_CURSOR", "-Wl,--wrap=space_head_snapshot_init",
        "-Wl,--wrap=space_match_projection_advance", refresh=MATCH_SOURCES)
    resumed, _ = run([mutated, plan / "input.txt", "--quantum", "1"], ROOT, 120)
    check_facts(resumed.stdout, layout, read_oracle(checked_directory / "souffle", layout))
    print("Replacing the live Space during a compiled match leaves its pinned input readable")
    check_no_match_budget(plan / "candidate", plan / "input.txt", layout, source, args.souffle.resolve(), output)
    print("A scan with zero matching atoms charges its candidates and remains pending at a work cut")


if __name__ == "__main__":
    main()
