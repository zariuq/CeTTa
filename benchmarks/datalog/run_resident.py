#!/usr/bin/env python3
"""Compare ordinary CeTTa matching, compiled calls and indexed resumption."""
# Parked with rulec (2026-12-09): emit_datalog_rulec.lean no longer writes export or (prefix "dl_"), so rulec emits neither the entry points nor the dl_ names used below.

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess

from rulec_compare import METTAPEDIA, ROOT, build_space_client, layout_header, read_program, run


def build_probe(work):
    sources = [ROOT / "benchmarks/datalog/resident_join_probe.c",
               ROOT / "native/rule_components/rc_cetta_resident.c", work / "program.c"]
    return build_space_client(work / "resident_join", sources)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--rulec", type=Path, required=True)
    reader = parser.add_mutually_exclusive_group(required=True)
    reader.add_argument("--cetta", type=Path, help="CeTTa with the checked Datalog language installed")
    reader.add_argument("--packet", type=Path, help="selected result for resident_triangle.dl")
    parser.add_argument("--lean-root", type=Path, default=METTAPEDIA / "lean/mettapedia")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    source = ROOT / "benchmarks/datalog/resident_triangle.dl"
    if args.packet:
        source_arguments = [source, args.packet.resolve()]
    else:
        payload, _ = read_program(args.cetta.resolve(), source, work, 180)
        source_arguments = [payload]
    facts = work / "facts"
    facts.mkdir()
    for name in ("R", "S", "T"):
        (facts / f"{name}.facts").touch()
    lean = args.lean_root.resolve()
    emitter = lean.parents[1] / "metta/gslt/tools/emit_datalog_rulec.lean"
    run(["lake", "env", "lean", "--run", emitter, *source_arguments, facts, work, "bound"], lean, 120)
    layout = json.loads((work / "layout.json").read_text())
    (work / "layout.h").write_text(layout_header(layout))
    readers = layout["resident_triangle"]
    if readers is None:
        raise ValueError("the typed emitter declined the resident triangle plan")
    definitions = []
    for role, relation in zip(("R", "S", "T"), readers, strict=True):
        definitions += [f"#define RL_{role} {relation}",
                        f"#define RL_{role}_NAME {json.dumps(layout['relations'][relation])}"]
    (work / "resident-layout.h").write_text("\n".join(definitions) + "\n")
    compiler = args.rulec.resolve()
    subprocess.run([compiler, "--tcalc-paper", work / "program.tcalc", "--emit", work / "program.c",
                    "--emit-h", work / "program.h"], cwd=ROOT, check=True)
    input_file = work / "resident-facts.txt"
    expected_file = work / "resident-answers.txt"
    result, _ = run([build_probe(work), input_file, expected_file], ROOT, 120)
    (work / "results.txt").write_text(result.stdout)
    print(result.stdout, end="")
    private = work / "private_join"
    cc = shlex.split(os.environ.get("CC", "cc"))
    subprocess.run([*cc, "-O3", "-Wall", "-Wextra", "-Werror", "-std=c11",
                    "-I", ROOT, "-I", work, work / "program.c",
                    ROOT / "tools/rulec/datalog_runner.c", "-o", private], cwd=ROOT, check=True)
    expected = expected_file.read_text().splitlines()
    private_trials = []
    for _ in range(9):
        private_result, _ = run([private, input_file], ROOT, 120)
        assert sorted(private_result.stdout.splitlines()) == sorted(expected)
        private_trials.append(private_result.stderr.strip())
    (work / "private-times.txt").write_text("\n".join(private_trials) + "\n")


if __name__ == "__main__":
    main()
