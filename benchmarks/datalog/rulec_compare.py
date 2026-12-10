#!/usr/bin/env python3
"""Compile a positive Datalog program through GSLT and compare its full output."""
# Parked with rulec (2026-12-09): emit_datalog_rulec.lean no longer writes export or (prefix "dl_"), so rulec emits neither the entry points nor the dl_ names used below.

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shlex
import statistics
import subprocess
import time


ROOT = Path(__file__).resolve().parents[2]
METTAPEDIA = ROOT.parent.parent / "Mettapedia"
MATCH_SOURCES = tuple(ROOT / "src" / (name + ".c") for name in
                      ("space", "space_path_index", "space_match_scan", "space_match_backend"))


def run(command, cwd, timeout, *, status=0):
    start = time.perf_counter()
    result = subprocess.run(command, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    elapsed = time.perf_counter() - start
    if result.returncode != status:
        raise RuntimeError(f"{command[0]} returned {result.returncode}\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result, elapsed


def read_program(cetta, source, output, timeout, *, package=None):
    driver = output / "source.metta"
    language = "Datalog" if package is None else json.dumps(str(package), ensure_ascii=False)
    driver.write_text(
        "!(import! &self lang)\n"
        f"!(let* (($owner (lang:load {language}))\n"
        f"        ($plan (lang:compile $owner (SourceFile {json.dumps(str(source), ensure_ascii=False)}))))\n"
        "   (case $plan\n"
        "     (((LangProgramV1 $handle)\n"
        "         (case (__cetta_lib_module_program_data_v1 $owner $handle)\n"
        '           (((LangStaticNativeV1 $text $forest $contents)\n'
        '               (println! (DlProgramPayload (lang-internal:json-field $contents "program"))))\n'
        "            ($other (println! $other)))))\n"
        "      ($other (println! $other)))))\n"
    )
    compiled, elapsed = run([cetta, "--lang", "petta", "--profile", "extended", driver], ROOT, timeout)
    (output / "source.log").write_text(compiled.stdout + compiled.stderr)
    payloads = [line[len("(DlProgramPayload "):-1] for line in compiled.stdout.splitlines()
                if line.startswith("(DlProgramPayload ") and line.endswith(")")]
    if len(payloads) != 1:
        raise ValueError(f"GSLT source admission did not deliver one program\n{compiled.stdout[-1800:]}")
    payload = output / "program.metta"
    payload.write_text(json.loads(payloads[0]) + "\n")
    return payload, elapsed


def layout_header(layout):
    arities = layout["arities"]
    accesses = layout["accesses"]
    outputs = layout["outputs"]
    if any(arity > 255 for arity in arities):
        raise ValueError("the RuleC result layout accepts at most 255 fields")
    views = []
    for mode in accesses:
        relation, bound = mode["relation"], mode["inputs"]
        mask = ", ".join("true" if i in bound else "false" for i in range(arities[relation])) or "false"
        views.append(f"  {{{relation}, (const bool[]){{{mask}}}}},")
    exports = [f"  {{{id}, dl_fn_ask_r{id}m}}," for id in outputs]
    starts = [f"  dl_start_ask_r{id}m," for id in outputs]
    matches = layout.get("matches", [])
    regions = []
    for region in matches:
        reads = []
        for read in region["reads"]:
            fields = ", ".join(map(str, read["fields"])) or "0"
            columns = ", ".join(map(str, read["columns"])) or "0"
            reads.append(f"{{{read['relation']}, (const int64_t[]){{{fields}}}, "
                         f"{len(read['columns'])}, (const uint64_t[]){{{columns}}}}}")
        parts = [f"{len(reads)}, (const MatchRead[]){{{', '.join(reads)}}}"]
        for side in ("inputs", "outputs"):
            slots = ", ".join(map(str, region[side])) or "0"
            parts.append(f"{len(region[side])}, (const uint32_t[]){{{slots}}}")
        regions.append("  {" + ", ".join(parts) + "},")
    native = ([f"static const size_t dl_match_count = {len(regions)};",
               "static const MatchRegion dl_matches[] = {", *regions, "};"] if regions else [])
    return "\n".join([
        f"#define DL_HAS_INPUTS {int(bool(accesses))}",
        f"#define DL_HAS_ORDER {int(layout['ordered'])}",
        f"#define DL_HAS_NATIVE_MATCH {int(bool(regions))}",
        f"static const size_t dl_relation_count = {len(arities)};",
        f"static const size_t dl_view_count = {len(accesses)};",
        f"static const size_t dl_output_count = {len(outputs)};",
        "static const uint8_t dl_arities[] = {" + (", ".join(map(str, arities)) or "0") + "};",
        "static const InputView dl_views[] = {", *(views or ["  {0, NULL},"]), "};",
        "static const Output dl_outputs[] = {", *(exports or ["  {0, NULL},"]), "};",
        "#if defined(DL_WANT_RETAINED_CALLS) && defined(dl_HAS_RETAINED_CALLS)",
        "#define DL_RETAINED_CALLS 1",
        "static bool (*const dl_starts[])(dl_Ctx *, TbCallRun *) = {",
        *(starts or ["  NULL,"]), "};",
        "#endif",
        *native,
        "",
    ])


def build_space_client(target, sources, *flags, headers=None, refresh=()):
    """Use the ABI of the already-built ordinary native Space tests."""
    plan = subprocess.check_output(
        ["make", "-n", "-W", "tests/test_space_path_index.c", "test-space-path-index"],
        cwd=ROOT, text=True,
    )
    compile_line = next(line for line in plan.splitlines()
                        if line.startswith("tools/cesta_cc.sh ") and "-c tests/test_space_path_index.c" in line)
    link_line = next(line for line in plan.splitlines()
                     if line.startswith("tools/cesta_cc.sh ") and "-o runtime/test_space_path_index-" in line)
    cc = shlex.split(os.environ.get("CC", "cc"))
    compile_plan = shlex.split(compile_line)[1:]
    abi = compile_plan[:compile_plan.index("-MMD")]
    includes = ["-I", headers] if headers else []
    original = compile_plan[compile_plan.index("-o") + 1]
    objects = []
    for source in sources:
        object_file = target.with_name(target.name + "-" + source.stem + ".o")
        subprocess.run([*cc, *includes, *abi, *flags, "-I", target.parent, "-c", source, "-o", object_file],
                       cwd=ROOT, check=True)
        objects.append(object_file)
    link_plan = shlex.split(link_line)[1:]
    for source in refresh:
        match = str(source.relative_to(ROOT).with_suffix("")) + "."
        position = next(i for i, arg in enumerate(link_plan) if arg.startswith(match) and arg.endswith(".o"))
        object_file = target.with_name(target.name + "-" + source.stem + ".o")
        subprocess.run([*cc, *abi, "-c", source, "-o", object_file], cwd=ROOT, check=True)
        link_plan[position] = str(object_file)
    link_plan[link_plan.index("-o") + 1] = str(target)
    position = link_plan.index(original)
    link_plan[position:position + 1] = objects
    subprocess.run([*cc, *flags, *link_plan], cwd=ROOT, check=True)
    return target


def read_oracle(directory, layout):
    declared = {layout["relations"][id] for id in layout["outputs"]}
    exported = {file.stem for file in directory.glob("*.csv")}
    if declared != exported:
        raise ValueError(f"RuleC and Soufflé declare different outputs: {declared} vs {exported}")
    expected = {}
    for relation in layout["outputs"]:
        name = layout["relations"][relation]
        with (directory / (name + ".csv")).open(newline="", encoding="utf-8") as file:
            facts = set(map(tuple, csv.reader(file, delimiter="\t")))
        if layout["arities"][relation] == 0:
            facts = {() for _ in facts}
        expected[relation] = facts
    return expected


def check_facts(text, layout, expected):
    observed = {relation: set() for relation in expected}
    for line in text.splitlines():
        relation, *fields = map(int, line.split("\t"))
        row = tuple(layout["values"][ordinal] for ordinal in fields)
        if len(row) != layout["arities"][relation] or row in observed[relation]:
            raise ValueError(f"wrong width or duplicate in output relation {relation}")
        observed[relation].add(row)
    if observed != expected:
        detail = {layout["relations"][key]: {
            "missing": sorted(expected[key] - observed[key])[:3],
            "extra": sorted(observed[key] - expected[key])[:3],
        } for key in expected if observed[key] != expected[key]}
        raise ValueError(f"RuleC and Soufflé disagree\n{detail}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("facts", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cetta", type=Path, help="CeTTa with the checked Datalog language installed")
    parser.add_argument("--packet", type=Path, help="selected result from the exported Datalog GSLT parser")
    parser.add_argument("--payload", type=Path, help="reuse the checked program.metta from a prior source admission")
    parser.add_argument("--rulec", required=True, type=Path)
    parser.add_argument("--souffle", required=True, type=Path)
    parser.add_argument("--lean-root", default=METTAPEDIA / "lean/mettapedia", type=Path)
    parser.add_argument("--baseline-include", type=Path, help="include root holding the earlier RuleC runtime")
    parser.add_argument("--candidate-include", type=Path, default=ROOT)
    parser.add_argument("--strategy", choices=("scan", "bound", "match"), action="append",
                        help="strategy to run, repeat to compare strategies (default: match)")
    parser.add_argument("--trials", default=5, type=int)
    parser.add_argument("--timeout", default=120, type=float)
    parser.add_argument("--compiled-souffle", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    if sum(bool(value) for value in (args.cetta, args.packet, args.payload)) != 1:
        parser.error("choose one of --cetta, --packet and --payload")
    source, facts, output = (path.resolve() for path in (args.source, args.facts, args.output))
    rulec, souffle = (path.resolve() for path in (args.rulec, args.souffle))
    output.mkdir()
    if args.packet:
        source_arguments, source_time = [source, args.packet.resolve()], None
    elif args.payload:
        source_arguments, source_time = [args.payload.resolve()], None
    else:
        payload, source_time = read_program(args.cetta.resolve(), source, output, args.timeout)
        source_arguments = [payload]
    oracle = output / "souffle"
    oracle.mkdir()
    _, oracle_time = run([souffle, "-j", "1", "-F", facts, "-D", oracle, source], ROOT, args.timeout)
    summary = {"source_seconds": source_time, "souffle_seconds": oracle_time,
               "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
               "facts_sha256": {file.name: hashlib.sha256(file.read_bytes()).hexdigest()
                                for file in sorted(facts.glob("*.facts"))},
               "source_artifact_sha256": hashlib.sha256(source_arguments[-1].read_bytes()).hexdigest(),
               "strategies": {}}
    if args.compiled_souffle:
        executable = output / "souffle-compiled"
        _, compile_time = run([souffle, "-j", "1", "-c", "-o", executable, source], ROOT, args.timeout)
        reference_runs = []
        for i in range(args.trials):
            folder = output / f"souffle-native-{i}"
            folder.mkdir()
            _, elapsed = run([executable, "-j", "1", "-F", facts, "-D", folder], ROOT, args.timeout)
            for expected_file in oracle.glob("*.csv"):
                assert set(expected_file.read_bytes().splitlines()) == set((folder / expected_file.name).read_bytes().splitlines())
            reference_runs.append(elapsed)
        summary["souffle_compiled"] = {"compile_seconds": compile_time, "run_seconds": reference_runs}
    for strategy in dict.fromkeys(args.strategy or ("match",)):
        directory = output / strategy
        emitter = args.lean_root.resolve().parents[1] / "metta/gslt/tools/emit_datalog_rulec.lean"
        _, lower_time = run(["lake", "env", "lean", "--run", emitter,
                             *source_arguments, facts, directory, strategy], args.lean_root, args.timeout)
        layout = json.loads((directory / "layout.json").read_text())
        (directory / "layout.h").write_text(layout_header(layout))
        compile_result, rulec_time = run([rulec, "--tcalc-paper", directory / "program.tcalc",
            "--emit", directory / "program.c", "--emit-h", directory / "program.h",
            "--emit-call-schedule", directory / "schedule.jsonl"], ROOT, args.timeout)
        (directory / "rulec.log").write_text(compile_result.stdout + compile_result.stderr)
        versions = {"candidate": args.candidate_include}
        if args.baseline_include:
            versions["baseline"] = args.baseline_include
        builds = {}
        for name, headers in versions.items():
            binary = directory / name
            flags = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                     "-fno-pie", "-no-pie"] if args.sanitize else ["-O2"]
            sources = [directory / "program.c", ROOT / "tools/rulec/datalog_runner.c"]
            if layout.get("matches"):
                started = time.perf_counter()
                build_space_client(binary, sources, *flags, "-Werror", headers=headers.resolve(),
                                   refresh=MATCH_SOURCES)
                build_time = time.perf_counter() - started
            else:
                _, build_time = run([os.environ.get("CC", "cc"), "-std=c11", *flags, "-Wall", "-Wextra", "-Werror",
                    "-I", headers.resolve(), "-I", ROOT, "-I", directory, *sources, "-o", binary], ROOT, args.timeout)
            case, _ = run([binary, directory / "input.txt", "0"], ROOT, args.timeout,
                          status=3 if layout["outputs"] else 0)
            assert not case.stdout and case.stderr.startswith("pending " if layout["outputs"] else "complete ")
            builds[name] = {"build_seconds": build_time, "runs": []}
        expected = read_oracle(oracle, layout)
        raw_outputs = {}
        for trial in range(-1, args.trials):
            names = list(versions)
            if trial % 2:
                names.reverse()
            for name in names:
                result, wall = run([directory / name, directory / "input.txt"], ROOT, args.timeout)
                state, load, solve, work = result.stderr.split()
                if state != "complete":
                    raise ValueError(f"{name} did not complete")
                check_facts(result.stdout, layout, expected)
                previous = raw_outputs.setdefault(name, result.stdout)
                assert result.stdout == previous
                if trial >= 0:
                    builds[name]["runs"].append({"load_seconds": float(load), "solve_seconds": float(solve),
                                                 "wall_seconds": wall, "work": int(work)})
        if "baseline" in versions:
            assert raw_outputs["baseline"] == raw_outputs["candidate"], "answer order changed"
            assert builds["baseline"]["runs"][0]["work"] == builds["candidate"]["runs"][0]["work"]
        for result in builds.values():
            for measure in ("load_seconds", "solve_seconds", "wall_seconds"):
                result["median_" + measure] = statistics.median(sample[measure] for sample in result["runs"])
        summary["strategies"][strategy] = {"lower_seconds": lower_time, "rulec_seconds": rulec_time,
            "fact_counts": {layout["relations"][key]: len(value) for key, value in expected.items()}, "builds": builds}
        print(strategy, summary["strategies"][strategy]["fact_counts"], flush=True)
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
