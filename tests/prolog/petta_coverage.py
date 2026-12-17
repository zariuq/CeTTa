"""Observe named call sites in the original SWI-PeTTa evaluator."""

from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import petta_corpus_manifest as corpus
from petta_examples import SURPLUS, observe, outcome


def classify(name, reference, candidate, same_stdout, verdict):
    # The reference halts after the scripted REPL expression. The native
    # run must still be live when its supervisor observes that prefix.
    if (name == "repl.metta" and reference.exit == 0 and
            candidate.exit == corpus.PREFIX_SEEN and same_stdout and
            reference.stderr == candidate.stderr):
        return "PREFIX"
    if (reference.exit == candidate.exit == 0 and same_stdout and
            reference.stderr == candidate.stderr):
        return "MATCH"
    if name in SURPLUS and reference.exit == 0 and verdict == "SURPLUS":
        return "SURPLUS"
    if name == "callquoteevalreduce.metta" and reference.exit == 0 and verdict == "DIFF":
        return "DIFF"
    if (name == "definition_order.metta" and reference.exit == candidate.exit == 0 and
            reference.stderr == candidate.stderr and
            reference.stdout.replace("is ((fresh 1)), should ((fresh 1)).",
                                     "is (11), should (11).", 1) == candidate.stdout):
        return "DEFINITION_ORDER"
    if (name == "git_import2.metta" and reference.exit == candidate.exit == 0 and
            same_stdout and not candidate.stderr and reference.stderr == corpus.LOCAL_CLONE_PROGRESS):
        return "GIT_DIAGNOSTICS"
    if (name in {"python.metta", "python_import.metta", "remove_atom_result.metta"}
            and reference.exit == 1 and candidate.exit == 0 and verdict == "PASS"
            and "❌" in reference.stdout and reference.stderr == candidate.stderr):
        return "REFERENCE_FAILURE"
    return "FAIL"


def compare_native(native, base, work, name, entry, check, reference, start, end):
    path = corpus.golden_file(corpus.DEFAULT_GOLDEN_DIR, name)
    golden = path.read_text() if path.is_file() else None
    before = time.time()
    candidate = corpus.run_example(
        "cetta", native, work / "native", name, entry["timeout"],
        fixture=corpus.CONTROLLED_CASES.get(name), overlay=check.overlays.get(name),
        scratch=work, clone_root=base, expected_prefix=golden,
        arguments=("--profile", "extended"))
    after = time.time()
    left = observe(name, reference, start, end)
    right = observe(name, candidate, before, after)
    same = corpus.stdout_observation_equal(
        left, right, entry.get("observation", corpus.STDOUT_EXACT_STREAM))
    try:
        verdict = outcome(entry, candidate, golden)
        status = classify(name, reference, candidate, same, verdict)
    except ValueError as error:
        print(name, error, flush=True)
        status = "FAIL"
    result = dict(status=status, reference_exit=reference.exit, native_exit=candidate.exit,
                  stdout=same, stderr=reference.stderr == candidate.stderr)
    return candidate, result


def check_space_projections(swipl, base, native, work):
    """Compare the original space with the same rows as native clauses."""
    facts = ["U,U", "leaf,[box,leaf]", "V,V"]
    # A rejected projection drops only that proof. A later conjunct
    # sees each surviving proof, including both copies of a row.
    cases = [
        (["X,[box,X]"], "ok", "[ok,ok,ok]"),
        (["X,[box,X]"], "X", "[leaf]"),
        (["X,X"], "ok", "[ok,ok]"),
        (["a,b"], "no", "[]"),
        (["X,[box,X]", "a,a"], "ok", "[ok,ok,ok,ok,ok,ok]"),
        (["X,[box,X]", "a,a"], "X", "[leaf,leaf]"),
    ]
    reference = [f"add_sexp('&probe',[edge,{row}])" for row in facts]
    clauses = work / "projection.pl"
    clauses.write_text("".join(f"edge({row}).\n" for row in facts))
    queries = []
    for i, (patterns, value, _) in enumerate(cases):
        goals = ",".join(f"edge({p}),acyclic_term({value})" for p in patterns)
        rows = ",".join(f"[edge,{p}]" for p in patterns)
        pattern = rows if len(patterns) == 1 else f"[',',{rows}]"
        reference.append(f"findall(A,match('&probe',{pattern},{value},A),R{i}),write(R{i}),nl")
        queries.append(f"findall({value},({goals}),R{i}),write(R{i}),nl")
    expected = "".join(row + "\n" for _, _, row in cases)

    def check(label, command):
        run = subprocess.run(command, text=True, capture_output=True, timeout=30)
        if (run.returncode, run.stdout, run.stderr) != (0, expected, ""):
            raise SystemExit(f"{label} projections returned {run.returncode}, "
                             f"{run.stdout!r}, {run.stderr!r}, expected {expected!r}")

    check("SWI-PeTTa", [swipl, "-q", "-f", "none", "-s", base / "src/spaces.pl",
                        "-g", ",".join(reference), "-t", "halt"])
    for profile in ("iso", "iso-strict"):
        check(profile, [native, "--lang", "prolog", "--profile", profile, "--query",
                        ",".join(queries) + ",halt.", clauses])
    print(f"PASS: {len(cases)} SWI-PeTTa space projections in both native Prolog profiles")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--petta-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native", type=Path, help="Compare the SWI-free PeTTa evaluator")
    args = parser.parse_args()
    base, out = args.petta_dir.resolve(), args.out.resolve()
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    revision = corpus.parse_base(check.manifest["base"])[1]
    if corpus.git_head(base)[1] != revision:
        raise SystemExit(f"expected PeTTa at {revision}")
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    swipl = shutil.which("swipl")
    if not swipl:
        raise SystemExit("use the patched SWI-PeTTa reference installation")
    out.mkdir(parents=True, exist_ok=True)
    sites = defaultdict(set)
    exits = Counter()
    failures = []
    compared = {}
    with tempfile.TemporaryDirectory(dir=out) as directory:
        work = Path(directory)
        root = work / "base"
        corpus.copy_base(base, root)
        if args.native:
            corpus.copy_base(base, work / "native")
            args.native = args.native.resolve()
            check_space_projections(swipl, base, args.native, work)
            os.environ["CETTA_PETTA_SEARCH_MACHINE"] = "1"
        # Keep the original run.sh flags, paths and optional libraries.
        # The temporary launcher adds one goal before initialization(main).
        launcher = work / "swipl"
        launcher.write_text("""#!/bin/sh
exec "$PETTA_REFERENCE_SWIPL" -g 'getenv(petta_probe,File),use_module(File,[]),petta_coverage:start' "$@"
""")
        launcher.chmod(0o700)
        for entry in check.manifest["entries"]:
            name = entry["name"]
            path = work / (name + ".tsv")
            fixture = corpus.CONTROLLED_CASES.get(name)
            if fixture and fixture.get("mode") == "prefix":
                # A supervisor normally stops the live REPL. End it explicitly
                # after the same expression so SWI runs the at_halt observer.
                fixture = dict(fixture, mode="complete",
                               stdin=fixture["stdin"] + "(callPredicate (Predicate (halt 0)))\n")
            env = corpus.fixture_environment(corpus.REPO_ROOT, fixture)
            env.update(PETTA_REFERENCE_SWIPL=swipl, PETTA_COVERAGE_OUTPUT=str(path),
                       petta_probe=str(Path(__file__).with_suffix(".pl").resolve()),
                       PATH=str(work) + os.pathsep + env["PATH"])
            start = time.time()
            run = corpus.run_example(
                "swi", None, root, name, entry["timeout"], fixture=fixture,
                overlay=check.overlays.get(name), scratch=work, clone_root=base,
                environment=env)
            end = time.time()
            corpus.write_run_outputs(out, name, run)
            exits[run.exit] += 1
            if run.exit not in (0, 1) or not path.is_file() or not path.stat().st_size:
                failures.append(name)
                continue
            if name == "repl.metta":
                golden = corpus.golden_file(corpus.DEFAULT_GOLDEN_DIR, name)
                if run.stdout != golden.read_text():
                    failures.append(name)
                    continue
            if args.native:
                candidate, result = compare_native(
                    args.native, base, work, name, entry, check, run, start, end)
                corpus.write_run_outputs(out / "native", name, candidate)
                compared[name] = result
                if result["status"] == "FAIL":
                    failures.append(name)
                if result["status"] != "MATCH":
                    print(f"{name} {result}", flush=True)
            for line in path.read_text().splitlines():
                file, kind, predicate = line.split("\t")
                sites[file, kind, predicate].add(name)
    with (out / "observed.tsv").open("w") as stream:
        print("file\tkind\tindicator\tcount\texamples", file=stream)
        for (file, kind, pred), examples in sorted(sites.items()):
            print(file, kind, pred, len(examples), ",".join(sorted(examples)),
                  sep="\t", file=stream)
    print(f"Reference exits {dict(exits)}, observed {len(sites)} file/indicator pairs")
    if args.native:
        (out / "comparison.json").write_text(json.dumps({
            "base": check.manifest["base"], "examples": compared
        }, sort_keys=True, indent=2) + "\n")
        print("Independent SWI-PeTTa comparison", dict(Counter(
            v["status"] for v in compared.values())))
    if failures:
        raise SystemExit(f"incomplete coverage or unexpected results for {failures}")
    for source, predicate in (("translator.pl", "nb_setarg/3"), ("translator.pl", "(=@=)/2"),
                              ("spaces.pl", "cyclic_term/1"), ("spaces.pl", "db_snapshot_call/2")):
        if not sites.get((source, "site", predicate)):
            raise SystemExit(f"missing SWI call site {source} {predicate}")


if __name__ == "__main__":
    main()
