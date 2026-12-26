"""Run the pinned PeTTa application on both Prolog implementations."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from petta_examples import corpus, observe


def application_arguments(base):
    """Mirror the pinned run.sh's literal stack allowance on entry to main/0."""
    script = (base / "run.sh").read_text(encoding="utf-8")
    options = set(re.findall(r"(?m)^\s*swipl\s+.*?--stack[_-]limit=(\S+)", script))
    if not options:
        return ()
    match = re.fullmatch(r"(\d+)([kmg]?)", next(iter(options)), re.I)
    if len(options) != 1 or not match:
        raise SystemExit("Cannot determine a single stack allowance from the PeTTa launcher")
    amount, suffix = match.groups()
    size = int(amount) * 1024 ** ("", "k", "m", "g").index(suffix.lower())
    return ("--query", f"set_prolog_flag(stack_limit,{size}),main,halt.")


def run(engine, executable, work, base, check, entry, output, original=False, patience=1,
        arguments=()):
    name = entry["name"]
    fixture = corpus.CONTROLLED_CASES.get(name)
    if fixture and fixture.get("mode") == "prefix":
        # End the same live REPL on both sides after observing its expression.
        fixture = dict(fixture, mode="complete",
                       stdin=fixture["stdin"] + "(callPredicate (Predicate (halt 0)))\n")
    start = time.time()
    result = corpus.run_example(
        engine, executable, work / engine, name, patience * entry["timeout"], fixture=fixture,
        overlay=None if original else check.overlays.get(name), scratch=work, clone_root=base,
        arguments=arguments)
    end = time.time()
    corpus.write_run_outputs(output / engine, name, result)
    try:
        observation = observe(name, result, start, end)
    except (ValueError, IndexError):
        observation = None
    return result, observation


def compare(reference, candidate, entry):
    left, a = reference
    right, b = candidate
    same = a is not None and b is not None and corpus.stdout_observation_equal(
        a, b, entry.get("observation", corpus.STDOUT_EXACT_STREAM))
    if left.exit not in (0, 1):
        status = "ORACLE_ERROR"
    elif right.exit != left.exit or not same or left.stderr != right.stderr:
        status = "DIFFERENCE"
    elif left.exit == 1:
        status = "REFERENCE_FAILURE_MATCH"
    else:
        status = "MATCH"
    return dict(status=status, stdout=same, stderr=left.stderr == right.stderr,
                normalized_stdout_exact=left.stdout == right.stdout,
                swi_exit=left.exit, native_exit=right.exit,
                swi_seconds=left.seconds, native_seconds=right.seconds)


def upstream_units(root, args):
    results = {}
    for unit in ("alpha_unique", "parser_swrite", "new_space", "type_chains"):
        source = root / "tests" / f"test_{unit}.pl"
        count = len(re.findall(r"^test\(", source.read_text(), re.MULTILINE))
        goal = f"run_tests({unit})" if unit in ("alpha_unique", "type_chains") else "run_tests"
        cmd = [args.native, "--lang", "prolog", "--profile", "swi",
               "--query", goal + ",halt.", source]
        if unit in ("alpha_unique", "new_space"):
            cmd.extend(["--", "--silent"])
        proc = subprocess.run(cmd, cwd=root, stdin=subprocess.DEVNULL,
                              text=True, capture_output=True, timeout=120)
        # Every test has its line on the error stream, and nothing else is there.
        passed = re.findall(rf"^% \[\d+/{count}\] .* passed \(.*\)$", proc.stderr, re.MULTILINE)
        if (not count or proc.returncode or proc.stdout or len(passed) != count or
                len(proc.stderr.splitlines()) != count):
            raise SystemExit(f"{unit} failed ({proc.returncode})\n{proc.stdout}{proc.stderr}")
        results[unit] = count
        print(f"{unit} PASS {count}", flush=True)
    return results


def upstream_examples(entries, args, check, source):
    # Follow the selection and assertion protocol of the upstream test.sh.
    # Execute one program at a time, retaining the local package fixture.
    skip = {"repl.metta", "llm_cities.metta", "torch.metta", "greedy_chess.metta",
            "git_import2.metta"}
    results = {}
    with tempfile.TemporaryDirectory(dir=args.out) as path:
        work = Path(path)
        corpus.copy_base(source, work / "prolog")
        units = {} if args.case else upstream_units(work / "prolog", args)
        for entry in entries:
            name = entry["name"]
            if name in skip:
                continue
            actual, _ = run("prolog", args.native, work, args.petta_dir, check, entry,
                            args.out, original=True, patience=args.patience, arguments=args.arguments)
            rows = [r for r in actual.stdout.splitlines() if "is " in r and " should " in r]
            passed = sum("✅" in r for r in rows)
            ok = actual.exit == 0 and passed > 0 and not any("❌" in r for r in rows)
            results[name] = dict(exit=actual.exit, seconds=actual.seconds, passed=passed, ok=ok)
            print(name, "PASS" if ok else "FAIL", passed, flush=True)
    if not results:
        raise SystemExit("No upstream self-checks selected")
    (args.out / "upstream.json").write_text(json.dumps(
        dict(base=check.manifest["base"], examples=results, units=units),
        indent=2, sort_keys=True) + "\n")
    if units:
        print(f"{sum(units.values())} tests from {len(units)} Prolog suites")
    failures = [name for name, result in results.items() if not result["ok"]]
    print(f"{len(results)} unmodified PeTTa programs, "
          f"{sum(r['passed'] for r in results.values())} successful assertions")
    if failures:
        raise SystemExit(f"Failed upstream self-checks: {failures}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("petta-dir", "native", "out"):
        parser.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--case", action="append", help="Run just this manifest entry. Repeatable.")
    parser.add_argument("--patience", type=int, default=1, metavar="N",
                        help="Wait N times as long as the manifest says.")
    parser.add_argument("--upstream", action="store_true",
                        help="Run the original test.sh suites and examples without invoking SWI.")
    parser.add_argument("--committed", action="store_true",
                        help="Read the manifest revision with git archive, excluding local edits.")
    args = parser.parse_args()
    revision = corpus.parse_base(corpus.load_manifest(corpus.DEFAULT_MANIFEST)["base"])[1]
    if not args.committed and corpus.git_head(args.petta_dir)[1] != revision:
        raise SystemExit(f"expected PeTTa at {revision}")
    args.out.mkdir(parents=True, exist_ok=True)
    if args.committed:
        from petta_chainer_compat import archive_tree
        with tempfile.TemporaryDirectory(dir=args.out) as path:
            return check_programs(args, archive_tree(args.petta_dir, revision, Path(path) / "base"))
    return check_programs(args, args.petta_dir)


def check_programs(args, base):
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    entries = check.manifest["entries"]
    if args.case:
        requested = set(args.case)
        missing = requested.difference(e["name"] for e in entries)
        if missing:
            raise SystemExit(f"unknown examples {sorted(missing)}")
        entries = [e for e in entries if e["name"] in requested]
    args.arguments = application_arguments(base)
    if args.upstream:
        return upstream_examples(entries, args, check, base)
    if not shutil.which("swipl"):
        raise SystemExit("the comparison needs SWI-Prolog")
    results = {}
    counts = Counter()
    with tempfile.TemporaryDirectory(dir=args.out) as path:
        work = Path(path)
        for engine in ("swi", "prolog"):
            corpus.copy_base(base, work / engine)
        for entry in entries:
            name = entry["name"]
            oracle = run("swi", None, work, args.petta_dir, check, entry,
                         args.out, patience=args.patience)
            candidate = run("prolog", args.native, work, args.petta_dir, check, entry, args.out,
                            patience=args.patience, arguments=args.arguments)
            result = compare(oracle, candidate, entry)
            counts[result["status"]] += 1
            results[name] = result
            print(name, result["status"], result["swi_exit"], result["native_exit"],
                  f"{result['swi_seconds']:.3f}s {result['native_seconds']:.3f}s", flush=True)
    report = dict(base=check.manifest["base"], counts=counts, examples=results,
                  native_arguments=args.arguments)
    (args.out / "comparison.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(results)} PeTTa programs, {dict(counts)}")
    if counts["ORACLE_ERROR"] or counts["DIFFERENCE"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
