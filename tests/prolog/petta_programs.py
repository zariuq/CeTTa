"""Run the pinned PeTTa application on both Prolog implementations."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from petta_examples import corpus, observe


def run(engine, executable, work, base, check, entry, output):
    name = entry["name"]
    fixture = corpus.CONTROLLED_CASES.get(name)
    if fixture and fixture.get("mode") == "prefix":
        # End the same live REPL on both sides after observing its expression.
        fixture = dict(fixture, mode="complete",
                       stdin=fixture["stdin"] + "(callPredicate (Predicate (halt 0)))\n")
    start = time.time()
    result = corpus.run_example(
        engine, executable, work / engine, name, entry["timeout"], fixture=fixture,
        overlay=check.overlays.get(name), scratch=work, clone_root=base)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("petta-dir", "native", "out"):
        parser.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--case", action="append", help="Run just this manifest entry. Repeatable.")
    args = parser.parse_args()
    base = args.petta_dir
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    revision = corpus.parse_base(check.manifest["base"])[1]
    if corpus.git_head(base)[1] != revision:
        raise SystemExit(f"expected PeTTa at {revision}")
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    if not shutil.which("swipl"):
        raise SystemExit("the comparison requires the patched SWI-PeTTa reference")
    entries = check.manifest["entries"]
    if args.case:
        requested = set(args.case)
        missing = requested.difference(e["name"] for e in entries)
        if missing:
            raise SystemExit(f"unknown examples {sorted(missing)}")
        entries = [e for e in entries if e["name"] in requested]
    args.out.mkdir(parents=True, exist_ok=True)
    results = {}
    counts = Counter()
    with tempfile.TemporaryDirectory(dir=args.out) as path:
        work = Path(path)
        for engine in ("swi", "prolog"):
            corpus.copy_base(base, work / engine)
        for entry in entries:
            name = entry["name"]
            oracle = run("swi", None, work, base, check, entry, args.out)
            candidate = run("prolog", args.native, work, base, check, entry, args.out)
            result = compare(oracle, candidate, entry)
            counts[result["status"]] += 1
            results[name] = result
            print(name, result["status"], result["swi_exit"], result["native_exit"],
                  f"{result['swi_seconds']:.3f}s {result['native_seconds']:.3f}s", flush=True)
    report = dict(base=check.manifest["base"], counts=counts, examples=results)
    (args.out / "comparison.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(results)} PeTTa programs, {dict(counts)}")
    if counts["ORACLE_ERROR"] or counts["DIFFERENCE"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
