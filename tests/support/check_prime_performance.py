"""Check the large Prime ground truths and compare work on the same host."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

from check_ordinary_performance import (build_baseline, instruction_verdict,
                                        parse_perf, stage_candidate)


def observe(binary, program, expected, wrapper, watchdog=None):
    command = [*wrapper, str(binary), "--lang", "prime", str(program)]
    with tempfile.NamedTemporaryFile() as output:
        perf = ["perf", "stat", "--no-big-num", "-x", ";", "-o", output.name,
                "-e", "instructions:u", "--", *command]
        # An operational backstop for a runaway candidate. A slow reference
        # on a slow host sets its own scale. Wall time never awards a pass.
        if watchdog is not None:
            perf = ["timeout", "--kill-after=10", str(watchdog), *perf]
        start = time.monotonic()
        result = subprocess.run(perf, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        instructions = parse_perf(output.read().decode()).get("instructions:u")
    actual = result.stdout.rstrip(b"\n")
    return dict(exit=result.returncode, seconds=elapsed, instructions=instructions,
                matches=actual == expected, stdout_sha256=hashlib.sha256(actual).hexdigest())


def verdict(base, candidate):
    for role, run in (("baseline", base), ("candidate", candidate)):
        if run["exit"]:
            return "fail", f"{role} exit {run['exit']}"
        if not run["matches"]:
            return "fail", f"{role} output differs from expected"
        if not run["instructions"] or run["instructions"] < 0:
            return "unavailable", f"{role} instructions unavailable"
    old = base["instructions"]
    delta = candidate["instructions"] - old
    status, _ = instruction_verdict([delta], [old])
    return status, f"{old} -> {candidate['instructions']} instructions ({delta / old:+.3%})"


def check(program, baseline, candidate, wrapper):
    row = dict(program=str(program))
    try:
        expected = program.with_suffix(".expected").read_bytes().rstrip(b"\n")
        row["baseline"] = observe(baseline, program, expected, wrapper)
        row["candidate"] = observe(candidate, program, expected, wrapper,
                                   watchdog=4 * row["baseline"]["seconds"]
                                   if row["baseline"]["exit"] == 0 else None)
        row["status"], row["reason"] = verdict(row["baseline"], row["candidate"])
    except OSError as error:
        row.update(status="unavailable", reason=str(error))
    print(f"{row['status'].upper()}: {program} {row['reason']}", flush=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--baseline-rev", default="HEAD~1")
    parser.add_argument("--wrapper", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--fixtures", type=Path, nargs="+", required=True)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root, work = Path.cwd(), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    report = work / "prime-performance.json"
    report.unlink(missing_ok=True)
    candidate = stage_candidate(root, args.candidate.resolve(), work)
    baseline = (args.baseline.resolve() if args.baseline else
                build_baseline(root, args.baseline_rev, work))
    if not baseline.is_file():
        parser.error("no baseline executable")
    wrapper = [str(args.wrapper.resolve())] if args.wrapper else []
    # The repeatable wrapper must use the binary under measurement, even
    # when make exported a default for other invocations.
    if wrapper:
        import os
        os.environ.pop("CETTA_WRAPPED_BIN", None)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(lambda p: check(p, baseline, candidate, wrapper), args.fixtures))
    result = dict(baseline=str(baseline), candidate=str(candidate), rows=rows)
    report.write_text(json.dumps(result, indent=2) + "\n")
    passed = sum(row["status"] == "pass" for row in rows)
    print(f"test-prime-large-examples: {passed} passed, {len(rows) - passed} failed")
    return int(passed != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())
