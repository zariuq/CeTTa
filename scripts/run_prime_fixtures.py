"""Run independent Prime fixtures with the Makefile's exact command and limit."""
from __future__ import annotations

import argparse
import concurrent.futures
import difflib
from itertools import islice
from pathlib import Path
import subprocess

LIMITED = str(Path(__file__).resolve().parents[1] / "tests/support/limit_processor_time.sh")


def check(program, command, timeout):
    expected = Path(program).with_suffix(".expected")
    if not expected.is_file():
        return f"FAIL: {program} (missing {expected})"
    result = subprocess.run([LIMITED, timeout, *command, "--lang", "prime", program],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        return f"FAIL: {program} (exit {result.returncode}; limit {timeout}s of processor time)"
    # Match the shell's command substitution. Preserve interior whitespace,
    # occurrence order, duplicate answers and diagnostics on stderr.
    actual = result.stdout.rstrip(b"\n")
    wanted = expected.read_bytes().rstrip(b"\n")
    if actual != wanted:
        diff = difflib.unified_diff(wanted.decode(errors="replace").splitlines(),
                                    actual.decode(errors="replace").splitlines(),
                                    fromfile=str(expected), tofile=program, lineterm="")
        return f"FAIL: {program}\n" + "\n".join(islice(diff, 30))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=1, type=int)
    parser.add_argument("--timeout", required=True)
    parser.add_argument("--gate", required=True)
    parser.add_argument("--command", nargs="+", required=True)
    parser.add_argument("--fixtures", nargs="+", required=True)
    args = parser.parse_args()
    passed = failed = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        results = pool.map(lambda program: check(program, args.command, args.timeout),
                           args.fixtures)
        for program, failure in zip(args.fixtures, results):
            if failure is None:
                passed += 1
            else:
                failed += 1
            print(failure or f"PASS: {program}", flush=True)
    print(f"{args.gate}: {passed} passed, {failed} failed")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
