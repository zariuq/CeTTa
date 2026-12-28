#!/usr/bin/env python3
"""Compare the ordered, printed evidence of Transform jobs with serial execution."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def execute(binary, source, profile, workers):
    args = [binary, "--lang", "tcalc"]
    if profile:
        args += ["--profile", profile]
    if workers:
        args += ["-j", str(workers)]
    env = os.environ.copy()
    env.pop("CETTA_TCALC_THREADS", None)
    process = subprocess.run([*args, source], capture_output=True, env=env)
    if process.returncode not in (0, 2):
        raise RuntimeError(f"{source.name} exited {process.returncode} {process.stderr[:200]!r}")
    return process.returncode, process.stdout, process.stderr


def difference(left, right):
    for line, (x, y) in enumerate(zip(left.splitlines(), right.splitlines()), start=1):
        if x != y:
            column = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]),
                          min(len(x), len(y)))
            region = slice(max(0, column - 30), column + 90)
            return f"line {line} column {column + 1}, {x[region]!r} vs {y[region]!r}"
    return f"{len(left)} vs {len(right)} bytes, including final newlines"


def check(binary, path, *, expected=None):
    line = path.read_text().split("\n", 1)[0]
    setting = re.fullmatch(r"(?:;|//|%) profile: (.*)", line)
    profile = setting and setting.group(1)
    reference = execute(binary, path, profile, None)
    if expected is not None:
        actual = (reference[1] + reference[2]).rstrip(b"\n")
        if expected.rstrip(b"\n") != actual:
            raise AssertionError(f"{path.name} serial output, {difference(expected, actual)}")
    for n in (1, 2, 4, 8):
        result = execute(binary, path, profile, n)
        for field, a, b in zip(("exit", "stdout", "stderr"), reference, result):
            if a != b:
                detail = difference(a, b) if isinstance(a, bytes) else f"{a} vs {b}"
                raise AssertionError(f"{path.name} -j {n} {field}, {detail}")


def local_names(binary, work):
    # Workers have different histories of introducing names and assumptions.
    # A missing answer prints the assumptions in whose presence it is absent.
    # Give each worker opportunities to see them in different orders.
    source = HERE / "absence_of_an_answer.tcalc"
    prefix, marker, suffix = source.read_text().partition("(query ")
    queries = (marker + suffix).splitlines()
    if not marker or not all(q.startswith("(query ") for q in queries):
        raise AssertionError("expected a sequence of questions after the declarations")
    program = work / source.name
    for i in range(len(queries)):
        rotated = queries[i:] + queries[:i]
        program.write_text(prefix + "\n".join((rotated + rotated[::-1]) * 4) + "\n")
        check(binary, program)
    return len(queries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", nargs="?", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    if args.work is not None:
        args.work.mkdir(parents=True, exist_ok=True)
    fixtures = sorted(p for p in HERE.iterdir() if p.suffix in {".tcalc", ".chr", ".rho"})
    for path in fixtures:
        check(binary, path, expected=path.with_suffix(".expected").read_bytes())
    with tempfile.TemporaryDirectory(dir=args.work) as work:
        rotations = local_names(binary, Path(work))
    print(f"PASS {len(fixtures)} fixtures, {rotations} context rotations, 1/2/4/8 workers")


if __name__ == "__main__":
    main()
