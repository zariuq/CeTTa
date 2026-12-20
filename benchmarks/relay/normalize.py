#!/usr/bin/env python3
"""Measure typed function iteration with used and unused observations.

Each process includes parsing, type checking, reduction and formatting.
The source is shared by the compared executables. The expected terms are
computed from the iteration count, not by normalizing the source.
"""
import argparse
import hashlib
from pathlib import Path
import statistics
import subprocess


def workload(depth, width, used):
    twice = "(fn f (Pi n Nat Nat) (fn x Nat (App f (App f x))))"
    op = "(fn x Nat (succ x))"
    for _ in range(depth):
        op = f"(App {twice} {op})"
    expression = "(App (fn x Nat " + ("x" if used else "zero") + f") (App {op} zero))"
    value = "(succ " * (1 << depth) + "zero" + ")" * (1 << depth) if used else "zero"
    term = result = "zero"
    typ = "Nat"
    for _ in range(width):
        term = f"(Pair {expression} {term})"
        result = f"(Pair {value} {result})"
        typ = f"(Sigma Nat {typ})"
    return f"!(type:normal {term})", f"[(Normal {typ} {result})]\n"


def measure(binary, source, expected):
    args = [str(source)] if isinstance(source, Path) else ["--expr", source]
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
           "/usr/bin/time", "-f", "peak=%M", str(binary),
           "--lang", "relay", *args]
    run = subprocess.run(cmd, text=True, capture_output=True, timeout=60, check=True)
    if run.stdout != expected:
        raise ValueError(f"{binary.name}: incorrect observation")
    stderr = run.stderr.splitlines()
    peak = next(int(line[5:]) for line in stderr if line.startswith("peak="))
    steps = next(int(line.split(",")[0]) for line in stderr if ",instructions:u," in line)
    return steps, peak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    binaries = [p.resolve() for p in opts.binaries]
    for binary in binaries:
        print(binary.name, hashlib.sha256(binary.read_bytes()).hexdigest())
    print("workload binary instructions peak_KiB")
    for mode, depth, width, used in (("tiny", 2, 1, True),
                                    ("demand", 14, 1, True),
                                    ("discard", 15, 8, False)):
        source, expected = workload(depth, width, used)
        samples = {b: [] for b in binaries}
        for i in range(opts.repeat):
            for binary in binaries[::1 if i % 2 == 0 else -1]:
                samples[binary].append(measure(binary, source, expected))
        for binary, results in samples.items():
            print(mode, binary.name, *(statistics.median(c) for c in zip(*results)))


if __name__ == "__main__":
    main()
