#!/usr/bin/env python3
"""Measure a selected read with publication to a growing separate destination.

The pure match column is a non-writing comparison, not another way of
performing the write. Includes start-up, parsing and output. Requires perf
for user instructions, or GNU time for peak resident memory in KiB.
"""
import argparse
from pathlib import Path
from statistics import median
import subprocess


def measure(binary, count, queries, select, rss):
    source = [f"(Edge {i} {i + 1})" for i in range(count)]
    source.append("!(bind! &dst (new-space))")
    expected = []
    for i in range(queries):
        k = count - 1 - i % count
        source.append(f"!(reflect (transform:commit-one &self (read (Edge {k} $x)) (Found $x) &dst))"
                      if select else f"!(match &self (Edge {k} $x) (Found $x))")
        expected.append(f"[(Found {k + 1})]")
    tool = ["/usr/bin/time", "-f", "%M,RSS,"] if rss else [
        "perf", "stat", "-x,", "-e", "instructions:u", "--"]
    cmd = [*tool, binary, "--quiet", "--lang", "relay", "-e", "\n".join(source)]
    process = subprocess.run(cmd, capture_output=True, text=True, timeout=60, check=True)
    if process.stdout.splitlines() != expected:
        raise AssertionError((count, queries, process.stdout[:300]))
    key = ",RSS," if rss else ",instructions:u,"
    readings = [int(line.split(",")[0]) for line in process.stderr.splitlines() if key in line]
    if len(readings) != 1:
        raise ValueError(process.stderr)
    return readings[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--against", type=Path)
    parser.add_argument("--rss", action="store_true", help="measure peak RSS instead of instructions")
    args = parser.parse_args()
    modes = [(args.binary, True), (args.binary, False)]
    if args.against:
        modes.insert(0, (args.against, True))
    print("peak RSS (KiB)" if args.rss else "user instructions")
    print("rows queries", "baseline" if args.against else "", "transform match")
    for n in (10, 2000):
        for k in (1, 400):
            print(n, k, *(median(measure(exe.resolve(strict=True), n, k, write, args.rss)
                                for _ in range(3)) for exe, write in modes))


if __name__ == "__main__":
    main()
