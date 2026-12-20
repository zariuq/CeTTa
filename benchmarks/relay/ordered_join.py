#!/usr/bin/env python3
"""Measure a full two-leg search on plain occurrences, not a fused count.

Inputs, expected answers and repetitions are shared between executables.
The observer requests a complete page, with duplicate and ordered results.
Each sample includes startup, input, index construction, matching and output.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
from statistics import median

from normalize import measure


def workload(shape, n):
    # A branch-local join key, a broad posting whose every row contributes,
    # and a non-structural source forcing the ordinary contextual reader.
    left = [(i, i % n) for i in range(n + 1)]
    right = [(i, i + 1) for i in reversed(range(n))]
    if shape == "broad":
        left = [(0, 0), (1, 0)]
        right = [(0, i) for i in reversed(range(n))]
    right.append(right[0])
    rows = [f"(request {i} {k})" for i, k in left]
    rows.extend(f"(reply {k} {v})" for k, v in right)
    if shape == "contextual":
        rows.append("(ctx (Contextual 0 (reply 0 hidden)))")
        right.append((0, "hidden"))
    answers = [f"(Pair {i} {v})" for i, k in reversed(left)
               for j, v in reversed(right) if k == j]
    join = "(match &self (, (request $i $k) (reply $k $v)) (Pair $i $v))"
    rows.append(f"!(take (search {join}) {len(answers) + 1})")
    return "\n".join(rows), "[(Page (" + " ".join(answers) + ") complete)]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", nargs="+", type=int, default=[4, 32, 256])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min([opts.repeat, *opts.sizes]) <= 0:
        parser.error("use positive sizes and repetitions")
    # Dense relations have their own encounter order, with open rows first.
    os.environ["CETTA_SPACE_DENSE"] = "off"
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("workload n binary median_instructions peak_KiB")
    for shape in ("selective", "broad", "contextual"):
        for n in opts.sizes:
            source, expected = workload(shape, n)
            samples = {b: [] for b in binaries}
            for i in range(opts.repeat):
                for binary in binaries[::1 if i % 2 == 0 else -1]:
                    samples[binary].append(measure(binary, source, expected))
            for binary, results in samples.items():
                print(shape, n, binary.name, *(median(c) for c in zip(*results)), flush=True)


if __name__ == "__main__":
    main()
