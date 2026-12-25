#!/usr/bin/env python3
"""Measure repeated withdrawal queries on overlapping evidence.

Each pair of sources is reported jointly and individually. A joint
report is heavier than either singleton, but lighter than the two
together. The correct answer therefore contains every live singleton.
All routes must agree on every selected name and exact truth value.
"""
import argparse
from fractions import Fraction
import hashlib
from pathlib import Path
import statistics

from normalize import measure


def workload(n, route, repeat):
    labels = [f"i{i:03d}" for i in range(2*n)]
    rows = []
    for i, (a, b) in enumerate(zip(labels[::2], labels[1::2])):
        rows.extend([f"(Report g{i} q (Both (Given {a}) (Given {b})) (STV 1/10 3/5))",
                     f"(Report {a} q (Given {a}) (STV 3/4 1/2))",
                     f"(Report {b} q (Given {b}) (STV 1 1/2))"])
    code = ["!(import-as! &self revision rev)", "!(bind! &rows (quote ("+" ".join(rows)+")))"]
    split = "rev:single" if route == "flat" else "rev:components"
    index = f"(rev:plan {split} q 800 &rows)"
    if route != "fresh":
        code.append(f"!(bind! &index {index})")
        index = "&index"
    output = ["[()]"] * len(code)
    for k in range(repeat):
        ids = [i for i in range(len(labels)) if k == 0 or i != (k-1) % len(labels)]
        live = "("+" ".join(labels[i] for i in ids)+")"
        mean = Fraction(sum(3 + i % 2 for i in ids), 4 * len(ids))
        weight = len(ids) * 800
        tv = f"(STV {mean} {Fraction(weight, weight+800)})"
        code.append(f"!(rev:at {index} {live})")
        output.append(f"[(Alternatives q {weight} ((Estimate {live} {live} {tv})))]")
    return "\n".join(code), "\n".join(output)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 2, 3])
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--queries", type=int, default=9)
    parser.add_argument("--routes", nargs="+", choices=("flat", "factored", "fresh"),
                        default=["flat", "factored", "fresh"])
    opts = parser.parse_args()
    if min([opts.repeat, opts.queries, *opts.sizes]) <= 0:
        parser.error("use positive sizes")
    binary = opts.binary.resolve(strict=True)
    print(binary.name, hashlib.sha256(binary.read_bytes()).hexdigest())
    print("groups queries route instructions peak_KiB")
    for n in opts.sizes:
        data = {r: [] for r in opts.routes}
        for i in range(opts.repeat):
            for route in opts.routes[::1 if i % 2 == 0 else -1]:
                src, expected = workload(n, route, opts.queries)
                data[route].append(measure(binary, src, expected))
        for route, samples in data.items():
            print(n, opts.queries, route, *(statistics.median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
