#!/usr/bin/env python3
"""Compare two order-independence checks on the same closed Transform programs.

An experiment needs its own job plus the one shared instrument. Each
returns that instrument and adds its report. Every prefix in every order
is possible. Simultaneous disjoint consumption would instead refuse.
This benchmark includes program construction, checking, witness runs,
commit, output, and process startup; the observations compared are the
receipt's successor and the resulting store. It does not time the cost of
printing a different certificate as if it were the same byte stream.
"""
import argparse
import hashlib
from pathlib import Path
import statistics

from normalize import measure


def workload(n, cover):
    jobs = " ".join(f"(Job j{i})" for i in range(n))
    grants = " ".join(f"&g{i}" for i in range(n))
    state = " ".join(["(Instrument)"] + sorted(f"(Report j{i})" for i in range(n)))
    lines = [f"!(bind! &hall (world:new (quote ((Instrument) {jobs}))))"]
    for i in range(n):
        lines.append(f"""!(bind! &g{i} (world:grant &hall (quote (Transform (
            (step one) (transform experiment (take (Instrument) (Job j{i}))
                                        (make (Instrument) (Report j{i})))) (observe Instrument Report)))))""")
    cost = f"(cover {n})" if cover else str(n * 2 ** (n - 1))
    lines += [f"!(bind! &round (Joint {cost} {grants}))",
              "!(commit &round (propose &round))", "!(world:facts &hall)"]
    expected = "[()]\n" * (n + 2)
    expected += f"[(Committed (Round {cost} (Observed {state})))]\n[({state})]\n"
    return "\n".join(lines), expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 8, 12])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    binary = opts.binary.resolve()
    print(binary.name, hashlib.sha256(binary.read_bytes()).hexdigest())
    print("events policy instructions peak_KiB")
    for n in opts.sizes:
        if n < 1:
            parser.error("sizes must be positive")
        runs = {kind: [] for kind in ("subset", "cover")}
        for i in range(opts.repeat):
            for kind in list(runs)[::1 if i % 2 == 0 else -1]:
                source, expected = workload(n, kind == "cover")
                runs[kind].append(measure(binary, source, expected))
        for kind, samples in runs.items():
            print(n, kind, *(statistics.median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
