"""Time equal Transform partitions with different team sizes.

Each job seals a payload inside a returned native abstraction, or advances
a clock. The expected multiset is constructed directly from the input.
The opt-in legacy comparison explores the full state at every chosen step.
"""
import argparse
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


def program(kind, groups, items):
    header = "(step one)(space multiset)(observe outcomes)(budget 100000000)\n"
    if kind == "sealed":
        rule = ("(transform deliver (take (queued $route $payload (x. (@apply $k x))))"
                " (make (returned $route (@apply $k $payload))))\n")
    else:
        rule = "(transform tick (take (clock $route $id)) (make (done $route $id)))\n"
    initial, expected = [], []
    for i in range(groups):
        for j in range(items):
            if kind == "sealed":
                initial.append(f"(queued g{i} p{j} (value. (seal. (pair value seal))))")
                expected.append(f"(returned g{i} (seal. (pair p{j} seal)))")
            else:
                initial.append(f"(clock g{i} p{j})")
                expected.append(f"(done g{i} p{j})")
    return header + rule + "\n".join(initial), "(outcome " + " ".join(sorted(expected)) + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--kind", choices=("sealed", "clocks"), default="sealed")
    parser.add_argument("--groups", type=int, default=8)
    parser.add_argument("--items", type=int, default=32)
    parser.add_argument("--workers", type=int, nargs="+", default=[2, 4, 8])
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--include-legacy", action="store_true")
    args = parser.parse_args()
    if args.groups < 2 or args.items <= 0 or args.repeat <= 0 or min(args.workers) < 2:
        parser.error("use positive items and repeats, and at least two groups and workers")
    counts = sorted(set(args.workers))
    if args.include_legacy:
        counts.insert(0, 1)
    times = {n: [] for n in counts}
    stats = {}
    output = None
    with TemporaryDirectory() as work:
        source = Path(work) / "delivery.tcalc"
        proof = Path(work) / "order.json"
        text, expected = program(args.kind, args.groups, args.items)
        source.write_text(text)
        proof.write_bytes(subprocess.check_output([args.oslf, "--ntt", source]))
        for repeat in range(args.repeat):
            for n in (counts if repeat % 2 == 0 else reversed(counts)):
                start = perf_counter()
                p = subprocess.run([args.oslf, "--run", source, proof, f"threads={n}"],
                                   text=True, capture_output=True, check=True)
                times[n].append((perf_counter() - start) * 1000)
                outcomes = [line for line in p.stdout.splitlines() if line.startswith("(outcome")]
                assert outcomes == [expected] and "(finished true)" in p.stdout and "(cycle false)" in p.stdout
                m = re.search(r"\(states (\d+)\) \(work (\d+)\)", p.stdout)
                states, spent = map(int, m.groups())
                assert states == args.groups * args.items + 1 and spent <= 100000000
                team = 1
                if n > 1:
                    jobs = re.search(r"\((\d+) independent groups, team (\d+)\)", p.stderr)
                    if not jobs:
                        raise SystemExit(f"no physical partition for {n} workers: {p.stderr.strip()}")
                    groups, team = map(int, jobs.groups())
                    assert groups == args.groups and 2 <= team <= n
                    if output is None:
                        output = p.stdout
                    assert output == p.stdout
                stats[n] = (team, states, spent)
    print(f"{args.kind}, {args.groups} groups of {args.items}, {args.repeat} runs each")
    print("requested team states work median_ms min_ms max_ms")
    for n in counts:
        p = times[n]
        print(n, *stats[n], *(f"{v:.3f}" for v in (median(p), min(p), max(p))))


if __name__ == "__main__":
    main()
