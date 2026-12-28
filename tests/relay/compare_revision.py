#!/usr/bin/env python3
"""Independent disjoint-subset search and optional live PeTTaChainer comparison."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isclose
from pathlib import Path
import argparse
import json
import random
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def subsets(xs):
    for bits in product((False, True), repeat=len(xs)):
        yield tuple(x for x, bit in zip(xs, bits) if bit)


def reference(offers, live, scale):
    best, winners = Q(0), []
    for selection in subsets(offers):
        ids = tuple(i for _, support, *_ in selection for i in support)
        if len(set(ids)) != len(ids) or set(ids) - set(live):
            continue
        weights = [scale * c / (1 - c) for _, _, _, c in selection]
        total = sum(weights, Q(0))
        if total == 0 or total < best:
            continue
        if total > best:
            best, winners = total, []
        positive = sum(w*s for w, (_, _, s, _) in zip(weights, selection))
        names = " ".join(sorted(x[0] for x in selection))
        basis = " ".join(sorted(ids))
        winners.append(f"(Estimate ({names}) ({basis}) (STV {positive/total} {total/(scale+total)}))")
    return best, sorted(winners)


def claims(offers):
    result = []
    for name, support, s, c in offers:
        path = f"(Given {support[0]})"
        for v in support[1:]:
            path = f"(Both {path} (Given {v}))"
        result.append(f"(Report {name} arrived {path} (STV {s} {c}))")
    return "(" + " ".join(result) + ")"


EXAMPLE = (("bridge", "ab", Q(1, 10), Q(3, 5)),
           ("west", "a", Q(3, 4), Q(1, 2)), ("east", "b", Q(1), Q(1, 2)))

# The two paths in advancing.metta share s. The lab uses only d.
STATIONS = (("left", "ls", Q(3, 4), Q(1, 2)),
            ("right", "rs", Q(3, 4), Q(1, 2)), ("lab", "d", Q(1), Q(1, 2)))


def workloads():
    for order in permutations(EXAMPLE):
        yield order, "ab", 800
    for order in permutations(STATIONS):
        yield order, "dlrs", 800
    rng = random.Random(9843)
    for i in range(20):
        seed = "abcd" if i % 2 else "abc"
        rows = [(f"r{j}", rng.sample(seed, 1 + rng.randrange(min(3, len(seed)))),
                 Q(rng.randrange(9), 8), Q(rng.randrange(1, 5), 5))
                for j in range(1 + i % 7)]
        yield rows, seed, rng.choice([800, 1, Q(3, 8)])

def check_relay(binary):
    count = 0
    for series, (offers, alphabet, scale) in enumerate(workloads()):
        prelude = ["!(import-as! &self revision rev)",
                   f"!(bind! &i (rev:compile arrived {scale} (quote {claims(offers)})))"]
        expected = []
        for live in subsets(alphabet):
            cut = "(" + " ".join(live) + ")"
            prelude.append(f"!(rev:at &i (quote {cut}))")
            expected.append((live, *reference(offers, live, scale)))
        p = subprocess.run([binary, "--lang", "relay", "-e", "\n".join(prelude)],
                           text=True, capture_output=True, timeout=90, cwd=ROOT)
        lines = p.stdout.splitlines()
        if p.returncode or p.stderr or lines[:2] != ["[()]", "[()]"] or len(lines) != 2+len(expected):
            raise AssertionError((series, p.returncode, p.stderr[:300], p.stdout[:300]))
        for line, (live, best, winners) in zip(lines[2:], expected):
            if not winners:
                if line != "[(NoEvidence arrived)]":
                    raise AssertionError((series, live, line))
            else:
                start = f"[(Alternatives arrived {best} ("
                rows = re.findall(r"\(Estimate \([^()]*\) \([^()]*\) \(STV [^()]*\)\)", line)
                if line != start + " ".join(rows) + "))]" or sorted(rows) != winners:
                    raise AssertionError((series, offers, scale, live, winners, line))
            count += 1
    print("Relay vs exhaustive disjoint subsets:", count, "live cuts")


def check_petta(run, chainer):
    main = (chainer / "pettachainer" / "metta" / "petta_chainer.metta").resolve(strict=True)
    source = [f"!(import! &self {json.dumps(str(main))})"]
    for name, support, s, c in EXAMPLE + STATIONS:
        source.append(f"(= (arrival {name}) (target (world ctx Nil) "
                      f"(rule-proof {name} {' '.join(support)}) (STV {float(s)} {float(c)})))")
    orders = [order for panel in (EXAMPLE, STATIONS)
              for order in permutations(row[0] for row in panel)]
    for x, y, z in orders:
        source.append(f"!(merge-proof-atoms (merge-proof-atoms (arrival {x}) (arrival {y})) "
                      f"(arrival {z}))")
    p = subprocess.run(["bash", str(run.resolve(strict=True)), "--silent", "/dev/stdin"],
                       input="\n".join(source)+"\n", text=True, capture_output=True, timeout=90)
    got = re.findall(r"\(STV ([0-9.]+) ([0-9.]+)\)", p.stdout)
    if p.returncode or len(got) != len(orders):
        raise AssertionError((p.returncode, p.stdout[:300], p.stderr[:300]))
    for order, outcome in zip(orders, got):
        # A pairwise choice cannot recover an offer it discarded.
        # Meeting the bridge before its two rivals combine selects it.
        # The stations tie, and either can combine with the lab.
        expected = (Q(1, 10), Q(3, 5)) if "bridge" in order[:2] else (Q(7, 8), Q(2, 3))
        if not all(isclose(float(x), float(y), rel_tol=1e-12) for x, y in zip(outcome, expected)):
            raise AssertionError((order, outcome, expected))
        print("PeTTaChainer", ",".join(order), *outcome)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--petta", type=Path, help="path to PeTTa run.sh")
    parser.add_argument("--chainer", type=Path, help="PeTTaChainer source checkout")
    args = parser.parse_args()
    check_relay(args.binary.resolve(strict=True))
    if args.petta or args.chainer:
        if not (args.petta and args.chainer):
            parser.error("supply both --petta and --chainer")
        check_petta(args.petta, args.chainer)


if __name__ == "__main__":
    main()
