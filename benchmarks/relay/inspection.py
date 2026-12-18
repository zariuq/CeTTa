#!/usr/bin/env python3
"""Measure generation and use of inspection evidence.

The two builders answer the same question about an eager computation,
not the cheaper question of its numerical result. Include the basis,
translation, type checking and counting. Compare the full ordered trees
separately. With --before also measure scope operations on a left spine.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import subprocess

from normalize import measure


def program(mode, width, n):
    term = "(rec.f $k)"
    body = term
    for _ in range(1, width):
        body = f"(App (App (fn x Nat (fn y Nat x)) {body}) {term})"
    expression = "(succ " * n + "zero" + ")" * n
    return f"""!(import! &self relay_inspection)
!(bind! &base (module:install (quote (Source))))
!(bind! &doc (quote (Source
    (Record (: rec.f (Pi x Nat Nat)))
    (Record (= (rec.f zero) zero))
    (Record (= (rec.f (succ $k)) {body})))))
!(bind! &i (inspect:{mode} &base Nat &doc))
!(bind! &tree (inspect:read &i (quote ({expression}))))
"""


def expected_tree(width, n):
    tree = "(Node zero ())"
    for _ in range(n):
        edges = " ".join([f"((Field 0) {tree})"] * width)
        tree = f"(Node succ ({edges}))"
    return "[()]\n" * 5 + f"[{tree}]\n"


def left(n):
    term = "(" * n + "(fn x (Box x))" + " payload)" * n
    return f"!(let $t (quote {term}) (== $t (scope:fresh (scope:generalize $t))))"


def compare(rows, repeat):
    data = {k: [] for k in rows}
    for i in range(repeat):
        for k in list(rows)[::1 if i % 2 == 0 else -1]:
            data[k].append(measure(*rows[k]))
    return [(k, *map(median, zip(*group))) for k, group in data.items()]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--before", type=Path)
    parser.add_argument("--depths", nargs="+", type=int, default=[2, 6, 10])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1 or min(args.depths) < 0:
        parser.error("use positive repetitions and nonnegative depths")
    binary = args.binary.resolve(strict=True)
    print("current", sha256(binary.read_bytes()).hexdigest())
    if args.before:
        prior = args.before.resolve(strict=True)
        print("before", sha256(prior.read_bytes()).hexdigest())
        print("depth version instructions peak_KiB")
        for n in (4, 12, 16, 19):
            rows = {k: (b, left(n), "[True]\n") for k, b in [("before", prior), ("now", binary)]}
            for sample in compare(rows, args.repeat):
                print(n, *sample, flush=True)
    print("width depth entries evidence instructions peak_KiB")
    for n in args.depths:
        for width in (1, 2):
            rows = {}
            count = n + 1 if width == 1 else 2**(n+1) - 1
            for mode in ("occurrences", "install"):
                setup = program(mode, width, n)
                run = subprocess.run([binary, "--lang", "relay", "--expr",
                                      setup + "!(inspect:unfold &tree)"],
                                     text=True, capture_output=True, check=True, timeout=60)
                if run.stdout != expected_tree(width, n):
                    raise AssertionError((mode, width, n))
                rows[mode] = (binary, setup + "!(inspect:count &tree)",
                              "[()]\n" * 5 + f"[(Entries {count})]\n")
            for sample in compare(rows, args.repeat):
                print(width, n, count, *sample, flush=True)


if __name__ == "__main__":
    main()
