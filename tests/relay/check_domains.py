"""Compare sparse finite-domain projections and Hall pruning to Cartesian products."""
import argparse
from itertools import product, combinations
from pathlib import Path
import random
import subprocess


def term(xs):
    return "(" + " ".join(map(str, xs)) + ")"


def cases():
    rng = random.Random(305)
    for n in range(1, 5):
        for _ in range(8):
            ds = [rng.sample([1, 3, 5, 9], rng.randrange(5)) for _ in range(n)]
            text = term(map(term, ds))
            for mode in ("Apart", "Free"):
                assignments = [a for a in product(*ds) if mode == "Free" or len(set(a)) == n]
                for i, row in enumerate(ds):
                    values = [x for x in row if any(a[i] == x for a in assignments)]
                    yield f"(fd:project {text} {mode} {i})", (
                        "Impossible" if not values else f"(Decided {values[0]})"
                        if len(values) == 1 else f"(Open {term(values)})")
            for k in range(1, n + 1):
                for group in combinations(range(n), k):
                    pool = list(dict.fromkeys(x for i in group for x in ds[i]))
                    certificate = f"(Hall {term(group)} {term(pool)})"
                    if len(pool) == k:
                        refined = [row if i in group else [v for v in row if v not in pool]
                                   for i, row in enumerate(ds)]
                        yield f"(fd:refine {text} Apart {certificate})", (
                            f"(Narrowed {term(map(term, refined))})")
                    else:
                        yield f"(fd:refine {text} Apart {certificate})", "Invalidated"
    yield "(fd:project ((1) () (3)) Apart 0)", "Impossible"
    yield "(fd:project ((1 1) (2)) Free 1)", "InvalidInput"
    yield "(fd:project ((1) (2)) Free 2)", "UnknownQuestion"
    yield "(fd:project ((1) (2)) Apart $q)", "InvalidInput"
    yield "(fd:hall ((1) (1)) Apart (0 1))", "(Deficit (0 1) (1))"
    yield "(fd:refine ((1) (2)) Apart (Hall (0) (2)))", "Invalidated"
    yield "(fd:refine ((1) (2)) Apart (Hall (0 0) (1 2)))", "Invalidated"
    yield "(fd:refine ((1) (2)) Free (Hall (0) (1)))", "Invalidated"
    yield "(fd:refine ((1 2) (2)) Apart (Hall (0) (1)))", "Invalidated"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    args = parser.parse_args()
    tests = list(cases())
    source = "!(import! &self fd)\n" + "\n".join("!" + q for q, _ in tests)
    result = subprocess.run([args.binary.resolve(), "--lang", "relay", "--quiet", "-e", source],
                            capture_output=True, text=True, timeout=30, check=True)
    if result.stderr:
        raise AssertionError(result.stderr[:512])
    for (q, expected), actual in zip(tests, result.stdout.splitlines(), strict=True):
        if actual != f"[{expected}]":
            raise AssertionError((q, expected, actual))
    print(f"PASS: {len(tests)} domain projections and Hall checks")


if __name__ == "__main__":
    main()
