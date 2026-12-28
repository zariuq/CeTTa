"""Cross-check early observations against every nonempty restriction."""
import argparse
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from transport_support import ROOT, check, run


def subsets(worlds):
    for k in range(len(worlds) + 1):
        yield from combinations(worlds, k)


def seq(xs):
    return "(" + " ".join(map(str, xs)) + ")"


def expected(worlds, rows):
    # Derive the verdict by enumeration, not by the endpoint test.
    counts = {cut: sum(bool(set(cut).intersection(row)) for row in rows)
              for cut in subsets(worlds) if cut}
    now = counts[worlds]
    witness = min(worlds, key=lambda w: counts[w,])
    low = counts[witness,]

    def observe(f):
        if len({f(n) for n in counts.values()}) == 1:
            return f"(Stable {f(now)})"
        check(f(now) != f(low), ("unwitnessed change", f, rows))
        return f"(Changes (Now {f(now)}) (At {witness} {f(low)}))"

    answers = [observe(lambda n: n == 0), observe(int)]
    answers.extend(observe(lambda n: n >= k) for k in range(5))
    return f"[(Survey (Now {now}) (At {witness} {low}) {seq(answers)})]"


def matrix(binary):
    worlds = (0, 1, 2)
    supports = list(subsets(worlds))
    cases = [rows for length in range(4)
             for rows in combinations_with_replacement(supports, length)]
    queries = "(quote (Empty Count (AtLeast 0) (AtLeast 1) (AtLeast 2) (AtLeast 3) (AtLeast 4)))"
    for start in range(0, len(cases), 24):
        group = cases[start:start+24]
        calls = [f"!(census:survey {seq(worlds)} (quote {seq(map(seq, rows))}) {queries})"
                 for rows in group]
        results = run(binary, "!(import! &self census)\n" + "\n".join(calls))
        check(len(results) == len(group), (start, results))
        for rows, got in zip(group, results, strict=True):
            want = expected(worlds, rows)
            check(got == want, (rows, want, got))
    return len(cases)


def controls(binary):
    rows = run(binary, """
!(import! &self census)
!(census:bounds () ((1)))
!(census:ask (1) () Empty)
!(census:ask (1 1) ((1 1) (1) ()) Count)
!(census:ask ((a b) c) (quote (((a b)) (c))) Empty)
!(census:ask (1) ((1)) $query)
!(census:ask (1) ((1)) (AtLeast $n))
!(census:ask (1) ((1)) (AtLeast -2))
!(census:ask (1) ((1)) (AtLeast 1.5))
!(census:ask (1) ((1)) (AtLeast True))
!(census:ask (1 2) ((1) (1) (2)) Parity)
!(census:ask (1) (2) Empty)
!(census:ask (1) ((1 $x)) Count)
!(census:ask (1) (collapse (quote (1))) Count)
!(census:ask (collapse (amb 1 2)) ((1)) Count)
""")
    check(rows == ["[Inconsistent]", "[(Stable True)]", "[(Stable 2)]", "[(Stable False)]"]
          + ["[InvalidObservation]"] * 6 + ["[InvalidSupports]"] * 4, rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    count = matrix(binary)
    print(f"PASS: {count} support bags, 7 observations against all 7 nonempty cuts, invalid inputs")


if __name__ == "__main__":
    main()
