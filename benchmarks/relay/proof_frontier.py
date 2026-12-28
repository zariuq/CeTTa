"""Independent readers of an immutable proof question, shared or fresh."""
import argparse
import json
from pathlib import Path
from statistics import median

from normalize import measure


def workload(n, readers, share, width):
    def term(i):
        return "(S " * i + "(Z)" + ")" * i

    rules = ['(rewrite Start (at T (Z) ~> (S (Z))))',
             '(rewrite Next (at T (S $x) ~> (S (S $x))))']
    for i in range(width):
        rules.extend([f'(result-sort Dead{i} T)', f'(congruence Dead{i} 0 T)',
                      f'(rewrite Exit{i} (at T (S $x) ~> (Dead{i} $x)))'])
    page = f"""(step one)
(result-sort Z T)
(result-sort S T)
(congruence S 0 T)
{' '.join(rules)}
(prove T (Z) ~>* {term(n)})
"""
    source = f"""!(bind! &text {json.dumps(page)})
(= (start) (transform:frontier &text 5000000))
"""
    if share:
        source += "!(bind! &base (start))\n"
    pull = "(work:fork &base)" if share else "(start)"
    source += f"""!(map-atom (range-atom 0 {readers}) $i
   (let* (($owner {pull})
          ((Page ((prove T $x ~>* $y $w)) complete) (take $owner 1))
          ($n (size-atom $w))
          ($_ (work:cancel $owner)))
       $n))"""
    return source, "[()]\n" * (2 if share else 1) + "[(" + " ".join([str(n+1)] * readers) + ")]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depth", type=int, default=32)
    parser.add_argument("--width", type=int, default=0,
                        help="additional terminal alternatives at each positive depth")
    parser.add_argument("--readers", nargs="+", type=int, default=[1, 16])
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    if args.depth < 1 or args.runs < 1 or min(args.readers) < 1 or args.width < 0:
        parser.error("use positive depth, reader count and runs, and nonnegative width")
    binary = args.binary.resolve(strict=True)
    print("depth width readers mode instructions:u peak_KiB")
    for readers in args.readers:
        for share in (False, True):
            source, expected = workload(args.depth, readers, share, args.width)
            rows = [measure(binary, source, expected) for _ in range(args.runs)]
            print(args.depth, args.width, readers, "fork" if share else "fresh",
                  *map(median, zip(*rows)), flush=True)


if __name__ == "__main__":
    main()
