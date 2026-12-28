"""One term under distinct scope policies. Include preparation and all answers."""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure


KEYS = [("Seal", 0), ("Abs", 0), ("Call", 0), ("Call", 1), ("Lift", 0), ("Drop", 0)]


def workload(n, retain):
    # Both x occurrences cross Call, but only the first crosses Lift.
    # Neither Abs binds a variable that is used from outside its body.
    term = "(Abs (fn x (Call (Lift x) (Call x (Seal (Abs (fn y y)))))))"
    sensitive = {("Call", 0), ("Call", 1), ("Lift", 0)}
    policies = [[key for i, key in enumerate(KEYS) if mask & (1 << i)] for mask in range(n)]
    cuts = " ".join("(" + " ".join(f'("{op}" {i})' for op, i in xs) + ")" for xs in policies)
    expected = " ".join("True" if sensitive.isdisjoint(xs) else "False" for xs in policies)
    if retain:
        op = """(let (Watching $needs $test) (syntax:watch Sealed "Term" $t 60000)
    (map-atom $policies $cuts
       (case ($test $cuts) ((InScope True) ((Captures $xs) False) ($other $other)))))"""
    else:
        op = """(map-atom $policies $cuts
    (case (syntax:prove Sealed $cuts "Term" $t 60000)
       (((Admitted $a) True) ((NotDerived Sealed) False) ($other $other))))"""
    src = f"""!(import! &self syntax)
!(let* (($t (quote {term})) ($policies (quote ({cuts}))))
   {op})"""
    return src, f"[()]\n[({expected})]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 16, 64])
    args = parser.parse_args()
    if args.runs < 1 or min(args.sizes) < 1 or max(args.sizes) > 2 ** len(KEYS):
        parser.error("use positive runs and between 1 and 64 distinct policies")
    binary = args.binary.resolve(strict=True)
    print("policies mode instructions:u peak_KiB")
    for n in args.sizes:
        for keep in (False, True):
            rows = [measure(binary, *workload(n, keep)) for _ in range(args.runs)]
            print(n, "watch" if keep else "fresh", *map(median, zip(*rows)), flush=True)


if __name__ == "__main__":
    main()
