"""An equality with one proof using all functions and one proving the inputs equal."""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure


def workload(count):
    names = [f"f{i}" for i in range(count)]
    ds = " ".join(f"(Record (: {f} (Definition (Pi x Nat Nat) (fn x zero))))" for f in names)
    term, ty = "zero", "Nat"
    for f in names:
        lhs, rhs = (f"(Ref {f} (Ref {k}))" for k in ("left", "right"))
        term = f"(Pair (Refl {lhs}) {term})"
        ty = f"(Sigma p (Id Nat {lhs} {rhs}) {ty})"
    source = f"""!(import! &self reasons)
!(bind! &m (module:install (quote (Source (Record (: left (Definition Nat zero)))
    (Record (: right (Definition Nat zero))) {ds}))))
!(bind! &pair (quote (Has {term} {ty})))
!(let* (($h (reasons:search &m &pair 5000000)) ((Page $xs $how) (take $h {3+2*count})))
  (Results $how (map-atom $xs $x
     (case $x (((Reason $s $p) (Via $s)) ((Unresolved $u $why) $u) ($bad Invalid))))))"""
    gaps = " ".join(f"(Without ({f} {k}))" for f in names for k in ("left", "right"))
    return source, "[()]\n" * 3 + f"[(Results complete ((Via ({' '.join(names)})) (Via (left right)) {gaps}))]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    print("functions instructions peak_KiB")
    for n in (1, 3, 6):
        runs = [measure(args.binary.resolve(strict=True), *workload(n)) for _ in range(args.repeat)]
        print(n, *(median(column) for column in zip(*runs)), flush=True)


if __name__ == "__main__":
    main()
