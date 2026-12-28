"""Whole-process cost of neutral application and folds with a wide case table.

Verify the full normal form or the written source and target of a locally
selected translation. Case count, not the number of folds, varies here.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure


def chain(width, project):
    domain, f = "Nat", "f"
    expected, head = "Nat", "(idx 0)"
    for _ in range(width):
        if project:
            domain = f"(Sigma b {domain} Nat)"
            expected = f"(Sigma {expected} Nat)"
        domain = f"(Pi a Nat {domain})"
        expected = f"(Pi Nat {expected})"
        f, head = f"(App {f} (Fst (Pair zero zero)))", f"(App {head} zero)"
        if project:
            f, head = f"(Fst {f})", f"(Fst {head})"
    return (f"!(type:normal (fn f {domain} {f}))",
            f"[(Normal (Pi {expected} Nat) (Lam {expected} {head}))]\n")


def table(width, all_rows):
    declarations = " ".join(f"(tag{i} Sum)" for i in range(width))
    methods = " ".join(f"(Case tag{i} (succ zero))" for i in range(width - 1))
    return f"""(: Sum (Inductive 0 (Sort 0) (Constructors {declarations})))
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &q (quote (Has (Refl zero) (Id Nat (IndG Sum (Params) (fn t Nat)
     (Cases {methods} (Case tag{width - 1} zero)) (Indices) tag{width - 1}) zero))))
!(let (Translation $sig $ss $src $dst $article) (interface:translate-one &m &q {"All " if all_rows else ""}5000000)
     (and (== $src &q) (== $dst &q)))""", "[()]\n" * 4 + "[True]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binaries = [p.resolve(strict=True) for p in args.binaries]
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    print("workload width binary instructions peak_KiB")
    for kind, widths in (("apply", (2, 12, 20)), ("project", (2, 8, 12)),
                         ("all", (2, 8, 16)), ("focused", (2, 8, 16))):
        for width in widths:
            source, expected = (table(width, kind == "all") if kind in ("all", "focused")
                                else chain(width, kind == "project"))
            samples = {p: [] for p in binaries}
            for i in range(args.repeat):
                for binary in binaries[::1 if i % 2 == 0 else -1]:
                    samples[binary].append(measure(binary, source, expected))
            for binary, results in samples.items():
                print(kind, width, binary.name, *(median(col) for col in zip(*results)), flush=True)


if __name__ == "__main__":
    main()
