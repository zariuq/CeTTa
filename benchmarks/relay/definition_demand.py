"""Cost of choosing which implementations a translated proof may unfold.

Compare the same named source and exact destination. "given" supplies
a sufficient list, "auto" computes it, and "all" keeps every definition.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure


def client(n, needed, mode):
    names = [f"r{i}" for i in range(n)]
    declarations = ["(: pivot (Definition Nat zero))"]
    term, ty = "(Refl zero)", "(Id Nat (Ref pivot) zero)"
    for i, name in enumerate(names):
        value = "zero"
        if not needed:
            # Numeric reports whose values may change independently.
            value = (f"(IndG Nat (Params) (fn k Nat) (Cases (Case zero zero) "
                     f"(Case succ (fn k (fn h (succ h))))) (Indices) "
                     + "(succ " * (1 + i % 4) + "zero" + ")" * (1 + i % 4) + ")")
        declarations.append(f"(: {name} (Definition Nat {value}))")
        ref = f"(Ref {name})"
        a, t = (f"(Id Nat {ref} zero)", "(Refl zero)") if needed else ("Nat", ref)
        term, ty = f"(Pair {t} {term})", f"(Sigma x{i} {a} {ty})"
    active = ["pivot", *(names if needed else [])]
    policy = {"all": "All", "auto": "", "given": "(quote (Using (" + " ".join(active) + ")))"}[mode]
    shown = 1 + n if mode == "all" else len(active)
    src = "\n".join(declarations) + f"""
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &q (quote (Has {term} {ty})))
!(let (Translation $sig $slots $a $b $p) (interface:translate-one &m &q {policy} 5000000)
     (CheckedBoth (== $a &q) (== $b &q) (size-atom (interface:visible $slots))))"""
    return src, "[()]\n" * 4 + f"[(CheckedBoth True True {shown})]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("workload extra mode instructions peak_KiB")
    for n, needed in ((0, False), (2, False), (6, False), (12, False), (6, True)):
        rows = {name: [] for name in ("all", "auto", "given")}
        order = list(rows)
        for rep in range(args.repeat):
            for mode in order:
                rows[mode].append(measure(binary, *client(n, needed, mode)))
            order = order[1:] + order[:1]
        for mode, samples in rows.items():
            print("compute" if needed else "report", n, mode,
                  *(median(column) for column in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
