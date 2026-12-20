#!/usr/bin/env python3
"""Compare declaration checking with repeated independent proof uses.

Both binaries see the same terms, including unused declarations. The
subterm being projected away is checked, not executed. The observation
is the type of the other component; no source term is replaced by a
precomputed answer. Repeated queries include parsing and session costs.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def workload(n, uses, share):
    value = "(succ " * n + "zero" + ")" * n
    source = f"""(: iterate (Definition (Pi x Nat Nat)
        (fn x (IndG Nat (Params) (fn k Nat)
          (Cases (Case zero zero) (Case succ (fn p (fn ih (succ ih)))))
          (Indices) x))))
(: proof (Definition (Id Nat (Ref iterate {value}) {value}) (Refl {value})))
"""
    item = "(Ref proof)" if share else f"(Refl {value})"
    expression = "(Fst (Pair zero " + item + "))"
    source += f"!(type:infer {expression})\n" * uses
    return source, "[(Typed Nat)]\n" * uses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 150])
    parser.add_argument("--uses", type=int, nargs="+", default=[1, 32])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(opts.sizes) < 0 or min(opts.repeat, *opts.uses) < 1:
        parser.error("nonnegative sizes and positive counts required")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("depth uses operand binary instructions peak_KiB")
    for n in opts.sizes:
        for uses in opts.uses:
            data = {(b, shared): [] for b in binaries for shared in (False, True)}
            for i in range(opts.repeat):
                for pair in list(data)[::1 if i % 2 == 0 else -1]:
                    binary, shared = pair
                    source, expected = workload(n, uses, shared)
                    data[pair].append(measure(binary, source, expected))
            for (binary, shared), samples in data.items():
                print(n, uses, "proof" if shared else "direct", binary.name,
                      *(median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
