#!/usr/bin/env python3
"""Compare scoped record withdrawal with flat and binding rows.

Only compare builds passing the withdrawal checks: keeping an unscoped
row by mistake is not a valid cheaper implementation of a missed edit.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import tempfile

from normalize import measure


def workload(n, binders, hit):
    def row(i, name):
        field = f"(fn {name} (Pair {name} {i}))" if binders else f"r{i}"
        return f"(Reading {field} {i})"

    rows = [row(i, "x") for i in range(n-1)]
    target = "(fn x (Pair x 7))" if binders else "7"
    proposal = "(fn other (Pair other 7))" if binders else "7"
    if not hit:
        proposal = proposal.replace("7", "8")
    rows.append(f"(= (last-reading) {target})")
    rows.append(f"!(remove-atom &self (quote (= (last-reading) {proposal})))")
    # Inspect the last equation directly, without a second linear scan
    # constructing the same temporary syntax as the withdrawal itself.
    rows.append("!(last-reading)")
    retained = "(Lam (Pair (idx 0) 7))" if binders else "7"
    return "\n".join(rows)+"\n", "[()]\n[" + ("(last-reading)" if hit else retained) + "]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 2048, 8192])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(*opts.sizes, opts.repeat) < 1:
        parser.error("positive batch sizes and repeats required")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("records fields withdrawal binary instructions peak_KiB")
    for n in opts.sizes:
        for binders in (False, True):
            for hit in (False, True):
                source, expected = workload(n, binders, hit)
                results = {b: [] for b in binaries}
                with tempfile.NamedTemporaryFile(mode="w", suffix=".metta") as file:
                    file.write(source)
                    file.flush()
                    for i in range(opts.repeat):
                        for b in binaries[::1 if i%2 == 0 else -1]:
                            results[b].append(measure(b, Path(file.name), expected))
                for b, samples in results.items():
                    print(n, "binding" if binders else "flat", "hit" if hit else "miss",
                          b.name, *(median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
