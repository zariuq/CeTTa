#!/usr/bin/env python3
"""Measure a large quoted batch as one query, including parse and fold.

Every occurrence contributes, including duplicate readings. The two
sources differ only in whether each reading has a distinct identifier.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import tempfile

from normalize import measure


def workload(n, distinct):
    rows = " ".join(f'(Reading r{i if distinct else 0:06} {"east" if i%2 else "west"} {i%11})'
                    for i in range(n))
    return (f"!(foldl-atom (quote ({rows})) 0 $a $row "
            "(let (Reading $id $source $v) $row (+ $a $v)))\n",
            f"[{sum(i%11 for i in range(n))}]\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 256, 1024, 4096])
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if min(*opts.sizes, opts.repeat) < 1:
        parser.error("positive batch sizes and repeats required")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("records identifiers binary instructions peak_KiB")
    for n in opts.sizes:
        for separate in (False, True):
            source, expected = workload(n, separate)
            results = {b: [] for b in binaries}
            with tempfile.NamedTemporaryFile(mode="w", suffix=".metta") as file:
                file.write(source)
                file.flush()
                for i in range(opts.repeat):
                    for binary in binaries[::1 if i%2 == 0 else -1]:
                        results[binary].append(measure(binary, Path(file.name), expected))
            for binary, samples in results.items():
                print(n, "distinct" if separate else "repeated", binary.name,
                      *(median(c) for c in zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
