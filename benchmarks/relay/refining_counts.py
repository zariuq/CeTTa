#!/usr/bin/env python3
"""Minimum successful interpreter fuel for refining an unfinished count.

The answer is always the number of earlier rows plus the late row.
Each intermediate packet fills a different field of that late row.
Fuel is a reproducible work account, not an instruction or wall-clock
measurement. The open case deliberately keeps bindings on earlier rows.
"""
import argparse
from pathlib import Path
import subprocess


def workload(width, packets, mode):
    rows = f"(reflect (range-atom 0 {width}))"
    if mode != "closed":
        rows = f"(chain {rows} $i (chain (unify $field $i) $_ row))"
    last = "($field 0) ($x 1)" if mode == "restrict" else "($x 1)"
    names = [f"$v{i}" for i in range(packets)]
    earlier = " ".join(f"($_ (work:refine $h (quote (({key} {i})))))"
                       for i, key in enumerate(names))
    return (f"!(let* (($h (search (count (collapse (amb {rows} (Tail (+ $x 1) "
            f"{' '.join(names)})))))) ($_ (take $h 8)) {earlier} "
            f"($_ (work:refine $h (quote ({last}))))) (take $h 8))")


def minimum(binary, width, packets, mode):
    source = workload(width, packets, mode)
    remaining = min(width, 1) if mode == "restrict" else width
    expected = f"[(Page ({remaining+1}) complete)]\n"

    def completes(fuel):
        trial = subprocess.run([binary, "--quiet", "--lang", "relay", "--fuel", str(fuel),
                                "-e", source], text=True, capture_output=True, timeout=30)
        if trial.returncode == 0 and trial.stdout == expected and not trial.stderr:
            return True
        if trial.returncode == 1 and "fuel-exhausted" in trial.stderr and not trial.stdout:
            return False
        raise AssertionError((width, packets, fuel, trial))

    if not completes(-1):
        raise AssertionError("unlimited observation failed")
    lo, hi = 0, 64
    while not completes(hi):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if completes(mid):
            hi = mid
        else:
            lo = mid
    return hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    binary = parser.parse_args().binary.resolve(strict=True)
    modes = ("closed", "conditional", "restrict")
    print("earlier_rows intermediate_packets closed_fuel conditional_fuel restrict_fuel")
    for width in (0, 64, 512):
        for packets in (0, 8):
            print(width, packets, *(minimum(binary, width, packets, mode) for mode in modes))


if __name__ == "__main__":
    main()
