#!/usr/bin/env python3
"""Interpreter fuel for proposing simultaneous access to a scarce pool.

All roles see the same pool. Two other facts are deliberate decoys.
Compare failure with one missing copy to the adjacent successful case.
This measures fuel for the whole query, not instructions, memory or time.
"""
import argparse
from pathlib import Path
import subprocess


def build(n, width, mode):
    item = "(Item blue)" if mode == "open" else "(Item red)"
    pattern = "(Item $x)" if mode == "open" else item
    names = [f"r{i}" for i in range(n)]
    roster = "(Team visit " + " ".join(names) + ")"
    facts = " ".join([item] * width + ["(Other red)"] * 2)
    lines = [f"!(bind! &w (world:new (quote ({facts}))))"]
    for i, name in enumerate(names):
        verb = "read" if mode == "mixed" and i == n - 1 else "take"
        grant = f"(Participant {roster} {name} (Ports) (Rule ({verb} {pattern}) (Out {i})))"
        lines.append(f"!(bind! &{name} (world:grant &w (quote {grant})))")
    lines.append("!(bind! &set (Together " + " ".join("&" + s for s in names) + "))")
    return "\n".join(lines)


def measure(binary, n, width, mode):
    setup = build(n, width, mode)
    program = setup + "\n!(bind! &p (propose &set))\n!(preview &p)"
    receipt = " ".join(f"(r{i} (Out {i}))" for i in range(n))
    expected = f"[(Firing visit {receipt})]\n" if width >= n else "[not-proposed]\n"

    def observe(text, fuel, want):
        proc = subprocess.run([binary, "--quiet", "--lang", "relay", "--fuel", str(fuel),
                               "-e", text], text=True, capture_output=True, timeout=30)
        if proc.returncode == 0 and not proc.stderr and proc.stdout == want:
            return True
        if proc.returncode == 1 and not proc.stdout and "fuel-exhausted" in proc.stderr:
            return False
        raise AssertionError((n, width, mode, fuel, proc))

    if width < n and not observe(setup + "\n!(propose &set)", -1, "[no-match]\n"):
        raise AssertionError("not a shortage")
    lo, hi = 0, 64
    while not observe(program, hi, expected):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if observe(program, mid, expected):
            hi = mid
        else:
            lo = mid
    return hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print("roles copies ground open mixed")
    for n in (5, 7, 8, 12, 24):
        for width in (n-1, n):
            print(n, width, *(measure(binary, n, width, mode)
                              for mode in ("ground", "open", "mixed")))


if __name__ == "__main__":
    main()
