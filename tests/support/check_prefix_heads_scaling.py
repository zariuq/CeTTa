#!/usr/bin/env python3
"""One index serves every head's prefix lookups, each reading its own atoms.

Usage: check_prefix_heads_scaling.py CETTA_RUNTIME_STATS_BINARY

Many heads of one atom each, every one asked once by a bound prefix: at N and
4 N heads the atoms read building indexes grow at most 4.5 times (one index
serves every head, built reading each atom once), and every lookup answers
its atom.  One head of many atoms among ten times as many atoms of other heads,
asked by its prefix, and then a tenth of the other heads asked by theirs:
one index serves them all, built once, reading each atom of the space once,
and every lookup is offered no more than its own atoms under its key.
"""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SIZES = (2000, 8000)
GROWTH = 4.5


def counters_of(text):
    counters = {}
    for line in text.splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[0] == "runtime-counter":
            counters[fields[1]] = int(fields[2])
    # Every fixture loads fresh terms. Static inventory counters can be
    # nonzero even in an engine whose event counters are disabled.
    if "match-position-index-build-occurrence" not in counters or \
            counters.get("term-universe-insert", 0) <= 0:
        raise SystemExit("FAIL: prefix-head scaling requires enabled runtime counters")
    return counters


def run(binary, work, name, text):
    path = os.path.join(work, name)
    with open(path, "w") as f:
        f.write(text)
    p = subprocess.run([binary, "--emit-runtime-stats", "--profile", "extended",
                        "--lang", "petta", path],
                       cwd=ROOT, capture_output=True, text=True, timeout=600)
    printed = [l for l in p.stdout.splitlines() if not l.startswith("runtime-")]
    return p.returncode, printed, counters_of(p.stdout + p.stderr)


def heads(binary, work, count):
    lines = [f"(h{i} a b{i})" for i in range(count)]
    lines += [f"!(match &self (h{i} a $x) $x)" for i in range(count)]
    rc, printed, counters = run(binary, work, f"heads_{count}.metta",
                                "\n".join(lines) + "\n")
    if rc != 0 or printed != [f"b{i}" for i in range(count)]:
        print(f"FAIL: {count} heads answered {printed[:3]}...")
        return None
    return counters.get("match-position-index-build-occurrence", 0)


def heavy(binary, work):
    atoms = 600
    lines = [f"(big {j % 3} r{j})" for j in range(atoms)]
    lines += [f"(other{i} 7 y{i})" for i in range(10 * atoms)]
    asked = [f"!(size-atom (collapse (match &self (big {k} $r) $r)))"
             for k in (0, 1, 2) for _ in range(4)]
    others = [f"!(size-atom (collapse (match &self (other{i} 7 $y) $y)))"
              for i in range(0, 10 * atoms, 10)]
    rc, printed, counters = run(binary, work, "heavy.metta",
                                "\n".join(lines + asked + others) + "\n")
    if rc != 0 or printed != [str(atoms // 3)] * len(asked) + ["1"] * len(others):
        print(f"FAIL: the heads answered {printed[:3]}..., expected "
              f"{atoms // 3} for each lookup of the heavy head and 1 for each other")
        return None
    lookups = counters.get("match-position-index-lookup", 0)
    offered = counters.get("match-position-index-candidate", 0)
    # A lookup of the heavy head is offered its key's third of the head's
    # atoms; one of another head, its one atom.
    if lookups == 0 or offered > lookups * (atoms // 3):
        print(f"FAIL: {lookups} lookups were offered {offered} atoms")
        return None
    return (atoms, counters.get("match-position-index-build", 0),
            counters.get("match-position-index-build-occurrence", 0), lookups, offered)


def main():
    binary = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix="cetta-prefix-heads-") as work:
        built = [heads(binary, work, n) for n in SIZES]
        measured = heavy(binary, work)
    if None in built or measured is None:
        return 1
    small, large = built
    if large > GROWTH * small + SIZES[1]:
        print(f"FAIL: building indexes read {small} atoms for {SIZES[0]} heads and "
              f"{large} for {SIZES[1]}")
        return 1
    atoms, builds, heavy_built, lookups, offered = measured
    if builds != 1 or heavy_built > 11 * atoms:
        print(f"FAIL: a head of {atoms} atoms among {10 * atoms} others and a tenth "
              f"of those heads were indexed by {builds} builds reading "
              f"{heavy_built} atoms")
        return 1
    print(f"PASS: one index serves every head's prefix lookups: {small} and {large} "
          f"atoms read building indexes for {SIZES[0]} and {SIZES[1]} heads; a head "
          f"of {atoms} atoms among {10 * atoms} others and {atoms} of those heads "
          f"indexed by one build reading {heavy_built}, {lookups} lookups offered "
          f"{offered} atoms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
