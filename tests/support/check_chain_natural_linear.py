#!/usr/bin/env python3
"""The natural ancestor query over a chain runs on the heap machines in both
dialects with work and retained memory linear in the chain's length.
Doubling the chain at most doubles the match lookups the query makes, through the
position index or the decoded atoms (PeTTa's natural query leaves the index
at 4096 atoms), and the peak bytes of the arenas its evaluation holds.
Lookups, not key probes: a key probe also counts the collision steps of a
hash table whose placement each process draws at random."""

import os
import subprocess
import sys
import tempfile

SIZES = (1024, 2048, 4096)
RULES = ("(= (ancestors $c) (match &self (parent $p $c) $p))\n"
         "(= (ancestors $c) (match &self (parent $p $c) (ancestors $p)))\n")
NATURAL = "!(let $a (unique (ancestors p0x0)) (ancestor p0x0 $a))\n"
WORK = ("match-position-index-lookup", "match-decoded-lookup")
MEMORY = ("eval-arena-live-bytes-peak", "scratch-arena-live-bytes-peak")


def natural(n):
    facts = "".join(f"(parent p{i}x0 p{i - 1}x0)\n" for i in range(1, n + 1))
    return facts + RULES + NATURAL


def run(binary, directory, lang, name, n, text):
    path = os.path.join(directory, f"{name}_{lang}_{n}.metta")
    with open(path, "w") as handle:
        handle.write(text)
    proc = subprocess.run(
        [binary, "--emit-runtime-stats", "--lang", lang, "--profile",
         "extended", path],
        capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        sys.exit(f"FAIL: {name} ({lang}) at {n} exited {proc.returncode}")
    counters = {}
    for line in proc.stderr.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "runtime-counter":
            counters[parts[1]] = int(parts[2])
    if any(m not in counters for m in MEMORY):
        sys.exit("FAIL: memory counters missing from the runtime statistics")
    return (proc.stdout, sum(counters.get(w, 0) for w in WORK),
            sum(counters[m] for m in MEMORY))


def linear(values, slack):
    return all(larger <= 2.25 * smaller + slack
               for smaller, larger in zip(values, values[1:]))


def main():
    binary = sys.argv[1]
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        for lang in ("he", "petta"):
            work, memory = [], []
            for n in SIZES:
                out, probes, held = run(binary, directory, lang, "natural",
                                        n, natural(n))
                if out.count("(ancestor p0x0 ") != n:
                    sys.exit(f"FAIL: natural ({lang}) at {n} answered "
                             f"{out.count('(ancestor p0x0 ')} ancestors")
                work.append(probes)
                memory.append(held)
            if not linear(work, 1000) or not linear(memory, 1 << 20):
                sys.exit(f"FAIL: natural chain ({lang}) grows faster than "
                         f"its length: lookups {work}, held bytes {memory}")
            print(f"PASS: {lang} chain natural is linear (lookups {work}, "
                  f"held bytes {memory})")


if __name__ == "__main__":
    main()
