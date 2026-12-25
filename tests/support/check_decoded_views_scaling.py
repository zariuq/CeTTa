#!/usr/bin/env python3
"""Atoms a match reads are read where they are stored, not decoded.

Usage: check_decoded_views_scaling.py CETTA_RUNTIME_STATS_BINARY

A relation (val (pair a b) c) over a small alphabet holds N atoms, and N
more open atoms (sol (pair a b) c $x) sit in a set.  Matches whose template
is a call, so the native path leaves them to the general machines, read
every atom: in a function's body (the open equation machine), at top level
(the search machine), over a stack, which reads its atoms in turn, and over
the open atoms; the open atoms' alpha-variants are added again and leave the
set as it was.  At N and 4 N atoms the answers are the expected ones, and the
entries the universe decodes are the atoms of the alphabet and the parts
many atoms share, read often enough to be kept, not the atoms: decoded entries
an atom fall by a quarter or more from N to 4 N.

A file of N facts and two equations that a program imports, in PeTTa and in
HE, is stored as it was read: a program keeps the equations, and the facts
are not decoded for it, nor for a library that looks for definitions among
them.
"""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SIZES = (2000, 8000)
FALL = 0.75


def program(atoms):
    side = int(round(atoms ** (1.0 / 3.0))) + 1
    names = [f"s{i}" for i in range(side)]
    lines, kept = [], 0
    for index in range(atoms):
        a = names[index % side]
        b = names[(index // side) % side]
        c = names[(index // (side * side)) % side]
        lines.append(f"(val (pair {a} {b}) {c})")
        kept += c != "s0"
    lines += [
        "(= (keep $p $c) (if (== $c s0) (empty) (kept $p $c)))",
        "(= (scan) (match &self (val $p $c) (keep $p $c)))",
        "!(size-atom (collapse (scan)))",
        "!(size-atom (collapse (match &self (val $p $c) (keep $p $c))))",
        "!(bind! &st (new-space stack))",
        "!(size-atom (collapse (match &self (val $p $c) (add-atom &st (atom $p $c)))))",
        "!(size-atom (collapse (match &st (atom $p $c) (keep $p $c))))",
        "!(bind! &o (new-space set))",
        "!(size-atom (collapse (match &self (val $p $c) (add-atom &o (sol $p $c $x)))))",
        "!(size-atom (collapse (match &self (val $p $c) (add-atom &o (sol $p $c $y)))))",
        "!(size-atom (collapse (match &o (sol $p $c $z) (keep $p $c))))",
    ]
    answers = [str(kept), str(kept), str(atoms), str(kept), str(atoms),
               str(atoms), str(kept)]
    return "\n".join(lines) + "\n", answers


def imported(atoms, work):
    """A program that imports a file of ATOMS facts, half of them of four parts, and
    then the library of transform, which looks through the program's definitions."""
    path = os.path.join(work, f"facts_{atoms}.metta")
    with open(path, "w") as f:
        for index in range(atoms // 2):
            f.write(f"(seen {index} (at {index}))\n"
                    f"(met {index} (at {index}) {index})\n")
        f.write("(= (twice $x) (+ $x $x))\n(= (first) (match &self (seen 1 $p) $p))\n(job 1)\n")
    text = (f"!(import! &self {path})\n"
            "!(import! &self (library lib_transform))\n"
            "!(let (at $n) (match &self (met 7 $p 7) $p) $n)\n"
            f"!(let (at $n) (match &self (seen {atoms // 2 - 1} $p) $p) $n)\n"
            "!(let $l (collapse (transform &self (take (job $n)) (done $n))) (size-atom $l))\n")
    return text, ["7", str(atoms // 2 - 1), "1"]


def run(binary, work, atoms, lang="petta", make=lambda atoms, work: program(atoms)):
    text, answers = make(atoms, work)
    path = os.path.join(work, f"views_{atoms}.metta")
    with open(path, "w") as f:
        f.write(text)
    p = subprocess.run([binary, "--emit-runtime-stats", "--profile", "extended",
                        "--lang", lang, path],
                       cwd=ROOT, capture_output=True, text=True, timeout=600)
    printed = [l.strip("[]") for l in p.stdout.splitlines()
               if not l.startswith("runtime-") and l.strip("[]").isdigit()]
    if p.returncode != 0 or printed != answers:
        print(f"FAIL: {lang}: over {atoms} atoms the matches answered {printed}, "
              f"expected {answers}")
        return None
    for line in (p.stdout + p.stderr).splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[:2] == ["runtime-counter",
                                               "term-universe-lazy-decode"]:
            return int(fields[2])
    return 0


def main():
    binary = os.path.abspath(sys.argv[1])
    decoded = []
    with tempfile.TemporaryDirectory(prefix="cetta-decoded-views-") as work:
        for atoms in SIZES:
            measured = run(binary, work, atoms)
            if measured is None:
                return 1
            decoded.append(measured)
    small, large = decoded
    if large * SIZES[0] > FALL * small * SIZES[1]:
        print(f"FAIL: the universe decoded {small} entries over {SIZES[0]} "
              f"atoms and {large} over {SIZES[1]}")
        return 1
    print(f"PASS: matches read stored atoms in place: {small} and {large} "
          f"entries decoded over {SIZES[0]} and {SIZES[1]} atoms")
    with tempfile.TemporaryDirectory(prefix="cetta-decoded-views-") as work:
        for lang in ("petta", "he"):
            small, large = [run(binary, work, atoms, lang, imported)
                            for atoms in SIZES]
            if small is None or large is None:
                return 1
            if large > small + SIZES[0] // 10:
                print(f"FAIL: {lang}: importing {SIZES[0]} facts decoded {small} "
                      f"entries, importing {SIZES[1]} decoded {large}")
                return 1
            print(f"PASS: {lang}: a file of facts is stored as it was read: {small} "
                  f"and {large} entries decoded for {SIZES[0]} and {SIZES[1]} facts")
    return 0


if __name__ == "__main__":
    sys.exit(main())
