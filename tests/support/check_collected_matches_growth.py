#!/usr/bin/env python3
"""Collecting the answers of a match costs in proportion to their number.

In PeTTa, HE and Relay, each at a number of atoms and at four times as many: all
atoms of one form; and the paths of two edges along a chain, where the second
pattern gets its first name from the first.  A search through all edges for every
edge would cost sixteen times as much.

Work is counted in user-space instructions, start-up taken off, so one run of
each decides, whatever the machine's load.

usage: check_collected_matches_growth.py CETTA"""
import sys

from instruction_count import instructions, startup

# name, query, answer
PROGRAMS = [
    ("all edges", "(let $all (collapse (match &self (edge $x $y) ($y $x))) (size-atom $all))", lambda n: n),
    ("paths of two edges",
     "(let $all (collapse (match &self (, (edge $x $y) (edge $y $z)) ($x $z))) (size-atom $all))",
     lambda n: n - 1),
]
SMALL, STEP = 1000, 4
LIMIT = 7.0  # in proportion is about 4, in proportion to the square 16


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_collected_matches_growth.py CETTA")
    cetta = sys.argv[1]
    for lang in ("petta", "he", "relay"):
        options = ("--lang", lang)
        shown = "%s" if lang == "petta" else "[%s]"
        base = startup(cetta, options)
        for name, query, expected in PROGRAMS:
            counts = []
            for n in (SMALL, STEP * SMALL):
                facts = "".join(f"(edge {i} {i + 1})\n" for i in range(n))
                counts.append(instructions(cetta, facts + "!" + query + "\n", [shown % expected(n)], options) - base)
            ratio = counts[1] / max(counts[0], 1)
            detail = "%s, %s: %.1fM instructions at %d, %.1fM at %d (%.1fx)" % (
                lang, name, counts[0] / 1e6, SMALL, counts[1] / 1e6, STEP * SMALL, ratio)
            if ratio > LIMIT:
                sys.exit("FAIL: " + detail)
            print(detail)
    print("PASS: collected matches cost in proportion to their answers")


if __name__ == "__main__":
    main()
