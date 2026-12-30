#!/usr/bin/env python3
"""Two costs that must not depend on how much else there is.

A function that builds a list with an unknown in every cell returns a value that
the caller has never seen: nothing has to look through it for the caller's own
variable.  Built so in PeTTa, by an `if`, by equations and as an operand.

The first answer of a choice ends the choice.  What it leaves behind is its own
alternatives, however many others are waiting around it.  Asked in Relay, once
for every atom of a match.

Each at a size and at four times that size.  Work is counted in user-space
instructions, start-up taken off, so one run of each decides, whatever the
machine's load.

usage: check_unknowns_and_choices_growth.py CETTA"""
import sys

from instruction_count import instructions, startup

NATURALS = "(= (nat $n) (if (== $n 0) Z (S (nat (- $n 1)))))\n"

# language, name, program, query, answer
PROGRAMS = [
    ("petta", "unknowns in a list built by an if",
     lambda n: "(= (cells $n) (if (== $n 0) Nil (let $r (cells (- $n 1)) (Cons (f $n $y) $r))))\n",
     lambda n: f"(let $l (cells {n}) ok)", "ok"),
    ("petta", "unknowns in a list built by equations",
     lambda n: NATURALS + "(= (cells Z) Nil)\n(= (cells (S $n)) (let $r (cells $n) (Cons (f $n $y) $r)))\n",
     lambda n: f"(let $l (cells (nat {n})) ok)", "ok"),
    ("petta", "unknowns in a list built as an operand",
     lambda n: NATURALS + "(= (cells Z) Nil)\n(= (cells (S $n)) (Cons (f $n $y) (cells $n)))\n",
     lambda n: f"(let $l (cells (nat {n})) ok)", "ok"),
    ("relay", "a first answer beside many alternatives",
     lambda n: "(= (try $x) (let $v (work:once (superpose (quote (1 2 3)))) (+ $x $v)))\n"
               + "".join(f"(n {i})\n" for i in range(n)),
     lambda n: "(let $all (collapse (try (match &self (n $x) $x))) (size-atom $all))", "[%d]"),
]
SMALL, STEP = 2000, 4
LIMIT = 6.0  # in proportion is about 4, in proportion to the square 16


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_unknowns_and_choices_growth.py CETTA")
    cetta = sys.argv[1]
    base = {}
    for lang, name, program, query, answer in PROGRAMS:
        options = ("--lang", lang)
        if lang not in base:
            base[lang] = startup(cetta, options)
        counts = []
        for n in (SMALL, STEP * SMALL):
            expected = answer % n if "%d" in answer else answer
            counts.append(instructions(cetta, program(n) + "!" + query(n) + "\n", [expected], options) - base[lang])
        ratio = counts[1] / max(counts[0], 1)
        detail = "%s, %s: %.1fM instructions at %d, %.1fM at %d (%.1fx)" % (
            lang, name, counts[0] / 1e6, SMALL, counts[1] / 1e6, STEP * SMALL, ratio)
        if ratio > LIMIT:
            sys.exit("FAIL: " + detail)
        print(detail)
    print("PASS: unknowns and choices cost in proportion to their own number")


if __name__ == "__main__":
    main()
