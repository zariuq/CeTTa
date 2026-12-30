#!/usr/bin/env python3
"""An absent answer costs one step, however many calls wait for it.

Four programs in PeTTa, HE and Relay, each at a size and at four times that
size: a loop that asks in every step whether there is an answer; a recursion
whose last call has none, taken by one arm Empty above all its waiting calls;
one with such an arm at every level; and one whose last call has two answers,
which every level's case hands on.  All cost in proportion to their size.  Work
that is done again at every level for the levels below it, or a search for the
arm through the calls between, would cost sixteen times as much.

Work is counted in user-space instructions, start-up taken off, so one run of
each decides, whatever the machine's load.

usage: check_absent_answers_growth.py CETTA"""
import sys

from instruction_count import instructions, startup

DEFINITIONS = """
(= (even $n) (if (== (% $n 2) 0) $n (empty)))
(= (loop $n $a)
   (if (== $n 0) $a (loop (- $n 1) (case (even $n) ((Empty $a) ($x (+ $a 1)))))))
(= (down $n) (if (== $n 0) (empty) (+ 1 (down (- $n 1)))))
(= (bottom $n) (case (down $n) ((Empty bottom) ($x $x))))
(= (levels $n)
   (if (== $n 0) (empty) (case (levels (- $n 1)) ((Empty 0) ($x (+ $x 1))))))
(= (either) left)
(= (either) right)
(= (handed $n)
   (if (== $n 0) (either) (case (handed (- $n 1)) ((Empty none) ($x $x)))))
"""
# name, query, answer, the smaller size
PROGRAMS = [
    ("a question in every step of a loop", "(loop {n} 0)", lambda n: n // 2, 20000),
    ("one arm above a recursion", "(bottom {n})", lambda n: "bottom", 20000),
    ("an arm at every level", "(levels {n})", lambda n: n - 1, 20000),
    ("two answers through every level", "(let $all (collapse (handed {n})) (size-atom $all))",
     lambda n: 2, 500),
]
STEP = 4
LIMIT = 7.0  # in proportion is about 4, in proportion to the square 16


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_absent_answers_growth.py CETTA")
    cetta = sys.argv[1]
    for lang in ("petta", "he", "relay"):
        options = ("--lang", lang)
        shown = "%s" if lang == "petta" else "[%s]"
        base = startup(cetta, options)
        for name, query, expected, small in PROGRAMS:
            counts = []
            for n in (small, STEP * small):
                counts.append(instructions(
                    cetta, DEFINITIONS + "!" + query.format(n=n) + "\n",
                    [shown % expected(n)], options) - base)
            ratio = counts[1] / max(counts[0], 1)
            detail = "%s, %s: %.1fM instructions at %d, %.1fM at %d (%.1fx)" % (
                lang, name, counts[0] / 1e6, small, counts[1] / 1e6, STEP * small, ratio)
            if ratio > LIMIT:
                sys.exit("FAIL: more than in proportion: " + detail)
            print("PASS: " + detail)


if __name__ == "__main__":
    main()
