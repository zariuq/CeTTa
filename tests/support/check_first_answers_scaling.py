#!/usr/bin/env python3
"""The first answers of a match cost the same in a small and in a large space.

`(once (match ...))` and `(select 2 (match ...))` read a space only as far as
their answers need: the work of a question may at most double from a space of
N atoms to one of 16 N, where reading every atom grows it sixteenfold.  The
first atoms, in the order the space holds them, answer.

Work is counted in user-space instructions, whatever the machine's load, so
one run at each size decides: a question's is what 400 questions cost more
than 200, which leaves out loading the space and preparing it for the first
question.  N is 2,000.

Usage: check_first_answers_scaling.py CETTA [N]
"""
import sys

from instruction_count import instructions

GROWTH = 2.0
TIMES = 200
# HE prints the list of a question's results.
LANES = ((("--lang", "he", "--profile", "extended"), "[{}]"),
         (("--lang", "petta", "--profile", "extended"), "{}"))
QUESTIONS = (("(once (match &self (p $x $y) $x))", "1"),
             ("(once (match &self (p $x $y) (same $x)))", "1"),
             ("(select 2 (match &self (p $x $y) $y))", "(-1 -2)"))


def program(atoms, question, times):
    rows = "".join(f"(p {i} -{i})\n" for i in range(1, atoms + 1))
    return "(= (same $x) $x)\n" + rows + f"!{question}\n" * times


def main():
    cetta = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    failed = False
    for lane, printed in LANES:
        for question, answer in QUESTIONS:
            work = []
            for atoms in (n, 16 * n):
                fewer, more = (
                    instructions(cetta, program(atoms, question, times),
                                 printed.format(answer).split() * times,
                                 options=lane)
                    for times in (TIMES, 2 * TIMES))
                work.append(max(more - fewer, 1) / TIMES)
            ratio = work[1] / work[0]
            verdict = "PASS" if ratio <= GROWTH else "FAIL"
            failed = failed or verdict == "FAIL"
            print(f"{verdict}: {lane[1]}: {question} over {n} and {16 * n} atoms: "
                  f"{work[0] / 1e3:.0f}K and {work[1] / 1e3:.0f}K instructions "
                  f"({ratio:.1f}x, at most {GROWTH:.0f}x)")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
