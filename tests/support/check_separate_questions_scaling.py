#!/usr/bin/env python3
"""What one more question costs in a program with a large function, each
question a line of its own. It may look at each equation for a moment, but
must not prepare or compare them again."""
import os
import sys

from instruction_count import instructions

QUESTIONS = (5, 45)
SMALL, LARGE = 500, 4000
EACH = 1500     # instructions for each further equation


def program(equations, questions):
    lines = [f"(= (e {i} $x) (v {i}))" for i in range(equations)]
    lines += [f"!(e {i} q)" for i in range(1, questions + 1)]
    return "\n".join([*lines, ""])


def answers(language, questions):
    # The answers stand in brackets, except in PeTTa.
    left, right = ("(v", "{})") if language == "petta" else ("[(v", "{})]")
    return [word for i in range(1, questions + 1) for word in (left, right.format(i))]


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []
    for language in ("petta", "he", "relay"):
        costs = []
        for equations in (SMALL, LARGE):
            runs = [instructions(cetta, program(equations, n), answers(language, n), ("--lang", language))
                    for n in QUESTIONS]
            costs.append((runs[1] - runs[0]) / (QUESTIONS[1] - QUESTIONS[0]))
        print(f"{language}: {costs[0] / 1e3:.0f} K a question beside {SMALL} equations, "
              f"{costs[1] / 1e3:.0f} K beside {LARGE}")
        if costs[1] > 1.5 * costs[0] + EACH * (LARGE - SMALL):
            wrong.append(language)
    if wrong:
        sys.exit("FAIL: each question prepares the whole function again in " + ", ".join(wrong))
    print("PASS: one more question does not prepare the function again")


if __name__ == "__main__":
    main()
