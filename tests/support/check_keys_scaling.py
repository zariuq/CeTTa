#!/usr/bin/env python3
"""What the first call of a function costs when it has many equations. Before
it, somebody has to find out whether two of them can fit one call. That costs
twice as much for twice as many equations, whatever tells them apart: long
numbers, numbers with one nearest float, keys far inside a term, or a key in
one argument beside a list pattern in another."""
import os
import sys

from instruction_count import instructions, startup

SMALL, LARGE = 500, 1000
WIDE = 2**53 + 1

# The left side of equation {i}, as a function of i.
KINDS = {
    "numbers": lambda i: f"(e (box {i}))",
    "names": lambda i: f"(e (box k{i}))",
    "long numbers": lambda i: f"(e (box {WIDE + 7 * i}))",
    "long and short numbers": lambda i: f"(e (box {WIDE + 7 * i if i % 2 else i}))",
    "long floats": lambda i: f"(e (box {2**60 + 4096 * i}.0))",
    "neighbours with one nearest float": lambda i: f"(e (box {2**60 + i}))",
    "very long neighbours": lambda i: f"(e (box {10**30 + i}))",
    "far inside": lambda i: "(e " + "(in " * 12 + str(i) + ")" * 13,
    "after forty others": lambda i: "(e (row " + "x " * 40 + f"{i}))",
    "in either argument": lambda i: f"(e (box {i}) $x)" if i % 2 else f"(e other (box {i}))",
    "beside a list pattern": lambda i: f"(e (cons $x $rest) (box {i}))",
    "names beside list patterns": lambda i: f"(e (cons $x $rest) (box {i}))" if i % 2 else f"(e k{i} $y)",
}
LANGUAGES = {
    "petta": (("--lang", "petta"), "{}"),
    "he": (("--lang", "he"), "[{}]"),
    "he-compat": (("--lang", "he", "--profile", "he-compat"), "[{}]"),
    "relay": (("--lang", "relay"), "[{}]"),
}


def program(left, equations):
    lines = [f"(= {left(i)} {i})" for i in range(equations)]
    call = left(equations // 2 + 1).replace("(cons $x $rest)", "(cons 1 2)").replace("$x", "q").replace("$y", "q")
    # Asked by another function, the call is compiled together with its caller.
    return "\n".join(lines + [f"(= (ask) {call})", "!(ask)", ""])


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []
    for language, (options, answer) in LANGUAGES.items():
        nothing = startup(cetta, options)
        for kind, left in KINDS.items():
            if language == "he-compat" and kind == "very long neighbours":
                continue        # it has no integers beyond 64 bits
            text = [program(left, equations) for equations in (SMALL, LARGE)]
            expected = [answer.format(equations // 2 + 1) for equations in (SMALL, LARGE)]
            if "(cons" in text[0]:
                expected = [None, None]     # a pattern for lists in PeTTa, a plain name elsewhere
            costs = [instructions(cetta, t, [e] if e else None, options) - nothing
                     for t, e in zip(text, expected)]
            print(f"{language}, {kind}: {costs[0] / 1e6:.0f} M instructions for {SMALL} equations, "
                  f"{costs[1] / 1e6:.0f} M for {LARGE}")
            if costs[1] > 2.6 * costs[0]:
                wrong.append(f"{language}, {kind}")
    if wrong:
        sys.exit("FAIL: the first call costs more than twice as much with twice the equations: "
                 + "; ".join(wrong))
    print("PASS: the first call of a function costs in proportion to its equations, whatever their keys are")


if __name__ == "__main__":
    main()
