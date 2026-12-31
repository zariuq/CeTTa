#!/usr/bin/env python3
"""What a call costs when its function has many equations. The call finds its
equation by any part that tells the equations apart, also inside an argument,
and also when two equations fit some calls. So it costs the same beside 500
equations as beside 4,000."""
from math import isqrt
from random import Random
import os
import sys

from instruction_count import instructions

CALLS = 200
SMALL, LARGE = 500, 4000

# How the equations differ: the left side of equation {i}, and the call.
KINDS = {
    "pair of arguments": ("(e {a} {b})", "(e 7 0)"),
    "first argument": ("(e {i} $x)", "(e 7 q)"),
    "second argument": ("(e $x k{i})", "(e q k7)"),
    "inside an argument": ("(e (box {i}) $x)", "(e (box 7) q)"),
    "deep inside": ("(e a (box (in $x {i})))", "(e a (box (in q 7)))"),
}


def program(left, call, equations, calls, second):
    side = isqrt(equations - 1) + 1

    def head(i):
        return left.format(i=i, a=i % side, b=i // side)

    lines = [f"(= {head(i)} (v {i}))" for i in range(equations)]
    if "{a}" in left:
        # Neither coordinate comes in runs. Merely skipping between
        # two long posting lists would still depend on the grid width.
        Random(909).shuffle(lines)
    if second:      # the call for 8 has two answers, so the function as a whole is a search
        lines.append(f"(= {head(8)} (v 80))")
    lines += ["(= (number (v $n)) $n)",
              f"(= (ask $n $sum) (if (== $n 0) $sum (let $r {call} (ask (- $n 1) (+ $sum (number $r))))))",
              f"!(ask {calls} 0)", ""]
    return "\n".join(lines)


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []
    for language, answer in (("petta", "{}"), ("he", "[{}]")):
        for kind, (left, call) in KINDS.items():
            for second in (False, True):
                costs = []
                for equations in (SMALL, LARGE):
                    runs = [instructions(cetta, program(left, call, equations, calls, second),
                                         [answer.format(7 * calls)], ("--lang", language))
                            for calls in (0, CALLS)]
                    costs.append((runs[1] - runs[0]) / CALLS)
                name = f"{language}, {kind}{', two fit one call' if second else ''}"
                print(f"{name}: {costs[0] / 1e3:.1f} K a call beside {SMALL} equations, "
                      f"{costs[1] / 1e3:.1f} K beside {LARGE}")
                if costs[1] > 1.5 * costs[0] + 2500:
                    wrong.append(name)
    if wrong:
        sys.exit("FAIL: the cost of a call grows with the equations of its function: "
                 + "; ".join(wrong))
    print("PASS: a call finds its equation by any part of it, however many equations there are")


if __name__ == "__main__":
    main()
