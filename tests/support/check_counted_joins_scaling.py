#!/usr/bin/env python3
"""What it costs to count the solutions of a conjunction in PeTTa. A question
that an atom selects reads what the atom selects, however large the space is.
Facts with variables that leave the other patterns the same query cost one
count of it, however many they are."""
import os
import sys

from instruction_count import instructions

OPTIONS = ("--lang", "petta")
QUESTIONS = 100


def selected(facts, asked, body):
    lines = [f"(rule {i} {body.format(i)})\n(name {i} n{i})" for i in range(facts)]
    lines.append("(= (ask $i $n) (if (< $i $n) (let 1 (length (collapse (match &self"
                 " (, (rule $i $r) (name $i $m)) found))) (ask (+ $i 1) $n)) done))")
    return "\n".join([*lines, f"!(ask 0 {asked})", ""])


def arrangements(rows):
    size = 6
    names = " ".join(f"$x{i}" for i in range(size))
    apart = " ".join(f"($x{i} != $x{j})" for i in range(size) for j in range(size) if i != j)
    lines = [f"({i} != {j})" for i in range(size) for j in range(size) if i != j]
    lines += [f"(row {names} {k} ({k} {names}))" for k in range(rows)]
    lines.append(f"!(length (collapse (match &self (, {apart} (row {names} $k $row)) $row)))")
    return "\n".join([*lines, ""])


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []

    def cost(text, answer):
        return instructions(cetta, text, [answer], OPTIONS)

    for kind, body in (("closed facts", "(body b{})"), ("facts with variables", "(body $x $y b{})")):
        costs = [cost(selected(n, QUESTIONS, body), "done") - cost(selected(n, 0, body), "done")
                 for n in (500, 4000)]
        print(f"{kind}: {QUESTIONS} questions cost {costs[0] / 1e6:.1f} M beside 500 of each, "
              f"{costs[1] / 1e6:.1f} M beside 4,000")
        if costs[1] > 3 * max(costs[0], 2_000_000):
            wrong.append(f"{kind}: {costs[1] / costs[0]:.1f} times the cost in a space eight times as large")
    costs = [cost(arrangements(k), str(720 * k)) for k in (1, 40)]
    print(f"arrangements: {costs[0] / 1e6:.1f} M with one row, {costs[1] / 1e6:.1f} M with 40")
    if costs[1] > 1.5 * costs[0]:
        wrong.append(f"arrangements: {costs[1] / costs[0]:.1f} times the cost with 40 rows")
    if wrong:
        sys.exit("FAIL: " + "; ".join(wrong))
    print("PASS: counting reads what is selected, and equal remainders once")


if __name__ == "__main__":
    main()
