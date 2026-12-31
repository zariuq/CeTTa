#!/usr/bin/env python3
"""A question to a space costs the same however many atoms the space has.

A function asks for the atom that fits a pattern, whose key is known: in a loop, with an
answer, without one, for the first answer, whether there is one, about an expression, in a
space that the loop hands on, and when another atom of the same key and head stands beside
it.  In PeTTa, HE and Relay each question costs at most one and a half times as much in a
space sixteen times as large."""
import sys

from instruction_count import instructions

SIZES = (1000, 16000)
QUESTIONS = (4000, 12000)
GROWTH = 1.5

# The function that asks, its call for key $k, and what the calls add up to for the key k.
KINDS = {
    "with an answer": ("(= (ask $k) (match SELF (row $k $x) $x))", "(ask $k)", lambda k: k + 1),
    "without one": ("(= (ask $k) (case (match SELF (row $k $x) $x) ((Empty 3) ($y $y))))",
                    "(ask (- 0 $k))", lambda k: 3),
    "for the second element": ("(= (ask $k) (match SELF (row $x $k) $x))", "(ask (+ $k 1))",
                               lambda k: k),
    "about a part": ("(= (ask $k) (match SELF (deep $k (p $x $y)) (+ $x $y)))", "(ask $k)",
                     lambda k: 2 * k),
    "whether there is one": ("(= (ask $k) (if NONE 0 1))", "(ask $k)", lambda k: 1),
    "in a space handed on": ("(= (ask $k) (find SELF $k))\n"
                             "(= (find $space $k) (match $space (row $k $x) $x))", "(ask $k)",
                             lambda k: k + 1),
}
NONE = {"relay": "(is-empty (collapse (match SELF (row $k $x) $x)))"}


def program(language, kind, size, questions):
    equation, call, _ = KINDS[kind]
    equation = equation.replace("NONE", NONE.get(
        language, "(== (collapse (match SELF (row $k $x) $x)) ())")).replace("SELF", "&self")
    facts = "".join(f"(row {i} {i + 1})\n(deep {i} (p {i} {i}))\n" for i in range(1, size // 2 + 1))
    key = f"(+ 1 (% $n {size // 2}))"
    return (facts + equation + "\n(= (rep $n $sum) (if (== $n 0) $sum"
            f" (rep (- $n 1) (+ $sum {call.replace('$k', key)}))))\n!(rep {questions} 0)\n")


def answer(language, kind, size, questions):
    total = sum(KINDS[kind][2](1 + n % (size // 2)) for n in range(1, questions + 1))
    return [str(total)] if language == "petta" else [f"[{total}]"]


def main():
    cetta = sys.argv[1]
    wrong = []
    for language in ("petta", "he", "relay"):
        for kind in KINDS:
            costs = []
            for size in SIZES:
                few, many = (instructions(cetta, program(language, kind, size, n),
                                          answer(language, kind, size, n), ("--lang", language))
                             for n in QUESTIONS)
                costs.append((many - few) / (QUESTIONS[1] - QUESTIONS[0]))
            print(f"{language}, a question {kind}: {costs[0]:.0f} instructions in a space of "
                  f"{SIZES[0]} atoms, {costs[1]:.0f} in one of {SIZES[1]}")
            if costs[1] > GROWTH * costs[0]:
                wrong.append(f"{language}, {kind}")
    if wrong:
        sys.exit("FAIL: a question costs more in a larger space: " + "; ".join(wrong))
    print("PASS: a question to a space costs the same however many atoms it has")


if __name__ == "__main__":
    main()
