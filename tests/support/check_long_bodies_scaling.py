#!/usr/bin/env python3
"""An equation may be as long, and nested as deep, as its author likes.

Programs that write programs write such equations: a let* of a thousand
bindings, a chain of a thousand conditions, a sum of a thousand terms.  In
PeTTa, HE and Relay a body that is four times as long costs at most six times
as much to read, prepare and run, from a hundred parts to more than a
thousand.  A part of a long body costs no more, each time it runs, than one of
a short body.  And a body of twenty thousand parts runs."""
import sys

from instruction_count import instructions

GROWTH = 6.0
# Relay's general machine looks a name up through the scopes around it, and the
# first calls of a function are its.
WIDER = {("relay", "cases"): 9.0}


def nested(n, part, end):
    text = end
    for i in range(n, 0, -1):
        text = part(i, text)
    return text


def bindings(n):
    pairs = " ".join(f"($v{i} (+ $v{i - 1} 1))" for i in range(1, n + 1))
    return f"(= (long $v0) (let* ({pairs}) $v{n}))\n"


def choice(n):
    """The first value has two answers, so the whole call is a search."""
    pairs = " ".join(f"($v{i} (+ $v{i - 1} 1))" for i in range(1, n + 1))
    return (f"(= (long $v) (let* (($v0 (superpose ($v (+ $v 1)))) {pairs}) $v{n}))\n"
            "!(long 0)\n")


def shared(n):
    """A head of n levels that share their parts: written out, 2 to the n."""
    return ("(= (tree $n) (if (== $n 0) leaf (let $t (tree (- $n 1)) (node $t $t))))\n"
            f"!(let $t (tree {n}) (add-atom &self (= (known $t) yes)))\n!(known (tree {n}))\n")


# What is written, and what it answers.
KINDS = {
    "a let*": (lambda n: bindings(n) + "!(long 0)\n", lambda n: [[str(n)]]),
    "lets": (lambda n: f"(= (long $v0) {nested(n, lambda i, t: f'(let $v{i} (+ $v{i - 1} 1) {t})', f'$v{n}')})\n"
             "!(long 0)\n", lambda n: [[str(n)]]),
    "conditions": (lambda n: f"(= (sel $x) {nested(n, lambda i, t: f'(if (== $x {i}) (hit {i}) {t})', 'none')})\n"
                   f"!(sel {n})\n!(sel 0)\n", lambda n: [[f"(hit {n})"], ["none"]]),
    "cases": (lambda n: f"(= (sel $x) {nested(n, lambda i, t: f'(case $x (({i} (hit {i})) ($_ {t})))', 'none')})\n"
              f"!(sel {n})\n!(sel 0)\n", lambda n: [[f"(hit {n})"], ["none"]]),
    "arms of a case": (lambda n: "(= (sel $x) (case $x ("
                       + " ".join(f"({i} (hit {i}))" for i in range(1, n + 1))
                       + f")))\n!(sel {n})\n!(sel 1)\n", lambda n: [[f"(hit {n})"], ["(hit 1)"]]),
    "a sum": (lambda n: f"(= (long $x) {nested(n, lambda i, t: f'(+ 1 {t})', '$x')})\n!(long 0)\n",
              lambda n: [[str(n)]]),
    "calls": (lambda n: "(= (inc $x) (+ $x 1))\n"
              f"(= (long $x) {nested(n, lambda i, t: f'(inc {t})', '$x')})\n!(long 0)\n",
              lambda n: [[str(n)]]),
    "data": (lambda n: f"(= (long $x) {nested(n, lambda i, t: f'(P $x {t})', 'nil')})\n"
             "(= (top $x) (let $r (long $x) ok))\n!(top 0)\n", lambda n: [["ok"]]),
    "a let* over a choice": (choice, lambda n: [[str(n), str(n + 1)]]),
    "a head with shared parts": (shared, lambda n: [["true"], ["yes"]]),
}
PETTA_ONLY = ("a let* over a choice", "a head with shared parts")

# HE's reader takes 4,096 levels and a case has three for each part.  A search
# below a long body is the general machine's in HE and Relay.
LANGUAGES = {
    "petta": ([100, 400, 1600], KINDS),
    "he": ([75, 300, 1200], {k: v for k, v in KINDS.items() if k not in PETTA_ONLY}),
    "relay": ([100, 400, 1600], {k: v for k, v in KINDS.items() if k not in PETTA_ONLY}),
}


def printed(language, answers):
    text = " ".join(" ".join(some) if language == "petta" else "[" + ", ".join(some) + "]"
                    for some in answers)
    return text.split()


def main():
    cetta = sys.argv[1]
    wrong = []
    for language, (sizes, kinds) in LANGUAGES.items():
        options = ("--lang", language)
        base = instructions(cetta, "!(+ 1 2)\n", options=options)
        for kind, (program, answers) in kinds.items():
            costs = [instructions(cetta, program(n), printed(language, answers(n)), options) - base
                     for n in sizes]
            ratios = [b / max(a, 1) for a, b in zip(costs, costs[1:])]
            print(f"{language}, {kind} of {', '.join(map(str, sizes))} parts: "
                  + ", ".join(f"{c / 1e6:.0f}M" for c in costs) + " instructions ("
                  + ", ".join(f"{r:.1f}x" for r in ratios) + ")")
            if max(ratios) > WIDER.get((language, kind), GROWTH):
                wrong.append(f"{language}, {kind}")

        # One binding, each time the body runs.
        def turns(n, times):
            return (bindings(n) + "(= (rep $k $c) (if (== $k 0) $c (rep (- $k 1) (+ $c (long $k)))))\n"
                    f"!(rep {times} 0)\n")

        def total(n, times):
            return times * (times + 1) // 2 + n * times

        steps = []
        for n in sizes:
            few, many = 2000000 // n, 4000000 // n
            runs = [instructions(cetta, turns(n, k), printed(language, [[str(total(n, k))]]), options)
                    for k in (few, many)]
            steps.append((runs[1] - runs[0]) / ((many - few) * n))
        print(f"{language}, one binding of a let* that runs again and again: "
              + ", ".join(f"{s:.1f}" for s in steps) + " instructions")
        if max(steps[1:]) > 2 * steps[0] + 10:
            wrong.append(f"{language}, a long let* that runs again and again")

    for language, kind, n in (("petta", "conditions", 20000), ("petta", "lets", 20000),
                              ("petta", "a sum", 20000), ("he", "conditions", 4000),
                              ("he", "a let*", 20000), ("relay", "conditions", 20000),
                              ("relay", "a sum", 20000)):
        program, answers = KINDS[kind]
        instructions(cetta, program(n), printed(language, answers(n)), ("--lang", language))
        print(f"{language}, {kind} of {n} parts: answered")
    # A branch on a thread of its own reads as deep as the program does.
    instructions(cetta, KINDS["conditions"][0](20000)
                 + "!(msort (collapse (hyperpose ((sel 20000) (sel 3) (sel 0)))))\n",
                 "(hit 20000) none (none (hit 3) (hit 20000))".split(),
                 environment={"CETTA_PREPARED_PURE_REFERENCE": "1"})
    print("petta, conditions of 20000 parts in parallel branches: answered")
    if wrong:
        sys.exit("FAIL: a long body costs more for each part than a short one: " + "; ".join(wrong))
    print("PASS: a body costs its length, however long it is and however deep")


if __name__ == "__main__":
    main()
