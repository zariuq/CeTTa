#!/usr/bin/env python3
"""What a function with many equations costs when it changes while the program
runs. In every round it gets an equation, or loses one, and a question
follows. The round costs the same beside 500 equations as beside 4,000: the
others are not prepared again, also when the question has two answers or
none. PeTTa still compares a removed equation with each of the others, which
has to stay far below preparing them."""
import os
import sys

from instruction_count import instructions

ROUNDS = (10, 60)
SMALL, LARGE = 500, 4000

# What a round does, the question after it and by how many instructions its
# cost may grow for each further equation.
KINDS = {
    "an equation added, then a call":
        ("(add-atom &self (= (m $n) (v 3)))", "(m $n)", 0),
    "an equation added, then a match":
        ("(add-atom &self (= (m $n) (v 3)))",
         "(let ($v) (collapse (match &self (= (m $n) $body) $body)) $v)", 0),
    "two equations added, then a call with both answers":
        ("(let $_ (add-atom &self (= (m $n) (v 1))) (add-atom &self (= (m $n) (v 2))))",
         "(let ((v $a) (v $b)) (collapse (m $n)) (v (+ $a $b)))", 0),
    "an equation added, then a call that none fits":
        ("(add-atom &self (= (m $n) (v 1)))",
         # A defined PeTTa relation fails. HE returns the stuck call.
         {"petta": "(if (== (collapse (m (no $n))) ()) (v 3) (v 0))",
          "he": "(let ((m (no $key))) (collapse (m (no $n))) (if (== $key $n) (v 3) (v 0)))"}, 0),
    "an equation removed, then a call":
        ("(remove-atom &self (= (m $n) (v $n)))", "(m 400)", 2000),
}


def program(change, ask, equations, rounds, removes):
    # Equations are added for new keys and removed for old ones.
    lines = [f"(= (m {i if removes else f'k{i}'}) (v {i}))" for i in range(equations)]
    lines += ["(= (number (v $n)) $n)",
              f"(= (round $n $sum) (if (== $n 0) $sum (let $_ {change}"
              f" (let $r {ask} (round (- $n 1) (+ $sum (number $r)))))))",
              f"!(round {rounds} 0)", ""]
    return "\n".join(lines)


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []
    for language, answer in (("petta", "{}"), ("he", "[{}]")):
        for kind, (change, ask, growth) in KINDS.items():
            if isinstance(ask, dict):
                ask = ask[language]
            removes = "removed" in kind
            each = 400 if removes else 3
            costs = []
            for equations in (SMALL, LARGE):
                runs = [instructions(cetta, program(change, ask, equations, rounds, removes),
                                     [answer.format(each * rounds)], ("--lang", language))
                        for rounds in ROUNDS]
                costs.append((runs[1] - runs[0]) / (ROUNDS[1] - ROUNDS[0]))
            print(f"{language}, {kind}: {costs[0] / 1e3:.0f} K a round beside {SMALL} equations, "
                  f"{costs[1] / 1e3:.0f} K beside {LARGE}")
            if costs[1] > 1.5 * costs[0] + 50_000 + growth * (LARGE - SMALL):
                wrong.append(f"{language}, {kind}")
    if wrong:
        sys.exit("FAIL: a change costs time for each equation of the function: " + "; ".join(wrong))
    print("PASS: a function that changes is not prepared again for each change")


if __name__ == "__main__":
    main()
