#!/usr/bin/env python3
"""A call that waits for the result of another one keeps its variables. What
one more call costs must not depend on how many are waiting, with or without
an equation that is still to come at each of them."""
import os
from pathlib import Path
import sys

from instruction_count import instructions, startup

TESTS = Path(__file__).resolve().parents[1]
PROGRAMS = (("waiting_calls_list.metta", lambda n: n * (n + 1) // 2),
            ("waiting_calls_second_equation.metta", lambda n: n))
DIALECTS = {
    "tmetta": ("--lang", "tmetta", "--profile", "eager"),
    "relay": ("--lang", "relay"),
    "he": ("--lang", "he"),
    "petta": ("--lang", "petta"),
}
CALLS = 600 # as written in the programs


def main():
    cetta = os.path.abspath(sys.argv[1])
    wrong = []
    for name, options in DIALECTS.items():
        start = startup(cetta, options)
        for program, answer in PROGRAMS:
            text = (TESTS / program).read_text()
            assert text.count(str(CALLS)) == 1, program
            costs = []
            for n in (CALLS, 2 * CALLS):
                expected = [str(answer(n)) if name == "petta" else f"[{answer(n)}]"]
                costs.append(instructions(cetta, text.replace(str(CALLS), str(n)), expected, options) - start)
            factor = costs[1] / max(costs[0], 1)
            print(f"{name}: {program}: {costs[0] / 1e6:.1f} M at {CALLS} calls, {costs[1] / 1e6:.1f} M at {2 * CALLS}")
            if factor > 2.5:
                wrong.append(f"{name}: {program}: {factor:.1f} times the cost at twice the depth")
    if wrong:
        sys.exit("FAIL: " + "; ".join(wrong))
    print("PASS: a waiting call costs the same at every depth")


if __name__ == "__main__":
    main()
