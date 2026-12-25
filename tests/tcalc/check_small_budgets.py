#!/usr/bin/env python3
"""A definite verdict does not depend on the budget.

Each fixture is asked with the budgets 1, 2, 3 and so on until it has been
answered several times as with the budget that it has itself, and otherwise
with some larger ones as well. Too little work can leave a question open. It
never gives another definite verdict, and no answer, successor or outcome that
is not there with more work. A proof that some budget finds is found by every
larger one, and so are the steps of a term. A question about a judgment is
searched in two ways that share the budget, so one that is just enough can
leave open what a smaller one answers.

A command that did not come to its end leaves another store, and after a lemma
or a parameter that is left open nothing is asked, so nothing is compared
behind them.

usage: check_small_budgets.py CETTA WORK [FILE ...]"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SMALL, FURTHER, SETTLED = 60, 12, 5
USUAL = 100000  # the budget of a program that says none
OPEN = {"incomplete", "undecided", "unfinished", "pending"}
# Each question, command and declaration ends with one of these lines, and before it says what it has found.
VERDICT = re.compile(r"\((fired|queried|proof|conditional-proof|successors|judgment-proof|formed-term|formed-judgment"
                     r"|lemma|parameter|explored) ")
FOUND = re.compile(r"\((answer|successor|outcome) |\(proofs \S+ complete ")


def settings(path):
    """The profile of a fixture without its budget, and that."""
    text = path.read_text(errors="replace")
    first = text.split("\n", 1)[0]
    parts = first.removeprefix("; profile: ").strip().split(";") if first.startswith("; profile: ") else []
    said = re.search(r"budget=(\d+)", first if parts else "") or re.search(r"^\(budget (\d+)", text, re.M)
    return [part for part in parts if not part.startswith("budget=")], int(said[1]) if said else USUAL


def ask(binary, path, profile, budget):
    """The exit status, and each verdict with what was found before it."""
    done = subprocess.run([binary, "--lang", "tcalc", "--profile", ";".join([*profile, f"budget={budget}"]), path],
                          capture_output=True, text=True, errors="replace", timeout=600)
    verdicts, found = [], set()
    for line in re.sub(r" ?\((work|states) \d+\)", "", done.stdout).split("\n"):
        if FOUND.match(line):
            found.add(re.sub(r" \(evidence \d+\)", "", line))
        elif VERDICT.match(line):
            verdicts.append((line, found))
            found = set()
    return done.returncode, verdicts


def is_open(verdict):
    if verdict.startswith("(explored "):
        return "(finished false)" in verdict
    return not OPEN.isdisjoint(re.findall(r"[\w-]+", verdict))


def disagreement(few, many):
    """What is said with little work and not with more, or None."""
    for (verdict, found), (right, all_) in zip(few, many):
        if not is_open(verdict) and verdict != right:
            return verdict, right
        if verdict != right and verdict.startswith(("(fired ", "(lemma ", "(parameter ")):
            return None
        if not is_open(right) and found - all_:
            return sorted(found - all_)[0], right
    return None if len(few) == len(many) else (f"{len(few)} verdicts", f"{len(many)} verdicts")


def check(binary, path):
    profile, own = settings(path)
    status, many = ask(binary, path, profile, own)
    if not many:
        return 0, None
    asked = same = 0
    decided = set()
    larger = random.Random(path.name)
    budgets = [*range(1, SMALL + 1), *sorted(larger.randrange(SMALL + 1, 40 * SMALL) for _ in range(FURTHER))]
    for budget in budgets:
        if same == SETTLED or budget >= own:
            break
        ended, few = ask(binary, path, profile, budget)
        asked += 1
        if ended not in (0, 1, status):
            return asked, (path.name, budget, f"exit status {ended}")
        if wrong := disagreement(few, many):
            return asked, (path.name, budget, *wrong)
        searched = {i for i, (line, _) in enumerate(few) if line.startswith(("(proof ", "(conditional-proof ", "(successors "))}
        still = {i for i in searched if not is_open(few[i][0])}
        if lost := (decided & searched) - still:
            return asked, (path.name, budget, few[min(lost)][0], "decided with less work")
        decided |= still
        same = same + 1 if few == many else 0
    return asked, None


def main():
    binary, files = sys.argv[1], [Path(name) for name in sys.argv[3:]]
    files = files or [*sorted(HERE.glob("*.tcalc")), *sorted((HERE / "higher_order").glob("*.tcalc"))]
    with ThreadPoolExecutor(4) as workers:
        results = list(workers.map(lambda path: check(binary, path), files))
    wrong = [result for _, result in results if result]
    for result in wrong:
        print("WRONG", *result, sep="\n  ")
    assert not wrong, f"{len(wrong)} fixtures have a verdict that depends on the budget"
    print(f"{sum(asked > 0 for asked, _ in results)} fixtures keep their verdicts with "
          f"{sum(asked for asked, _ in results)} small budgets.")


if __name__ == "__main__":
    main()
