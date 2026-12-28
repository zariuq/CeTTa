"""Transforms with an unknown that stands alone in one pattern and applied to bound names in another one. The first
pattern says which function it is, the second can leave that open. Whatever the order of the patterns and of the
atoms, a run that says it is finished has exactly the outcomes that follow. One that is not finished has none beside
them, and the order that the manual recommends, the unknown alone first, always finishes.

usage: check_pattern_order.py CETTA WORK
"""
import itertools
from pathlib import Path
import re
import subprocess
import sys

cetta, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
work.mkdir(parents=True, exist_ok=True)

LONG = "(x. (@apply c x))"  # another term than c, which agrees with it wherever it is applied
PAIR = "(x. (y. (g x y)))"
# the patterns, with the unknown alone in the first one; the atoms; the outcomes
CASES = {
    "the shorter form": (["(Name $f)", "(Uses (x. (@apply $f x)))"], [f"(Uses {LONG})", "(Name c)"], ["(Got c)"]),
    "the longer form": (["(Name $f)", "(Uses (x. (@apply $f x)))"], [f"(Uses {LONG})", f"(Name {LONG})"], [f"(Got {LONG})"]),
    "each of the two": (["(Name $f)", "(Uses (x. (@apply $f x)))"], [f"(Uses {LONG})", "(Name c)", f"(Name {LONG})"],
                        [f"(Got c) (Name {LONG})", f"(Got {LONG}) (Name c)"]),
    "neither": (["(Name $f)", "(Uses (x. (@apply $f x)))"], [f"(Uses {LONG})", "(Name d)"], [f"(Name d) (Uses {LONG})"]),
    "beside a constant": (["(Name $f)", "(Uses k (x. (@apply $f x)))"], [f"(Uses k {LONG})", "(Name c)"], ["(Got c)"]),
    "one name twice": (["(Name $f)", "(Uses (x. (@apply $f x x)))"], ["(Uses (x. (g x x)))", f"(Name {PAIR})"], [f"(Got {PAIR})"]),
    "applied to a value": (["(Name $f)", "(Uses (@apply $f a))"], ["(Uses (g a))", "(Name (x. (g x)))"], ["(Got (x. (g x)))"]),
    "beta-eta redex": (["(Name $f)", "(Uses (x. (@apply $f x)))"], ["(Uses (x. (@apply (y. (@apply c x)) a)))", "(Name c)"], ["(Got c)"]),
}


def atoms(text):
    """The expressions of a line, each bound name as its distance to the binder."""
    done, scope = [([], False)], []
    for word in re.findall(r"\(|\)|[^\s()]+", text):
        if word == "(":
            done.append(([], False))
        elif word == ")":
            items, binds = done.pop()
            if binds:
                scope.pop()
            done[-1][0].append(f"({' '.join(items)})")
        elif word.endswith(".") and len(word) > 1 and not done[-1][0]:
            done[-1] = (["binder"], True)
            scope.append(word[:-1])
        else:
            done[-1][0].append(f"^{scope[::-1].index(word)}" if word in scope else word)
    return sorted(done[0][0])


def outcomes(name, patterns, facts):
    source = work / f"{re.sub(' ', '-', name)}.tcalc"
    source.write_text(f"(step one) (space multiset) (observe outcomes) (budget 100000)\n(transform use (take {' '.join(patterns)}) "
                      f"(make (Got $f)))\n{chr(10).join(facts)}\n")
    run = subprocess.run([cetta, "--lang", "tcalc", source], capture_output=True, text=True, timeout=600)
    assert run.returncode == 0 and "(finished " in run.stdout, (name, run.returncode, run.stdout[-300:], run.stderr[-300:])
    found = [atoms(line[len("(outcome"):-1]) for line in run.stdout.splitlines() if line.startswith("(outcome")]
    return "(finished true)" in run.stdout, sorted(found)


def tell_outcomes(name, rule_body, facts):
    source = work / f"{re.sub(' ', '-', name)}.tcalc"
    source.write_text(f"(step one) (space multiset) (observe outcomes) (budget 100000)\n(transform use {rule_body})\n"
                      f"{chr(10).join(facts)}\n")
    run = subprocess.run([cetta, "--lang", "tcalc", source], capture_output=True, text=True, timeout=600)
    assert run.returncode == 0 and "(finished " in run.stdout, (name, run.returncode, run.stdout[-300:], run.stderr[-300:])
    found = [atoms(line[len("(outcome"):-1]) for line in run.stdout.splitlines() if line.startswith("(outcome")]
    return "(finished true)" in run.stdout, sorted(found)


def main():
    runs = 0
    for name, (patterns, facts, expected) in CASES.items():
        expected = sorted(atoms(text) for text in expected)
        for order in itertools.permutations(patterns):
            for given in itertools.permutations(facts):
                finished, found = outcomes(name, order, given)
                where = (name, order, given, finished, found)
                assert found == expected if finished else all(outcome in expected for outcome in found), ("a wrong outcome", *where)
                assert finished or list(order) != patterns, ("not finished", *where)
                runs += 1
    tell_expected = sorted([atoms("(Got c)")])
    finished, found = tell_outcomes(
        "beta-eta tell",
        "(take (Uses (x. (@apply $f x)))) (tell (= $f c)) (make (Got $f))",
        ["(Uses (x. (@apply (y. (@apply c x)) a)))"],
    )
    assert found == tell_expected if finished else all(outcome in tell_expected for outcome in found), (
        "beta-eta tell wrong outcome", finished, found, tell_expected
    )
    runs += 1
    print(f"Whatever the order of patterns and atoms, no outcome is wrong: {runs} runs.")


if __name__ == "__main__":
    main()
