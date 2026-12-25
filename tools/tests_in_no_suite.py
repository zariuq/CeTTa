#!/usr/bin/env python3
"""The test targets that no suite runs.

Usage: make -pq | python3 tools/tests_in_no_suite.py

A suite is a list SUITE_..._GATES.  It runs a target that is one of its gates,
a prerequisite of a target it runs, or named in the recipe of such a target.
The targets printed are those that no other test names either.
"""
import collections
import re
import sys

NAMED = re.compile(r"(?<![\w./-])(?:test|check)-[\w$@-]+|\$@-[\w-]+")


def read(database):
    needed, recipe, gates = collections.defaultdict(list), collections.defaultdict(str), []
    target = None
    for line in database.rsplit("\n# Make data base, printed on ", 1)[-1].split("\n"):
        if line.startswith("\t"):
            if target:
                recipe[target] += line + "\n"
        elif suite := re.match(r"SUITE_[A-Z]+_GATES :?= ?(.*)$", line):
            gates += suite[1].split()
        elif not line.strip():
            target = None
        elif not line.startswith("#"):
            rule = re.match(r"([^\s:#=]+):(?![:=])\s*(.*)$", line)
            if rule and not re.match(r"\S+\s*[:+?]?=", rule[2]):
                target = rule[1]
                needed[target] += rule[2].replace("|", " ").split()
    return needed, recipe, gates


def main():
    needed, recipe, gates = read(sys.stdin.read())
    if not gates:
        print("FAIL: no suite was read; the input is what `make -pq` prints", file=sys.stderr)
        return 2

    def names(target):
        return needed.get(target, []) + [
            word.replace("$@", target) for word in NAMED.findall(recipe.get(target, ""))]

    run, waiting = set(), list(gates)
    while waiting:
        target = waiting.pop().removeprefix("prime-build/")
        if target not in run:
            run.add(target)
            waiting += names(target)
    tests = {target for target in set(needed) | set(recipe)
             if re.match(r"(?:test|check)-", target) and "%" not in target}
    left = tests - run
    named = {word for target in left for word in names(target) if word != target}
    alone = sorted(left - named)
    print("\n".join(alone))
    print(f"{len(tests)} test targets, {len(left)} that no suite runs, "
          f"{len(alone)} of them named by no other test", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
