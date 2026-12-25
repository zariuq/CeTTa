#!/usr/bin/env python3
"""Rules that work only because something else was built or read before them.

Usage: check_make_rules.py MAKE ARCHIVE...

A program linked with $(LDFLAGS) takes in the ARCHIVEs named there, so each of
them is a prerequisite of the program: without that the rule works only after
another target has built the archive.  A test that needs none of them links
with $(STANDALONE_LDFLAGS).

A list of prerequisites is expanded where it is read.  A variable that is
defined further down, or nowhere, leaves the list empty, and make is silent.
"""
import re
import subprocess
import sys

LINK = re.compile(r"\$[({]CC[)}].*\$[({]LDFLAGS[)}]", re.S)
SETTING = re.compile(r"\s*(?:(?:private|override|export)\s+)*[\w.-]+\s*(?:[:+?]|::)?=")
GOAL = "read-the-rules-only"


def read(make, *options):
    return subprocess.run([make, *options, "--no-print-directory", f"--eval={GOAL}: ;", GOAL],
                          capture_output=True, text=True, errors="replace")


def database(make):
    """The rules make has read: target -> (prerequisites, recipe as written)."""
    rules = {}
    for block in read(make, "-pnq").stdout.split("\n# Files\n", 1)[1].split("\n\n"):
        lines = [line for line in block.split("\n") if line and not line.startswith("#")]
        # A variable, of all targets or of one alone, is printed in a line of the same form.
        while lines and (SETTING.match(lines[0]) or SETTING.match(lines[0].partition(":")[2])):
            lines.pop(0)
        if not lines or lines[0].startswith("\t"):
            continue
        targets, colon, needed = lines[0].partition(":")
        if not colon:
            continue
        recipe = "\n".join(line for line in lines if line.startswith("\t"))
        for target in targets.split():
            rules[target] = (needed.lstrip(":").replace("|", " ").split(), recipe)
    return rules


def unnamed_archives(rules, archives):
    """The rules that link an archive no prerequisite leads to."""
    reached = {}

    def reach(target):
        if target not in reached:
            reached[target] = set()
            found = {target}
            for needed in rules.get(target, ((), ""))[0]:
                found |= reach(needed)
            reached[target] = found & (archives | {target})
        return reached[target]

    sys.setrecursionlimit(20000)
    for target, (_, recipe) in sorted(rules.items()):
        if LINK.search(recipe):
            missing = archives - reach(target)
            if missing:
                yield f"{target} links {' '.join(sorted(missing))} without needing it"


def empty_prerequisites(make):
    """The lists of prerequisites that name a variable without a value."""
    said = read(make, "-n", "--warn-undefined-variables").stderr
    texts = {}
    for name, number, variable in sorted(set(re.findall(
            r"^(\S+?):(\d+): warning: undefined variable '([^']+)'$", said, re.M))):
        lines = texts.setdefault(name, open(name, errors="replace").read().split("\n"))
        end = int(number) - 1
        while end + 1 < len(lines) and lines[end].endswith("\\"):
            end += 1
        first = int(number) - 1
        while first and lines[first - 1].endswith("\\"):
            first -= 1
        rule = " ".join(lines[first:end + 1]).split(";")[0]
        if re.match(r"[^\s#][^=]*?:(?![:=])", rule) and re.search(
                r"\$[({]" + re.escape(variable) + r"\b", rule.partition(":")[2]):
            yield f"{name}:{number}: the prerequisite $({variable}) has no value here"


def main():
    if len(sys.argv) < 2:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 2
    make, archives = sys.argv[1], set(sys.argv[2:])
    rules = database(make)
    linked = sum(1 for _, recipe in rules.values() if LINK.search(recipe))
    faults = list(unnamed_archives(rules, archives)) + list(empty_prerequisites(make))
    for fault in faults:
        print("FAIL:", fault)
    if faults:
        return 1
    if not linked:
        print("FAIL: no rule that links was read")
        return 1
    print(f"PASS: {linked} rules that link name what they link, and every prerequisite has a value")
    return 0


if __name__ == "__main__":
    sys.exit(main())
