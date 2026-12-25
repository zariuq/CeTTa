#!/usr/bin/env python3
"""The programs of these tests with a few places changed: what the search leaves out must not change what it says.

    check_changed_pages.py CETTA [FIRST COUNT] [--show SEED] [--pages FILE ...]

A seed picks a program and changes one to three places of its judgments and inferences: an operation, an unknown, a sort
or a number becomes another one of the same program, a name loses its sort, or a premise is left out. Most of these
programs are wrong somewhere, and there a check that is left out shows. All questions are asked twice, since the search
remembers more the second time. The program runs with CETTA_CHECK=tcalc.shortcuts=fast and =checked. Both have to give the
same answers and verdicts, but for questions that the budget has ended in one of the two."""

import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|;[^\n]*|[()]|[^\s();"]+|\s+')
CHANGED = {"infer": 12, "mode": 2, "telescope": 1, "result-sort": 1, "family": 1}  # how often a form of this kind is changed
QUESTIONS = ("query", "derive", "prove")
VERDICT = re.compile(r"(?m)^(\((?:queried|derived|proof|judgment-proof)\b.*\)\n)")  # the last line about a question
BUDGET = 60000


def forms(text):
    """The forms of a program, each as a list of its tokens. None if it has another notation."""
    found, depth = [], 0
    for token in TOKEN.findall(text):
        if token[0] in ";" or (not depth and token.isspace()):
            continue
        if not depth:
            if token != "(":
                return None
            found.append([])
        found[-1].append(token)
        depth += (token == "(") - (token == ")")
    return found if not depth else None


def groups(form, depth):
    """Where the lists begin and end that stand this deep in a form."""
    now, start, found = 0, 0, []
    for i, token in enumerate(form):
        if token == "(":
            now += 1
            if now == depth + 1:
                start = i
        elif token == ")":
            if now == depth + 1:
                found.append((start, i + 1))
            now -= 1
    return found


def change(pick, form, words):
    """Another form with one place changed, or the same one if nothing fits."""
    kind = pick.random()
    if form[1] == "infer" and kind < 0.12:
        premises = groups(form, 1)[:-1]
        if premises:
            start, end = pick.choice(premises)
            return form[:start] + form[end:]
    if kind < 0.25:  # ($x SORT) without the sort
        sorted_names = [(start, end) for depth in (2, 3) for start, end in groups(form, depth)
                        if form[start + 1][0] == "$" and len([t for t in form[start:end] if not t.isspace()]) > 3]
        if sorted_names:
            start, end = pick.choice(sorted_names)
            return form[:start] + [form[start + 1]] + form[end:]
    places = [i for i, token in enumerate(form) if i > 1 and (token[0] in '"$' or token.isdigit())]
    if not places:
        return form
    at = pick.choice(places)
    own = [t for t in form if t[0] == "$"] if form[at][0] == "$" else words[form[at][0] == '"']
    return form[:at] + [pick.choice(own)] + form[at + 1:]


def changed_page(seed, pages):
    pick = random.Random(seed)
    program = [list(form) for form in pages[pick.randrange(len(pages))][1]]
    words = {quoted: [t for form in program for t in form if (t[0] == '"' if quoted else t.isdigit())] or ["0"] for quoted in (True, False)}
    places = [i for i, form in enumerate(program) if form[1] in CHANGED]
    for _ in range(pick.choice((1, 1, 2, 3))):
        i = pick.choices(places, [CHANGED[program[i][1]] for i in places])[0]
        program[i] = change(pick, program[i], words)
    questions = [form for form in program if form[1] in QUESTIONS]
    lines = [f"(budget {BUDGET})", *("".join(form) for form in program if form[1] != "budget"), *("".join(form) for form in questions)]
    return "\n".join(lines) + "\n"


def without_proofs(text):
    """The answers in this text and all else that it says, without the proofs: which one of two is found first, and which
    answer, depends on the way."""
    lines = [re.sub(r"\(evidence \d+\)", "(evidence)", line) for line in text.splitlines()
             if not line.startswith(("(evidence ", "(derivation "))]
    return sorted(line for line in lines if line.startswith("(answer ")), [line for line in lines if not line.startswith("(answer ")]


def same(fast, checked):
    """Whether these texts give the same answers, but for questions that the budget has ended in one of them."""
    parts = [VERDICT.split(text) for text in (fast, checked)]
    return len(parts[0]) == len(parts[1]) and all(
        list(map(without_proofs, parts[0][i:i + 2])) == list(map(without_proofs, parts[1][i:i + 2])) or
        "incomplete" in "".join(parts[0][i:i + 2] + parts[1][i:i + 2])
        for i in range(0, len(parts[0]), 2))


def run(binary, path, way):
    try:
        done = subprocess.run([binary, "--lang", "tcalc", str(path)], capture_output=True, text=True, timeout=60,
                              env={**os.environ, "CETTA_CHECK": f"tcalc.shortcuts={way}"})
    except subprocess.TimeoutExpired:
        return None, 0
    return done.stdout + done.stderr, done.returncode


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("cetta")
    options.add_argument("first", nargs="?", type=int, default=1)
    options.add_argument("count", nargs="?", type=int, default=600)
    options.add_argument("--show", type=int)
    options.add_argument("--pages", nargs="+", type=Path)
    options = options.parse_args()
    pages = []
    for path in options.pages or sorted([*HERE.glob("*.tcalc"), *HERE.glob("higher_order/*.tcalc")]):
        text = path.read_text()
        found = forms(text) if len(text) < 100000 or options.pages else None
        if found and any(form[1] == "infer" for form in found) and any(form[1] in QUESTIONS for form in found):
            pages.append((path.name, found))
    if options.show is not None:
        print(changed_page(options.show, pages), end="")
        return 0
    binary, count = os.path.abspath(options.cetta), Counter()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "page.tcalc"
        for seed in range(options.first, options.first + options.count):
            path.write_text(changed_page(seed, pages))
            (fast, status), (checked, other) = (run(binary, path, way) for way in ("fast", "checked"))
            if fast is None or checked is None:
                count["too long"] += 1
            elif status < 0 or other < 0:
                print(f"FAIL: program {seed} ends with {status} and {other}")
                return 1
            elif status == 2 and other == 2 and "error" in fast and "queried" not in fast:
                count["not read"] += 1
            elif not same(fast, checked) or (status != other and "incomplete" not in fast + checked):
                print(f"FAIL: program {seed} says something else when every step is checked")
                return 1
            else:
                count["answered" if " answered)" in fast else "refused"] += 1
    if count["answered"] < options.count / 5 or count["refused"] < options.count / 50:
        print(f"FAIL: too few programs answer something: {dict(count)}")
        return 1
    print(f"PASS: {len(pages)} programs with places changed: " + ", ".join(f"{n} {what}" for what, n in sorted(count.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
