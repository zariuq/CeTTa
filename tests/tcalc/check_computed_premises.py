#!/usr/bin/env python3
"""Compute the premises of a page through a second page and ask for types.

Typing says which types a term has, up to an equation. Checking computes
types. The compiler reads the inferences of Typing so that their premises
ask for these computations. A reader written here from the inferences of
Typing says which types a program has. The compiled page has to find them
all, and to refuse a program without a type. A search that takes the first
answer finds fewer, and a search that ends early says so. Both dialects
have to write the same program."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re

from check_contextual_gslt import run
from guest_derivations import display, forms

HERE = Path(__file__).resolve().parent

# Theory, strategy, and what the compiler leaves out or why it refuses.
UNTOLD = {"Untyped": "no judgment stands for a hypothesis", "Witness": "nothing computes a premise"}
NOT_ASSUMED = {**UNTOLD, "Definition": "no judgment stands for a hypothesis", "Naming": "no judgment stands for a hypothesis"}
COMPILED = [
    ("Kernel", "Answers", UNTOLD),
    ("Kernel", "Hasty", UNTOLD),
    ("Unassumed", "Answers", NOT_ASSUMED),
    ("Backwards", "Answers", NOT_ASSUMED),
    ("Applied", "Answers", {"Twice": "nothing computes a premise", "Crossed": "no judgment stands for a hypothesis"}),
    ("Kernel", "Undeclared", "the strategy speaks of an undeclared judgment"),
    ("Kernel", "Short", "the strategy gives a judgment another number of arguments"),
    ("Kernel", "Vague", "a question wants all answers of a judgment or the first"),
    ("Kernel", "Missing", "no such strategy for questions"),
    ("Patience", "Patient", {"Witness": "nothing computes a premise"}),
    ("Patience", "Stubborn", {"Witness": "nothing computes a premise"}),
    ("Patience", "Twice", "an inference has one allowance"),
    ("Patience", "Again", "an inference has one allowance"),
    ("Patience", "Never", "an allowance is a positive number of units"),
    ("Patience", "Leaving", "an allowance is for an inference of the program"),
    ("Patience", "Every", "an allowance is for a judgment whose first answer is wanted"),
    ("Typing", "Answers", "no such strategy for questions"),
    ("Typing", "Bare", "the program has no inferences"),
]


def compile_page(binary, work, dialect, jobs, module="computed_premises.module"):
    """Write the program of each strategy. Return what was left out, or the refusal."""
    driver = work / f"compile-{dialect}.metta"
    lines = [f"!(import! &self {json.dumps(str(HERE.parents[1] / 'lib/tcalc_gslt_computed.metta'))})"]
    for theory, strategy, _ in jobs:
        target = work / f"{theory}-{strategy}-{dialect}.tcalc"
        target.unlink(missing_ok=True)
        call = f"(gslt:compile-computing {json.dumps(str(HERE / module))} {json.dumps(theory)} LNil {json.dumps(strategy)})"
        lines.append(f"""!(case {call}
          (((Compiled $rules $frames $text $left)
            (let $written (fs:write {json.dumps(str(target))} $text) (compiled "{theory}" "{strategy}" $left)))
           ($refused (refused "{theory}" "{strategy}" $refused))))""")
    driver.write_text("\n".join(lines) + "\n")
    answers = {}
    for line in run(binary, "--lang", dialect, driver).splitlines():
        found = re.search(r'\((compiled|refused) "(\w+)" "(\w+)" ', line)
        if found:
            reasons = r'\("(\w+)" \(gslt:bad "([^"]*)"' if found[1] == "compiled" else r'\(gslt:refused "([^"]*)"'
            given = re.findall(reasons, line)
            answers[found[2], found[3]] = dict(given) if found[1] == "compiled" else given[0]
    return answers


# ---- the inferences of Typing read by hand ----

BASE, ONE = ("Base",), ("One",)


def unfolded(kind):
    """The types that the equation makes equal have one unfolded type."""
    head, *parts = kind
    parts = [unfolded(part) for part in parts]
    return ("Arrow", *parts, *parts) if head == "Endo" else (head, *parts)


def types(term, known):
    """The types of a term. KNOWN gives the types of each variable."""
    if isinstance(term, str):
        return known[term]
    head, *parts = term
    if head == "One":
        return {BASE, ("Arrow", BASE, BASE)}
    if head == "Fun":
        domain, (variable, body) = unfolded(parts[0]), parts[1]
        return {("Arrow", domain, result) for result in types(body, {**known, variable: {domain}})}
    functions, arguments = (types(part, known) for part in parts)
    return {kind[2] for kind in functions if kind[0] == "Arrow" and kind[1] in arguments}


def program_types(program):
    head, first, second = program
    if head == "The":
        return {unfolded(second)} & types(first, {})
    kinds = types(first, {})
    if head == "Both":
        named, (typed, body) = second
        return {result for kind in kinds for result in types(body, {named: kinds, typed: {kind}})}
    variable, body = second
    return {result for kind in kinds for result in types(body, {variable: {kind}})}


# ---- programs ----

def some_type(rng, depth=2):
    head = rng.choice(["Base", "Endo", "Arrow"]) if depth else "Base"
    return (head, *(some_type(rng, depth - 1) for _ in range({"Base": 0, "Endo": 1, "Arrow": 2}[head])))


def some_term(rng, known, depth):
    """Any term. An argument often fits its function."""
    choice = rng.random()
    if not depth or choice < .2:
        return rng.choice([ONE, *known])
    if choice < .5:
        variable, domain = f"x{len(known)}", some_type(rng)
        return "Fun", domain, (variable, some_term(rng, {**known, variable: {unfolded(domain)}}, depth - 1))
    function = some_term(rng, known, depth - 1)
    domains = {kind[1] for kind in types(function, known) if kind[0] == "Arrow"}
    arguments = [some_term(rng, known, depth - 1) for _ in range(6)]
    fitting = [argument for argument in arguments if types(argument, known) & domains]
    return "App", function, rng.choice(fitting if fitting and rng.random() < .8 else arguments)


def some_program(rng):
    term = some_term(rng, {}, 3)
    form, kinds = rng.choice(["The", "Let", "Both"]), sorted(types(term, {}))
    if form == "The":
        return form, term, rng.choice(kinds) if kinds and rng.random() < .6 else some_type(rng)
    kind = rng.choice(kinds or [BASE])
    if form == "Let":
        return form, term, ("y", some_term(rng, {"y": {kind}}, 2))
    return form, term, ("x", ("y", some_term(rng, {"x": {kind, *kinds}, "y": {kind}}, 2)))


def written(value):
    if isinstance(value, str):
        return value
    if len(value) == 2 and re.fullmatch(r"[xy]\d*", str(value[0])):
        return value[0] + ".", written(value[1])
    return json.dumps(value[0]), *map(written, value[1:])


def ask(binary, work, name, programs, budget=None):
    """The unfolded types and the verdict for each program."""
    path = work / f"{name}-questions.tcalc"
    path.write_text((f"(budget {budget})\n" if budget else "") + (work / f"Kernel-{name}-petta.tcalc").read_text() + "\n"
                    + "\n".join(f"(query runs {display(written(program))})" for program in programs) + "\n")
    found, answers = [], []
    for line in run(binary, "--lang", "tcalc", path).splitlines():
        if line.startswith("(answer "):
            [answer] = forms(line)
            answers.append(unfolded(read(answer[2][1])))
        elif line.startswith("(queried "):
            found.append((answers, line.rstrip(")").split()[-1]))
            answers = []
    assert len(found) == len(programs), (name, len(found), len(programs))
    return found


def read(kind):
    return (json.loads(kind[0]), *map(read, kind[1:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--programs", type=int, default=400)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def compiled(dialect):
        jobs = [job for job in COMPILED if dialect == "petta" or job[1] in ("Answers", "Short", "Patient")]
        answers = compile_page(binary, work, dialect, jobs)
        assert answers == {job[:2]: job[2] for job in jobs}, (dialect, answers)

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(compiled, ("petta", "he")))
    for name in ("Kernel-Answers", "Unassumed-Answers", "Backwards-Answers", "Applied-Answers", "Patience-Patient"):
        texts = [(work / f"{name}-{dialect}.tcalc").read_bytes() for dialect in ("petta", "he")]
        assert texts[0] == texts[1], name

    rng = random.Random(20261224)
    identity = "Fun", ("Endo", BASE), ("x", "x")
    second = "Let", identity, ("y", ("App", "y", ONE))
    programs = [
        second, ("Let", ONE, ("y", "y")), ("Let", ONE, ("y", ("App", "y", "y"))),
        ("The", identity, ("Endo", ("Endo", BASE))), ("The", identity, ("Arrow", ("Arrow", BASE, BASE), ("Endo", BASE))),
        ("The", identity, ("Endo", BASE)), ("Let", identity, ("y", ("App", "y", "y"))),
        ("Both", ONE, ("x", ("y", ("App", "x", "x")))), ("Both", ONE, ("x", ("y", ("App", "y", "y")))),
    ]
    programs += [some_program(rng) for _ in range(options.programs)]
    expected = [program_types(program) for program in programs]
    # The reader agrees with what the first programs are written to show.
    assert [len(kinds) for kinds in expected[:9]] == [1, 2, 0, 1, 1, 0, 0, 1, 0], expected[:9]
    for program, kinds, (answers, verdict) in zip(programs, expected, ask(binary, work, "Answers", programs)):
        assert set(answers) == kinds, (display(written(program)), answers, kinds)
        assert verdict == ("answered" if kinds else "refused"), (display(written(program)), verdict)

    # The first type of a constant need not fit. What is then not found is not refused.
    hasty = ask(binary, work, "Hasty", programs)
    for program, kinds, (answers, verdict) in zip(programs, expected, hasty):
        assert set(answers) <= kinds and len(answers) <= 1, (display(written(program)), answers, kinds)
        assert (verdict == "answered") == bool(answers) and not (kinds and verdict == "refused"), (display(written(program)), verdict)
    assert hasty[0] == ([], "undecided")

    # An inference that does not end hides the one behind it, unless it has an allowance. Nothing else is found.
    alike = [(BASE, BASE), (("Endo", BASE), ("Arrow", BASE, BASE)), (BASE, ("Endo", BASE))]
    for name, found in (("Patient", ["answered", "answered", "incomplete"]), ("Stubborn", ["incomplete"] * 3)):
        path = work / f"{name}-alike.tcalc"
        path.write_text("(budget 100000)\n" + (work / f"Patience-{name}-petta.tcalc").read_text() + "\n" + "\n".join(
            f"(query alike {display(written(first))} {display(written(second))})" for first, second in alike) + "\n")
        verdicts = [line.rstrip(")").split()[-1] for line in run(binary, "--lang", "tcalc", path).splitlines() if line.startswith("(queried ")]
        assert verdicts == found, (name, verdicts)

    # With little work a question stays open. More work never changes what was decided.
    chosen, last = programs[:9], [None] * 9
    for budget in (1, *(16 << i for i in range(12))):
        verdicts = [verdict for _, verdict in ask(binary, work, "Answers", chosen, budget)]
        assert all(new == old if old not in (None, "incomplete") else new == "incomplete" or new == ("answered" if kinds else "refused")
                   for new, old, kinds in zip(verdicts, last, expected)), (budget, verdicts, last)
        assert budget > 1 or set(verdicts) == {"incomplete"}, verdicts
        last = verdicts
    assert "incomplete" not in last, last
    print(f"{len(programs)} programs, {sum(map(bool, expected))} of them with a type and {sum(len(kinds) > 1 for kinds in expected)} with two; "
          f"{sum(bool(kinds) and not answers for kinds, (answers, _) in zip(expected, hasty))} need more than a first answer")


if __name__ == "__main__":
    main()
