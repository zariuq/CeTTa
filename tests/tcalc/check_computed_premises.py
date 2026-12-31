#!/usr/bin/env python3
"""Compute the premises of a page through a second page and ask for types.

Typing says which types a term has, up to an equation. Checking computes
types. The compiler reads the inferences of Typing so that their premises
ask for these computations. A reader written here from the inferences of
Typing says which types a program has. The compiled page has to find them
all, and give no type for an ill-typed program. A first-answer search
can find fewer. Budget exhaustion must remain observable. A one-way
computation alone cannot certify that list complete or refute a
declarative judgment, so its inferences leave each question undecided.
Both dialects write the same programs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re

from check_contextual_gslt import run
from check_transform_allowances import run as observe
from fixture_jobs import fixture_jobs
from guest_derivations import display, forms

HERE = Path(__file__).resolve().parent

# Inspect the exact unresolved premises without running a partial plan.
NOT_ASSUMED = {name: "no judgment stands for a hypothesis" for name in ("Definition", "Naming", "Untyped")}
COMPILED = [
    ("Kernel", "Answers", {}),
    ("Kernel", "Hasty", {}),
    ("Unassumed", "Answers", NOT_ASSUMED),
    ("Backwards", "Answers", NOT_ASSUMED),
    ("Applied", "Answers", {"Twice": "nothing computes a premise", "Crossed": "no judgment stands for a hypothesis"}),
    ("Kernel", "Undeclared", "the strategy speaks of an undeclared judgment"),
    ("Kernel", "Short", "the strategy gives a judgment another number of arguments"),
    ("Kernel", "Vague", "a question wants all answers of a judgment or the first"),
    ("Kernel", "Missing", "no such strategy for questions"),
    ("Patience", "Patient", {}),
    ("Patience", "Stubborn", {}),
    ("Patience", "Twice", "an inference has one allowance"),
    ("Patience", "Again", "an inference has one allowance"),
    ("Patience", "Never", "an allowance is a positive number of units"),
    ("Patience", "Leaving", {}),
    ("Patience", "Every", "an allowance is for a judgment whose first answer is wanted"),
    ("Typing", "Answers", "no such strategy for questions"),
    ("Typing", "Bare", "the program has no inferences"),
]


def compile_page(binary, work, dialect, jobs, module="computed_premises.module"):
    """Write both forms of each plan and return the exact missing premises for each."""
    groups = {}
    for theory, strategy, _ in jobs:
        groups.setdefault(theory, []).append(strategy)
        for form in ("tcalc", "inferences"):
            (work / f"{theory}-{strategy}-{dialect}.{form}").unlink(missing_ok=True)
    entries = [",".join([theory, *names]) for theory, names in groups.items()]
    driver = HERE / "compute_entries.metta"
    answers = {}
    for line in run(binary, "--no-results", "--lang", dialect, driver, HERE / module, work, dialect, *entries).splitlines():
        found = re.search(r'\((plan|invalid) "(\w+)" "(\w+)" ', line)
        if found:
            reasons = r'\("(\w+)" \(gslt:bad "([^"]*)"' if found[1] == "plan" else r'\(gslt:invalid "([^"]*)"'
            given = re.findall(reasons, line)
            assert found[1] == "plan" or given, line[:300]
            answers[found[2], found[3]] = dict(given) if found[1] == "plan" else given[0]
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


def answers(command, image, question, budget):
    rows, complete, _ = observe(command, image, question, budget)
    return [term[1] for branch in rows for term in branch if term[0] == "answer"], complete


def ask(command, work, name, programs, budget=800000):
    """Observe the unfolded result types and whether exploration finished."""
    image = (work / f"Kernel-{name}-petta.tcalc").read_text()
    for program in programs:
        question = f"(goal (runs {display(written(program))} $ty) (@ (answer $ty)))"
        found, complete = answers(command, image, question, budget)
        yield [unfolded(read(kind)) for kind in found], complete


def queried(binary, path, text, questions):
    """The answers and the verdict for each question to the inferences TEXT."""
    path.write_text(text + "\n" + "\n".join(f"(query {question})" for question in questions) + "\n")
    found, answers = [], []
    for line in run(binary, "--lang", "tcalc", path).splitlines():
        if line.startswith("(answer "):
            [answer] = forms(line)
            answers.append(answer[2][1:])
        elif line.startswith("(queried "):
            found.append((answers, line.rstrip(")").split()[-1]))
            answers = []
    assert len(found) == len(questions), (path.name, len(found), len(questions))
    return found


def query(binary, work, name, programs, budget=None):
    """The unfolded types and the verdict that the inferences of a plan give for each program."""
    text = (f"(budget {budget})\n" if budget else "") + (work / f"Kernel-{name}-petta.inferences").read_text()
    questions = [f"runs {display(written(program))}" for program in programs]
    return [([unfolded(read(kind)) for [kind] in answers], verdict)
            for answers, verdict in queried(binary, work / f"{name}-questions.tcalc", text, questions)]


def read(kind):
    return (json.loads(kind[0]), *map(read, kind[1:]))


def absence(binary, command, work):
    # The positive constrained premise can use type(t, Num). No
    # inference through a missing negative proof can be exported.
    source = HERE / "absent_judgments.module"
    reason = "a computation can miss an answer"
    pending = {"Strange": reason, "Untyped": reason}
    jobs = [("Kernel", "Answers", pending)]
    plain = work / "ordinary-absence.tcalc"
    for dialect in ("petta", "he"):
        directory = work / "absence"
        directory.mkdir(exist_ok=True)
        assert compile_page(binary, directory, dialect, jobs, source) == {("Kernel", "Answers"): pending}
        held = f'(gslt:compile-computing {json.dumps(str(source))} "Kernel" LNil "Answers")'
        plain.unlink(missing_ok=True)
        code = f'''!(import! &self "lib/tcalc_gslt_computed.metta")
!{held}
!(case (gslt:compile-transform-observing {json.dumps(str(source))} "Programs" LNil (("runs" (0))))
  (((Compiled $rules $n $text) (fs:write {json.dumps(str(plain))} $text)) ($other $other)))'''
        text = run(binary, "--lang", dialect, "--profile", "extended", "-e", code)
        assert held in text and plain.exists(), (dialect, text[:400])
        # Execute all four cases on the actual declarative page. Name
        # has type Text and cannot have type Num there.
        for value, expected in [('("The" ("One"))', ['"Num"']), ('("New" ("Name"))', ['"Text"']),
                                ('("New" ("One"))', None), ('("Untyped" ("Name"))', ['"Text"'])]:
            goal = f"(goal (runs {value} $r) (@ (answer $r)))"
            got = answers(command, plain.read_text(), goal, 4000)
            assert got == ([expected] if expected else [], True), (value, got)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--programs", type=int, default=400)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    command = [options.runner.resolve()] if options.runner else [binary, "--lang", "tcalc"]
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def compiled(dialect):
        jobs = [job for job in COMPILED if dialect == "petta" or job[1] in ("Answers", "Short", "Patient")]
        answers = compile_page(binary, work, dialect, jobs)
        assert answers == {job[:2]: job[2] for job in jobs}, (dialect, answers)

    with ThreadPoolExecutor(fixture_jobs(2)) as pool:
        list(pool.map(compiled, ("petta", "he")))
    for name in ("Kernel-Answers", "Unassumed-Answers", "Backwards-Answers", "Applied-Answers", "Patience-Patient"):
        for form in ("tcalc", "inferences"):
            texts = [(work / f"{name}-{dialect}.{form}").read_bytes() for dialect in ("petta", "he")]
            assert texts[0] == texts[1], (name, form)
    run(binary, "--no-results", "--lang", "petta", HERE / "open_premises.metta", work / "Kernel-Answers-petta.inferences")

    absence(binary, command, work)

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
    for program, kinds, (got, finished) in zip(programs, expected, ask(command, work, "Answers", programs)):
        assert finished and set(got) == kinds, (display(written(program)), got, kinds, finished)
    for program, kinds, (got, verdict) in zip(programs, expected, query(binary, work, "Answers", programs)):
        assert set(got) == kinds, (display(written(program)), got, kinds)
        # All three program forms use a computation in place of typed.
        # The independent model checks every value even for an open list.
        assert verdict == "undecided", (display(written(program)), verdict)

    # A committed first type need not fit the caller. A miss there
    # cannot establish that the term has no type.
    hasty = list(ask(command, work, "Hasty", programs))
    for program, kinds, (got, finished) in zip(programs, expected, hasty):
        assert finished and set(got) <= kinds and len(got) <= 1, (display(written(program)), got, kinds, finished)
    assert hasty[0] == ([], True)
    quick = query(binary, work, "Hasty", programs)
    for program, kinds, (got, verdict) in zip(programs, expected, quick):
        assert set(got) <= kinds and len(got) <= 1, (display(written(program)), got, kinds)
        assert (verdict == "answered") == bool(got) and not (kinds and verdict == "refused"), (display(written(program)), verdict)
    assert quick[0] == ([], "undecided")

    for name in ("Answers", "Hasty"):
        image = (work / f"Kernel-{name}-petta.tcalc").read_text()
        assert '(transform "Witness"' in image and '(transform "Untyped"' in image
        for kind in ('("Base")', '("Arrow" ("Base") ("Base"))'):
            assert answers(command, image, f'(goal ("inhabited" {kind}) (@ (answer yes)))', 10000) == (["yes"], True)

    # The first clause of alike grows without end. Only a timed
    # search reaches the successful comparison behind that clause.
    alike = [(BASE, BASE), (("Endo", BASE), ("Arrow", BASE, BASE)), (BASE, ("Endo", BASE))]
    for name in ("Patient", "Stubborn"):
        image = (work / f"Patience-{name}-petta.tcalc").read_text()
        for i, (first, second) in enumerate(alike):
            call = f"(goal (alike {display(written(first))} {display(written(second))}) (@ (answer yes)))"
            got = answers(command, image, call, 160000 if name == "Patient" else 10000)
            expected_reply = (["yes"], True) if name == "Patient" and i < 2 else ([], False)
            assert got == expected_reply, (name, call, got)
        text = "(budget 100000)\n" + (work / f"Patience-{name}-petta.inferences").read_text()
        questions = [f"alike {display(written(first))} {display(written(second))}" for first, second in alike]
        verdicts = [verdict for _, verdict in queried(binary, work / f"{name}-alike.tcalc", text, questions)]
        assert verdicts == (["answered", "answered", "incomplete"] if name == "Patient" else ["incomplete"] * 3), (name, verdicts)

    # More work preserves observed answers. Once a search finishes,
    # additional budget cannot change its result.
    chosen, last = programs[:9], [(set(), False) for _ in range(9)]
    for budget in (1, *(16 << i for i in range(14))):
        current = [(set(got), finished) for got, finished in ask(command, work, "Answers", chosen, budget)]
        for old, new, kinds in zip(last, current, expected):
            assert old[0] <= new[0] <= kinds and (not old[1] or new == old), (budget, old, new, kinds)
            if new[1]:
                assert new[0] == kinds and budget > 1, (budget, new, kinds)
        last = current
    assert all(finished for _, finished in last)
    # The same holds for the verdicts of the inferences.
    last = [None] * 9
    for budget in (1, *(16 << i for i in range(12))):
        verdicts = [verdict for _, verdict in query(binary, work, "Answers", chosen, budget)]
        assert all(new == old if old not in (None, "incomplete") else new in ("incomplete", "undecided")
                   for new, old in zip(verdicts, last)), (budget, verdicts, last)
        assert budget > 1 or set(verdicts) == {"incomplete"}, verdicts
        last = verdicts
    assert "incomplete" not in last, last
    print(f"{len(programs)} programs, {sum(map(bool, expected))} of them with a type and {sum(len(kinds) > 1 for kinds in expected)} with two, "
          f"{sum(bool(kinds) and not got for kinds, (got, _) in zip(expected, hasty))} need more than a first answer")


if __name__ == "__main__":
    main()
