#!/usr/bin/env python3
"""Compute the checker of a page's proofs and ask it about right and wrong ones.

The page gives types to terms that carry none. A reader written here from
its four inferences says what a proof proves. The checker has to say the
same of right proofs and of proofs in which one part is exchanged. Both
dialects have to write the same checker. With --modules DIRECTORY the pages
of the logics are compiled too, and each inference has to record exactly
the unknowns that no answer to its premises determines."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re

from check_contextual_gslt import run
from fixture_jobs import fixture_jobs
from guest_derivations import display, forms
from direct_observations import Probe

CALLS = {"searched": "gslt:compile-with-proofs", "recorded": "gslt:compile-with-recorded-equality"}

# Theory, call, and the number of inferences or the reason of the refusal.
# HE compiles the ones that together use every part of the translation.
COMPILED = [
    ("Typing", "searched", 4), ("Typing", "recorded", 13),
    ("Lists", "searched", 6), ("Lists", "recorded", 16),
    ("Conditional", "searched", 5),
    ("Conditional", "recorded", 15),
    ("Steps", "searched", 5),
    ("Steps", "recorded", "a rewrite is read up to the equations"),
    ("Formed", "searched", 5), ("Formed", "recorded", 14),
    ("Computed", "searched", "a computed judgment has no inferences to prove it"),
    ("Misplaced", "searched", "a judgment argument has the wrong sort"),
    ("Misplaced", "recorded", "a judgment argument has the wrong sort"),
]


HE = {("Typing", "searched"), ("Typing", "recorded"), ("Lists", "recorded"), ("Steps", "recorded")}

# The logics: page, theory, call, the number of inferences, and what the
# proofs record besides the proofs of premises. The other inferences of a
# page record nothing. A term brings the sorts that its own sort mentions.
# A proof of an equality gives both sides, so a conversion records neither.
HOL = {"REFL": "A t", "BETA": "A B t a", "ABS": "A", "NONEMPTY": "A", "DEDUCT_ANTISYM_RULE": "q"}
CURRY = {"ProofLam": "p", "TermLam": "A", "TermApp": "A a"}
EQUALITY = {"==:refl": "S a", "==:apply": "S T f"}
LOGICS = [
    ("HOLLogic", "HOL", "searched", 10, HOL),
    ("HOLLogic", "HOL", "recorded", 10, HOL),
    ("MegalodonLogic", "HOL", "searched", 5, {**CURRY, "Conversion": "q"}),
    ("MegalodonLogic", "HOL", "recorded", 15,
     {**CURRY, **EQUALITY, "==:by:Beta": "A B t a", "==:by:Eta": "A B f", "==:in:Lam": "A", "==:in:All": "A"}),
    ("DeduktiLogic", "", "searched", 5, {}),
    ("DeduktiLogic", "", "recorded", 14, {**EQUALITY, "==:by:Beta": "A t a"}),
    ("MM0Logic", "", "searched", 1, {"Conversion": "S q"}),
    ("MM0Logic", "", "recorded", 5, EQUALITY),
    ("LeanLogic", "Extended", "searched", 14, {"Beta": "A"}),
    ("LeanLogic", "Extended", "recorded", 14, {"Beta": "A"}),
]


def compile_pages(binary, library, work, dialect, jobs):
    """Write the program of each job, and return the number or the refusal by its key."""
    driver = work / f"compile-{dialect}.metta"
    lines = [f"!(import! &self {json.dumps(str(library))})"]
    for key, source, theory, call in jobs:
        target = work / f"{key}-{dialect}.tcalc"
        target.unlink(missing_ok=True)
        lines.append(f"""!(case ({CALLS[call]} {json.dumps(str(source))} {json.dumps(theory)} LNil)
          (((Compiled $rules $frames $text)
            (let $written (fs:write {json.dumps(str(target))} $text) (compiled {json.dumps(key)} $rules)))
           ($refused (answer {json.dumps(key)} $refused))))""")
    driver.write_text("\n".join(lines) + "\n")
    answers = {}
    for line in run(binary, "--lang", dialect, driver).splitlines():
        compiled = re.search(r'\(compiled "([^"]*)" (\d+)\)', line)
        refused = re.search(r'\(answer "([^"]*)" \(gslt:invalid "([^"]*)"', line)
        if compiled or refused:
            key = (compiled or refused)[1]
            assert key not in answers, (key, "the reader produced more than one proof checker")
        if compiled:
            answers[compiled[1]] = int(compiled[2])
        elif refused:
            answers[refused[1]] = refused[2]
    return answers


def answers(binary, work, key, requests):
    program = (work / f"{key}-petta.tcalc").read_text()
    path = work / f"{key}-questions.tcalc"
    result = []
    for job in requests:
        path.write_text(program + job + "\n")
        _, *reply, summary = forms(run(binary, "--lang", "tcalc", "--profile", "first=answer", path))
        assert summary[0] == "explored", (job, summary)
        if reply:
            [(kind, (label, *outputs))] = reply
            assert (kind, label) == ("selected", "answer"), reply
            result.append(tuple(outputs))
        else:
            assert ("finished", "true") in summary, (job, summary)
            result.append(None)
    return result


def ask(binary, work, key, head, proofs, fields):
    slots = " ".join(f"$x{i}" for i in range(fields))
    return answers(binary, work, key, [
        f"(goal ({head} {display(proof)} {slots}) (@ (answer {slots})))" for proof in proofs])


def recorded_fields(program):
    """Recover the proof pattern from each actual take, below its binder."""
    found = {}
    for step in forms(program):
        assert step[0] in ("transform", "step", "native-binder"), step[:2]
        if step[0] != "transform":
            continue
        label = json.loads(step[1]) if step[1].startswith('"') else step[1]
        pattern = step[2][1]
        if pattern[0] == "under":
            pattern = pattern[1][1]
        elif pattern[0] == "goal":
            pattern = pattern[1]
        else:
            continue
        for field in pattern[1:]:
            if isinstance(field, tuple) and field and field[0] == json.dumps(f"proof:{label}"):
                names = [arg[1] if isinstance(arg, tuple) and arg[0] == "@apply" else arg
                         for arg in field[1:]]
                assert label not in found and all(x.startswith("$") for x in names), field
                found[label] = " ".join(x[1:] for x in names if not x.startswith("$proof"))
    return found


# ---- the page read by hand ----

def form(name, *parts):
    return json.dumps(name), *parts


TYPES, BASE = form("Ty"), form("Base")


def endo(kind):
    return form("Endo", kind)


def arrow(domain, result):
    return form("Arrow", domain, result)


def fun(variable, body):
    return form("Fun", (variable + ".", body))


def below(variable, hypothesis, body):
    return variable + ".", (hypothesis + ".", body)


def function(domain, variable, hypothesis, body):
    return form("proof:Function", domain, below(variable, hypothesis, body))


def application(function_proof, argument_proof):
    return form("proof:Application", function_proof, argument_proof)


def equality(name, *parts):
    return form("proof:==:" + name, *parts)


def without_endo(kind):
    head, *parts = kind
    parts = [without_endo(part) for part in parts]
    return arrow(*parts, *parts) if head == '"Endo"' else (head, *parts)


def compared(proof):
    """The two types that a proof of an equality compares."""
    name = json.loads(proof[0]).removeprefix("proof:==:")
    if name == "by:endo":
        return endo(proof[1]), arrow(proof[1], proof[1])
    if name == "refl":
        return proof[2], proof[2]
    known = [compared(part) for part in proof[1:]]
    if None in known:
        return None
    if name == "symm":
        return known[0][1], known[0][0]
    if name == "trans":
        return (known[0][0], known[1][1]) if known[0][1] == known[1][0] else None
    return tuple(form(name.removeprefix("in:"), *(pair[side] for pair in known)) for side in (0, 1))


def proved(proof, known):
    """The term and the type that a proof gives, from what the hypotheses give."""
    if isinstance(proof, str):
        return known[proof]
    name, first, *others = json.loads(proof[0]).removeprefix("proof:"), *proof[1:]
    if name in ("Function", "Redex"):
        variable, (hypothesis, body) = others[0]
        given = proved(body, {**known, hypothesis[:-1]: (variable[:-1], first)})
        made = given and form("Fun", (variable, given[0]))
        if name == "Function":
            return given and (made, arrow(first, given[1]))
        used = proved(others[1], known)
        return (form("App", made, used[0]), given[1]) if given and used and used[1] == first else None
    given = proved(others[0], known)
    if name == "Application":
        used = proved(first, known)
        fits = used and given and used[1][:2] == arrow(given[1], None)[:2]
        return (form("App", used[0], given[0]), used[1][2]) if fits else None
    if first[0].startswith('"proof:'):
        sides = compared(first)
        return (given[0], sides[1]) if given and sides and sides[0] == given[1] else None
    return (given[0], first) if given and without_endo(first) == without_endo(given[1]) else None


def nameless(value, scope=()):
    if isinstance(value, str):
        return f"^{scope.index(value)}" if value in scope else value
    if len(value) == 2 and isinstance(value[0], str) and value[0].endswith("."):
        return "bound", nameless(value[1], (value[0][:-1], *scope))
    return tuple(nameless(part, scope) for part in value)


# ---- proofs with an exchanged part ----

def some_type(rng, depth=2):
    kind = rng.choice([BASE, endo, arrow]) if depth else BASE
    if kind is BASE:
        return BASE
    return kind(*(some_type(rng, depth - 1) for _ in range(1 if kind is endo else 2)))


def some_equality(rng, depth=2):
    names = {"by:endo": 0, "refl": 0, "symm": 1, "trans": 2, "in:Endo": 1, "in:Arrow": 2}
    name = rng.choice([name for name, parts in names.items() if depth or not parts])
    if name == "refl":
        return equality(name, TYPES, some_type(rng))
    if name == "by:endo":
        return equality(name, some_type(rng, 1))
    return equality(name, *(some_equality(rng, depth - 1) for _ in range(names[name])))


FIELDS = {"Function": ("type", "below"), "Application": ("proof", "proof"),
          "Redex": ("type", "below", "proof"), "Conversion": ("reason", "proof")}


def some(rng, call, kind, hypotheses, depth):
    """Any field of a proof. A proof below a binder has one more hypothesis."""
    if kind == "below":
        new = len(hypotheses)
        return below(f"x{new}", f"h{new}", some(rng, call, "proof", [*hypotheses, f"h{new}"], depth))
    if kind == "reason" and call == "recorded":
        return some_equality(rng)
    if kind != "proof":
        return some_type(rng)
    if hypotheses and (not depth or rng.random() < .5):
        return rng.choice(hypotheses)
    name = rng.choice(list(FIELDS)) if depth else "Function"
    return form("proof:" + name, *(some(rng, call, field, hypotheses, max(depth - 1, 0)) for field in FIELDS[name]))


def exchanged(rng, call, kind, value, hypotheses=()):
    """The same field with one part exchanged for another of its sort."""
    if kind == "below":
        variable, (hypothesis, body) = value
        return variable, (hypothesis, exchanged(rng, call, "proof", body, [*hypotheses, hypothesis[:-1]]))
    if kind != "proof" or isinstance(value, str) or rng.random() < .25:
        return some(rng, call, kind, list(hypotheses), 2)
    head, *parts = value
    fields = FIELDS[json.loads(head).removeprefix("proof:")]
    place = rng.randrange(len(parts))
    parts[place] = exchanged(rng, call, fields[place], parts[place], hypotheses)
    return head, *parts


def check_typing(binary, work, call, count):
    """Right proofs, wrong ones, and COUNT exchanges in each right one."""
    def converted(kind, reason, proof):
        return form("proof:Conversion", kind if call == "searched" else reason, proof)

    unfold = equality("by:endo", BASE)
    fold = equality("symm", unfold)
    identity = function(BASE, "x", "h", "h")
    at_endo = function(endo(BASE), "x", "h", "h")
    folded = converted(endo(BASE), fold, identity)
    twice = arrow(BASE, BASE)
    use = function(endo(BASE), "f", "h", function(BASE, "x", "k", application(converted(twice, unfold, "h"), "k")))
    used = fun("f", fun("x", form("App", "f", "x")))
    outer = equality("trans", equality("in:Arrow", unfold, unfold), equality("symm", equality("by:endo", twice)))
    beside = equality("in:Arrow", unfold, equality("refl", TYPES, endo(BASE)))
    right = [
        (identity, (fun("x", "x"), twice)),
        (folded, (fun("x", "x"), endo(BASE))),
        (use, (used, arrow(endo(BASE), twice))),
        (application(use, folded), (form("App", used, fun("x", "x")), twice)),
        (converted(endo(twice), outer, at_endo), (fun("x", "x"), endo(twice))),
        (converted(arrow(twice, endo(BASE)), beside, at_endo), (fun("x", "x"), arrow(twice, endo(BASE)))),
        (form("proof:Redex", twice, below("f", "h", "h"), identity), (form("App", fun("f", "f"), fun("x", "x")), twice)),
    ]
    wrong = [
        application(identity, identity),
        application(use, identity),
        converted(BASE, equality("refl", TYPES, BASE), identity),
        converted(endo(twice), unfold, identity),
        function(BASE, "f", "h", application("h", "h")),
        form("proof:Redex", BASE, below("f", "h", "h"), identity),
    ]
    rng = random.Random(20261223)
    proofs = [proof for proof, _ in right] + wrong
    proofs += [exchanged(rng, call, "proof", proof) for proof, _ in right for _ in range(count)]
    expected = [answer for _, answer in right] + [None] * len(wrong) + [proved(proof, {}) for proof in proofs[len(right) + len(wrong):]]
    # The reader agrees with the verdicts that are written out above.
    assert [nameless(proved(proof, {}) or ()) for proof in proofs] == [nameless(answer or ()) for answer in expected]
    results = ask(binary, work, f"Typing-{call}", "typed", proofs, 2)
    for proof, answer, statement in zip(proofs, results, expected):
        assert nameless(answer or ()) == nameless(statement or ()), (display(proof), answer, statement)
    # A statement that is given has to be the one that the proof proves.
    given = [f"(goal (typed {display(proof)} {display(term)} {display(kind)}) (@ (answer yes)))"
             for proof, (term, kind) in right for kind in (kind, endo(kind))]
    verdicts = answers(binary, work, f"Typing-{call}", given)
    assert [bool(verdict) for verdict in verdicts] == [True, False] * len(right), verdicts
    return len(proofs), sum(statement is not None for statement in expected)


def check_others(binary, work):
    """A sort that no argument shows, and a condition that asks a judgment."""
    lists = form("List", TYPES)
    turn = ("l.", form("Reverse", TYPES, "l"))
    empty, rest = form("proof:ReverseNil", TYPES), form("Nil", TYPES)
    turned = form("Reverse", TYPES, rest)
    for call in CALLS:
        assert ask(binary, work, f"Lists-{call}", "equal", [
            empty, form("proof:Map", lists, lists, turn, empty),
            form("proof:Map", lists, lists, turn, form("proof:ReverseNil", lists)),
        ], 3) == [(lists, turned, rest), (lists, form("Reverse", TYPES, turned), turned), None]
    # The proof that Base is small says for which type the equation is used.
    shorter = equality("by:grow", form("proof:Small"))
    proofs = [form("proof:Conversion", shorter, function(kind, "x", "h", "h")) for kind in (BASE, arrow(BASE, BASE))]
    [answer, refused] = ask(binary, work, "Conditional-recorded", "typed", proofs, 2)
    assert answer and nameless(answer) == nameless((fun("x", "x"), BASE)) and refused is None, (answer, refused)
    # The condition has its own proof. It can only supply Base.
    small = form("proof:Small")
    assert ask(binary, work, "Conditional-searched", "small", [small], 1) == [(BASE,)]
    # A formation-restricted equation requires evidence for both endpoints.
    # Neither a bare claim nor evidence at a different judgment suffices.
    for mode in CALLS:
        assert ask(binary, work, f"Formed-{mode}", "same",
                   [form("proof:unit"), form("proof:unit", small, small)], 3) == [None, None]


def check_logics(binary, library, work, modules):
    """Each inference records the unknowns that no answer determines, and no others."""
    jobs = [(f"{page}-{call}", modules / f"{page}.module", theory, call) for page, theory, call, _, _ in LOGICS]
    answers = compile_pages(binary, library, work, "petta", jobs)
    for page, _, call, count, expected in LOGICS:
        key = f"{page}-{call}"
        assert isinstance(answers.get(key), int), (key, answers)
        recorded = recorded_fields((work / f"{key}-petta.tcalc").read_text())
        assert len(recorded) == count, (page, call, count, recorded)
        assert {name: names for name, names in recorded.items() if names} == expected, (page, call, recorded)


def conversions(binary, work):
    # The outer binder represents a surrounding scope. Eta may discard
    # a binder only when its function is independent of the bound name.
    def compare(lhs, rhs):
        return f'(join-at (e. "Expr") (e. {lhs}) (e. {rhs}) (@ (answer yes)))'

    ty, kind = '("Sort" ("Type"))', '("Sort" ("Kind"))'
    identity = f'("Lam" {ty} (x. x))'
    nested = f'("App" ("Lam" {ty} (f. ("App" f {ty}))) {identity})'
    assert answers(binary, work, "DeduktiLogic-searched",
                   [compare(nested, ty), compare(nested, kind)]) == [("yes",), None]
    prop = '("Prop")'
    eta = f'("Lam" {prop} {prop} (x. ("Ap" {prop} {prop} e x)))'
    # This theory has a symmetric exchange relation. Check the directed
    # eta contraction by its actual firing, without exploring expansions.
    program = (work / "MegalodonLogic-searched-petta.tcalc").read_text()
    request = (f'(exchange (e. ("Fun" {prop} {prop})) (e. {eta}) '
               '(f. (@ (await (check (= f (e. e))) (make (answer yes))))))')
    probe = Probe(binary, work / "eta", 10000, 20, None, "Eta")
    proof = probe.witness("contract", program, request)
    assert any(label.endswith(".Eta") for label in proof.used), proof.steps
    probe.invalid("capture", program, request.replace(" e x", " x x"), proof.steps)


def check_absence(binary, library, work, dialect):
    """The receiver must repeat the absence test for the submitted input."""
    dispatch = Path(__file__).resolve().parents[1] / "gslt/Dispatch.module"
    answers = compile_pages(binary, library, work, dialect, [
        (name, dispatch, name, "searched") for name in ("Signals", "Gate")])
    assert answers.keys() == {"Signals", "Gate"} and all(isinstance(n, int) for n in answers.values())
    for name in answers:
        image = (work / f"{name}-{dialect}.tcalc").read_text()
        probe = Probe(binary, work / f"{name}-{dialect}", 10000, 20, None, "Wait")
        wait = '(goal (delayed ("proof:Wait" ("Timer")) ("Timer")) (@ (answer yes)))'
        proof = probe.witness("delayed", image, wait)
        assert proof.used["Wait"] == 1
        urgent = wait.replace('"Timer"', '"Visitor"')
        probe.require("urgent", image, urgent, False)
        probe.invalid("changed-input", image, urgent, proof.steps)
        probe.require("changed-argument", image, wait.replace('"Timer"', '"Visitor"', 1), False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--modules", type=Path, help="the directory with the pages of the logics")
    parser.add_argument("--exchanges", type=int, default=40, help="exchanged parts for each right proof")
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    library = here.parents[1] / "lib/tcalc_gslt_proofs.metta"
    page = here / "judgments_with_proofs.module"

    def compiled(dialect):
        check_absence(binary, library, work, dialect)
        chosen = [job for job in COMPILED if dialect == "petta" or job[:2] in HE]
        jobs = [(f"{theory}-{call}", page, theory, call) for theory, call, _ in chosen]
        answers = compile_pages(binary, library, work, dialect, jobs)
        for theory, call, expected in chosen:
            key = f"{theory}-{call}"
            if isinstance(expected, str):
                assert answers.get(key) == expected, (dialect, key, answers)
            else:
                program = (work / f"{key}-{dialect}.tcalc").read_text()
                assert answers[key] == sum(row[0] == "transform" for row in forms(program))
                # Count contractions separately from sort conversions. A
                # conversion forwards the entire subject and continuation.
                contractions = []
                for t in forms(program):
                    if t[0] != "transform" or t[2][1][0] != "redex":
                        continue
                    if isinstance(t[2][1][2], tuple):
                        contractions.append(t[1])
                    else:
                        assert t[-1][0] == "make" and t[-1][1][0] == "redex", t
                        assert t[-1][1][2:] == t[2][1][2:], t
                assert contractions == (['"beta"'] if theory == "Steps" else []), contractions
                assert len(recorded_fields(program)) + len(contractions) == expected, (
                    dialect, key, expected, recorded_fields(program))

    with ThreadPoolExecutor(fixture_jobs(2)) as pool:
        list(pool.map(compiled, ("petta", "he")))
    for theory, call, result in COMPILED:
        if isinstance(result, int) and (theory, call) in HE:
            texts = [(work / f"{theory}-{call}-{dialect}.tcalc").read_bytes() for dialect in ("petta", "he")]
            assert texts[0] == texts[1], (theory, call)

    counts = [check_typing(binary, work, call, options.exchanges) for call in CALLS]
    check_others(binary, work)
    if options.modules:
        check_logics(binary, library, work, options.modules.resolve(strict=True))
        conversions(binary, work)
    print(f"{len(COMPILED)} pages compiled or refused, {len(HE)} of them in both dialects; "
          f"{sum(all_ for all_, _ in counts)} proofs, {sum(right for _, right in counts)} of them right"
          + (f"; {len(LOGICS)} checkers of logics" if options.modules else ""))


if __name__ == "__main__":
    main()
