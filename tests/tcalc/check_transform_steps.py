#!/usr/bin/env python3
"""Check the ordinary module compiler and its observable answers against
independent arithmetic, scope, occurrence and control examples.
"""
import argparse
import json
import operator
import os
from pathlib import Path
import re
import resource
import subprocess

from check_petta_definition import Writer, atoms_of
from transform_program import ROOT, compile_module, trees


def run(cmd, limit=10):
    """`limit` counts processor seconds: a busy machine changes no outcome."""
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=60 * limit, cwd=ROOT,
                       env=dict(os.environ, CETTA_CHECK="tcalc.shortcuts=checked"),
                       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (limit, limit)))
    assert not p.returncode and not p.stderr, (cmd, p.stdout[-500:], p.stderr[-500:])
    return p.stdout


def execute(command, file, program, request):
    file.write_text(program + "\n" + request + "\n")
    output = run([*command, file])
    assert "(shortcuts disagreed)" not in output
    return trees(output)


def compiler_entries(binary, work):
    source = '"tests/tcalc/modules/gslt/FullLambda.module" "FullLambda" LNil'
    script = "\n".join([
        '!(import! &self "lib/tcalc_gslt_transform.metta")',
        f'!(gslt:compile-transform {source})',
        f'!(gslt:compile-transform-observing {source} ())',
        f'!(gslt:compile-transform-using-notation {source} ())',
        '!(gslt:compile-transform "examples/IterPoll.module" "IterPoll" LNil)',
        '!(gslt:compile-transform "tests/tcalc/judgment_scopes.module" "JudgmentScopes" LNil)',
    ])
    # Each public call must agree byte for byte with the module command.
    # HE escapes newlines in result strings, PeTTa prints them literally.
    lam = (work / "FullLambda.tcalc").read_text()
    poll_text = (work / "IterPoll.tcalc").read_text()
    scoped = (work / "JudgmentScopes.tcalc").read_text()
    pattern = re.compile(r'\(Compiled (\d+) (\d+) ("(?:[^"\\]|\\.)*")\)')
    for dialect in ("petta", "he"):
        result = run([binary, "--lang", dialect, "-e", script], 30)
        programs = [(int(r), int(f), json.loads(text, strict=False)) for r, f, text in pattern.findall(result)]
        expected = [(1, 3, lam)] * 3 + [(4, 0, poll_text), (34, 0, scoped)]
        assert programs == expected, (dialect, [(a, b) for a, b, text in programs], result[-240:])
    print("Both hosts agree with the command-line compiler on all ten calls")


def answers(command, file, program, request, pending):
    forms = execute(command, file, program, request)
    assert (forms[-1][0] == "explored" and ["finished", "true"] in forms[-1]
            and ["cycle", "false"] in forms[-1]), (request, forms[-1])
    replies, blocked = [], 0
    for form in forms:
        if form[0] in ("interpretation", "explored"):
            continue
        assert form[0] == "outcome" and len(form) == 2, (request, form)
        atom = form[1]
        if atom[0] == pending:
            if pending == "run":
                assert atom[1] == "normal" and atom[2][0] == "return-values", atom
            blocked += 1
        else:
            assert atom[0] == "answer" and len(atom) == 2, (request, atom)
            replies.append(atom[1])
    return replies, blocked


def arithmetic(command, file, program):
    def modulo(a, b):
        return '("zNone")' if not b else f'("zSome" {Writer.number(a % b)})'

    ops = {"zAdd": operator.add, "zSub": operator.sub, "zMul": operator.mul,
           "zLess": lambda a, b: '("tt")' if a < b else '("ff")', "zMod": modulo,
           "zAnd": operator.and_, "zOr": operator.or_, "zXor": operator.xor}
    n = blocked = 0
    for name, op in ops.items():
        for a, b in [(0, 5), (17, 25), (123, -45), (-7, 3), (-200, -31), (255, 256), (3, 0)]:
            q = f"({name} {Writer.number(a)} {Writer.number(b)} $r)"
            expected = op(a, b)
            want = trees(Writer.number(expected) if isinstance(expected, int) else expected)
            got, waiting = answers(command, file, program, f"(goal {q} (@ (answer $r)))", "goal")
            assert got == want and not waiting, (name, a, b, got, want, waiting)
            n += 1
            blocked += waiting
    print(f"{n} arithmetic questions agreed, {blocked} suspended goal outcomes")


def alpha(term, names=()):
    if isinstance(term, str):
        return ("bound", names.index(term)) if term in names else term
    if len(term) == 2 and isinstance(term[0], str) and term[0].endswith("."):
        return "binder", alpha(term[1], (term[0][:-1], *names))
    return tuple(alpha(t, names) for t in term)


def lambdas(command, file, program):
    ok, err = '("Ok")', '("Err")'

    def app(a, b):
        return f'("App" {a} {b})'

    def lam(x, body):
        return f'("Lam" ({x}. {body}))'

    def redex(t):
        return app(lam("x", "x"), t)

    cases = [
        (ok, []),
        (lam("x", "x"), []),
        (app(ok, err), []),
        (redex(ok), [ok]),
        (app(redex(ok), err), [app(ok, err)]),
        (app(err, redex(ok)), [app(err, ok)]),
        (app(redex(ok), redex(err)), [app(ok, redex(err)), app(redex(ok), err)]),
        (lam("x", redex("x")), [lam("y", "y")]),
        (lam("scope", app(lam("y", "scope"), err)), [lam("z", "z")]),
        (lam("a", lam("b", app(lam("z", app("z", "a")), "b"))),
         [lam("u", lam("v", app("v", "u")))]),
        (lam("x", app(lam("y", lam("x", "y")), "x")), [lam("a", lam("b", "a"))]),
    ]
    compare_successors(command, file, program, "Term", cases)


def exchange(command, file, program):
    source = '("Start" ("Nu" (a. ("Nu" (b. ("Out" a b))))))'
    target = '("Result" ("Nu" (x. ("Nu" (y. ("Out" y x))))))'
    compare_successors(command, file, program, "Proc", [(source, [target]), (target, [])])


def vectors(command, file, program):
    cases = [('("Drop" ("Seq"))', [])]
    for fields in (['("One")'], ['("Zero")', '("One")'], ['("One")', '("Zero")', '("One")']):
        before = '("Drop" ("Seq" ' + " ".join(fields) + "))"
        after = '("Seq" ' + " ".join(fields[1:]) + ")"
        cases.append((before, [after]))
    compare_successors(command, file, program, "Seq", cases)


def clock(command, file, program):
    compare_successors(command, file, program, "Time", [
        ('("One")', ['("Two")']), ('("Two")', ['("Four")']), ('("Four")', [])])
    # A continuation can ask for a second step without consulting the source evaluator.
    request = ('(focus "Time" (e. ("One")) '
               '(r. (@ (focus "Time" r (s. (@ (answer (@apply s unit))))))))')
    assert answers(command, file, program, request, "focus") == ([['"Four"']], 0)


def compare_successors(command, file, program, sort, cases):
    blocked = 0
    tag = sort if sort.startswith("(") else json.dumps(sort)
    for source, expected in cases:
        request = f'(focus {tag} (e. {source}) (r. (@ (answer (@apply r unit)))))'
        got, waiting = answers(command, file, program, request, "focus")
        want = {alpha(trees(t)[0]) for t in expected}
        assert {alpha(t) for t in got} == want, (source, got, want)
        blocked += waiting
    print(f"{len(cases)} one-step successor sets agreed, {blocked} suspended focus outcomes")


def voting(command, file, program):
    a = '("Vote" ("Alice") ("Red"))'
    b = '("Vote" ("Bob") ("Red"))'
    pending = '("Pending" ("Carol"))'
    compare_successors(command, file, program, "Net", [
        ('("Pool" ("Ballot" ("Alice")))', [f'("Pool" {a})', '("Pool" ("Vote" ("Alice") ("Blue")))']),
        (f'("Pool" {pending} {a})', []),
        (f'("Pool" {pending} {b} {a})', [f'("Pool" ("Accepted" ("Carol") ("Red")) {a} {b})']),
        (f'("Pool" ("Accepted" ("Alice") ("Red")) ("Accepted" ("Bob") ("Blue")) {pending})',
         ['("Pool" ("Conflict"))']),
    ])


def secrets(command, file, program):
    compare_successors(command, file, program, "Net", [
        ('("Scope" (k. ("Pool" ("Exposed" k))))', ['("Compromised")']),
        ('("Scope" (k. ("Pool" ("Exposed" ("Pub")))))', ['("Pool" ("Exposed" ("Pub")))']),
        ('("Scope" (k. ("Pool" ("Recv" k) ("Enc" ("Secret") k))))',
         ['("Scope" (k. ("Pool" ("Delivered" ("Secret")))))']),
        ('("Scope" (k. ("Pool" ("Key" k))))', ['("Scope" (k. ("Pool" ("Attacker" k))))']),
    ])


def focus_results(command, file, program, sort, value, depth=1):
    """Keep names, frames and all intermediate values in the same execution."""
    resume = f'(answer (@apply reply{depth} unit))'
    for level in reversed(range(1, depth + 1)):
        term = f'reply{level - 1}' if level > 1 else f'(e. {value})'
        resume = f'(focus "{sort}" {term} (reply{level}. (@ {resume})))'
    forms = execute(command, file, program, resume)
    assert ["finished", "true"] in forms[-1] and ["cycle", "false"] in forms[-1], forms[-1]
    return [node[1] for kind, *atoms in forms if kind == "outcome"
            for node in atoms if node[0] == "answer"]


def scoped_operands(binary, command, work):
    """A missing operand can be the surrounding variable at its own sort."""
    page = ROOT / "tests/tcalc/argument_search.module"
    program = compile_module(binary, work, page, "Bare")
    for op in ("Argument", "Choose", "Later"):
        for arg, ok in [('a', True), ('b', True), ('("Wrap" a)', True), ('("Yes")', False)]:
            source = f'("Under" (a. ("Under" (b. ("{op}" {arg})))))'
            got = focus_results(command, work / "operand.tcalc", program, "Prop", source)
            expected = trees('("Under" (u. ("Under" (v. ("Yes")))))') if ok else []
            assert list(map(alpha, got)) == list(map(alpha, expected)), (source, got)


def allocation(binary, command, work):
    page = ROOT / "tests/tcalc/modules/gslt/RhoWithNew.module"
    program = compile_module(binary, work, page, "", destination=work / "allocation.tcalc")
    assert program.count("(fresh ") == 2 and "FreshAtom" not in program
    folder = work / "allocation"
    folder.mkdir(exist_ok=True)
    (folder / "Rho.module").write_text(page.with_name("Rho.module").read_text())
    renamed = folder / page.name
    renamed.write_text(page.read_text().replace("FreshAtom", "Provide"))
    assert compile_module(binary, work, renamed, "", destination=work / "renamed.tcalc") == program
    renamed.write_text(renamed.read_text().replace("Provide(world, _)", "Provide(_, world)"))
    compile_module(binary, work, renamed, "",
                   invalid=("an issuer has one given world and one output", "Provide"))

    z = '("PZero")'
    public = f'("NQuote" {z})'
    world = '("WorldExtend" ("World0") ν[0])'
    new = lambda body: f'("PNew" (k. {body}))'
    par = lambda a, b: f'("PPar" {a} {b})'
    emit = lambda n, body=z: f'("POutput" {n} {body})'
    receive = lambda n, body=z: f'("PInput" {n} (x. {body}))'

    def check(p, n, result):
        state = f'("Config" ("World0") {p})'
        answers = focus_results(command, work / "rho.tcalc", program, "Configuration", state, n)
        expected = [] if result is None else trees(f'("Config" {world} {result})')
        assert answers == expected, (state, answers, expected)

    check(new(emit("k")), 1, emit("ν[0]"))
    check(new('("PDrop" k)'), 1, '("PDrop" ν[0])')
    check(new(par(receive("k"), emit("k"))), 2, z)
    check(par(new(emit("k")), receive(public, emit(public))), 2, None)
    check(par(new(emit(public)), receive(public, emit(public))), 2, emit(public))
    # The receiver learns the issued name via Quote(Drop(k)), then uses it.
    check(par(new(par(emit(public, '("PDrop" k)'), receive("k"))), receive(public, emit("x"))), 3, z)
    check(par(new(par(emit(public), receive("k"))), receive(public, emit("x"))), 3, None)
    print("Allocation, neutral dereference, private/public communication, disclosure and renamed provider agreed")


def free_names(binary, command, work):
    program = compile_module(binary, work, "tests/tcalc/freshness_premises.module", "FreshnessPremises")
    a = '((Free "Name") "a")'
    here = f'("Var" {a})'
    other = '("Var" ((Free "Name") "b"))'
    local = '("Lam" (a. ("Var" a)))'
    for term, yes in [(here, False), (other, True), (local, True),
                      (f'("Lam" (a. {here}))', False)]:
        for value in (f'("Pair" {a} {term})', f'("Check" {term})',
                      f'("CheckAll" {a} ("Bag" {local} {term}))'):
            got = focus_results(command, work / "free.tcalc", program, "Term", value)
            assert got == (trees('("Ok")') if yes else []), (value, got)
    empty = f'("CheckAll" {a} ("Bag"))'
    assert focus_results(command, work / "free.tcalc", program, "Term", empty) == trees('("Ok")')
    print("Free parameters, literal tests, lexical shadowing and universal member tests agreed")


def poll(command, file, program):
    def row(value):
        label, *fields = value.split()
        return "(" + " ".join([label, *map(row, fields)]) + ")"

    def named(tree):
        return tuple(named(t) for t in tree) if isinstance(tree, list) else tree.strip('"')

    for fresh, phase, fallback in [
        ("Yes", "Focus", "Select Auto Advance"), ("Yes", "Auto", "Select Auto Advance"),
        ("No", "Focus", "Continue Focus Advance"), ("No", "Auto", "Explore Auto Advance"),
    ]:
        for signals in ([], ["Notice"], ["Task"], ["Notice", "Task"], ["Notice", "Task"] * 2):
            inputs = ["Poll", f"Fresh {fresh}", f"Phase {phase}", *signals]
            run = execute(command, file, program, " ".join(row(t) for t in inputs))
            assert ["finished", "true"] in run[-1] and ["cycle", "false"] in run[-1], run[-1]
            [got] = [tuple(sorted(named(f[1:]))) for f in run if f[0] == "outcome"]
            rest = list(signals)
            choice = fallback
            if "Task" in rest:
                rest.remove("Task")
                choice = "Direct Focus Reset"
            want = tuple(sorted(named(trees(" ".join(row(t) for t in [*rest, f"Prepare {choice}"])))))
            assert got == want, (inputs, got, want)
    print("20 poll decisions agreed including leftover tasks and notices")


def first_answers(binary, command, work):
    """The first projection commits before the caller compares its answer."""
    page = "tests/tcalc/computed_premises.module"
    one = '("One")'
    base = '("Base")'
    arrow = f'("Arrow" {base} {base})'
    for mode in ("Answers", "Hasty"):
        program = compile_module(binary, work, page, "Kernel", strategy=mode)
        # One has two types. The second can solve a later obligation
        # only when the child's result has not already been committed.
        wanted = [base, arrow] if mode == "Answers" else [base]
        for question, expected in (
                (f"type {one}", wanted),
                (f'runs ("The" {one} {base})', [base]),
                (f'runs ("The" {one} {arrow})', wanted[1:]),
                (f'runs ("The" ("Fun" {base} (v. v)) {arrow})', [arrow])):
            result = execute(command, work / "first.tcalc", program,
                             f"(goal ({question} $y) (@ (answer $y)))")
            assert ["finished", "true"] in result[-1] and ["cycle", "false"] in result[-1]
            got = [row[1][1] for row in result if row[0] == "outcome" and row[1][0] == "answer"]
            assert sorted(got) == sorted(trees(" ".join(expected))), (question, got, expected)
    print("Both type choices, a committed child answer and a local assumption checked")


def focus_library(binary):
    # A client with a compiled image should need no compiler or file reader.
    # Its own @ operation must not evaluate the Transform continuation.
    source = r'''!(import! &self (library tcalc_gslt_focus))
(= (@ $x) (host-called $x))
(= (image) "(step one) (native-binder lam) (transform call (take (focus \"T\" (e. (go (@apply $x e))) $k)) (make (* (@apply $k $x))))")
!(gslt:focus-successors (image) "T" (go value) "")
!(gslt:focus-successors (image) "T" (stuck value) "")
!(gslt:focus-successors (image) "T" (go interrupted) "budget=1")
!(gslt:focus-successors (image) "T" (go next) "")'''
    for dialect in ("petta", "he"):
        result = run([binary, "--lang", dialect, "--profile", "extended", "-e", source])
        lines = [line.strip("[]") for line in result.splitlines()]
        replies = [line for line in lines if line.startswith(("(complete ", "(unfinished "))]
        assert replies == ["(complete (LCons value LNil))", "(complete LNil)",
                           "(unfinished LNil)", "(complete (LCons next LNil))"], result[-300:]
    print("Both hosts can run a compiled focus without the compiler")


def admission(binary, command, work):
    module = work / "Guards.module"
    module.write_text('''Module Guards {
  Theory Guards() {
    Types { T; }
    Terms { A . |- "A" : T; B . |- "B" : T; }
    Judgments {
      id(T) -> (T); rel(T) -> (T); lam(T) -> (T);
      before(T) -> (T); after(T) -> (T); hidden(T) -> (T); late(T) -> (T);
      wrong(T) -> (T);
    }
    Inferences {
      Apart . |- id((A), (A));
      RelAB . |- rel((A), (B));
      Reserved . |- lam((A), (B));
      Before . x:T, y:T | [T] x /= y, rel(x, y) |- before(x, y);
      After . x:T, y:T, z:T | id(x, y), [T] y /= (B), rel(y, z) |- after(x, z);
      Hidden . x:T, z:T | [T] x /= z, rel(x, z) |- hidden(x, x);
      Late . x:T, y:T, z:T | id(x, y), [T] y /= z, rel(y, z) |- late(x, x);
      Wrong . x:T, y:T | [T] x /= y, id(x, y) |- wrong(x, y);
    }
  }
  theory Guards()
}''')
    program = compile_module(binary, work, module, "Guards", 9)
    file = work / "run.tcalc"
    for name in ("before", "after", "hidden", "late", "lam", "wrong"):
        expected = [] if name == "wrong" else [[('"A"' if name in ("hidden", "late") else '"B"')]]
        head = '"lam"' if name == "lam" else name
        request = f'(goal ({head} ("A") $r) (@ (answer $r)))'
        got, waiting = answers(command, file, program, request, "require-apart")
        assert got == expected, (name, got, expected)
        assert waiting == int(name == "wrong"), (name, waiting)
    empty = work / "NoWitness.module"
    empty.write_text('''Module NoWitness {
  Theory NoWitness() {
    Types { A; Empty; }
    Terms { a . |- "a" : A; }
    Judgments { ok(A); }
    Inferences { NeedEmpty . x:A, y:Empty |- ok(x); }
  }
  theory NoWitness()
}''')
    # The hidden y still needs a value of Empty. The source is valid,
    # and its only request remains unanswered at that precise sort.
    no_witness = compile_module(binary, work, empty, "NoWitness")
    request = '(goal (ok ("a")) (@ (answer forged)))'
    assert answers(command, file, no_witness, request, "inhabitant") == ([], 1)
    inhabited = work / "WithWitness.module"
    inhabited.write_text(empty.read_text().replace('a . |- "a" : A;', 'a . |- "a" : A; w . |- "w" : Empty;'))
    witness = compile_module(binary, work, inhabited, "NoWitness")
    assert answers(command, file, witness, '(goal (ok ("a")) (@ (answer yes)))', "inhabitant") == (["yes"], 0)
    print("Ordered premises, failed guard, reserved head and missing witness checked")
    bag = work / "Items.module"
    bag.write_text('''Module Items {
  Theory Items() {
    Types { Elem; }
    Terms { A . |- "a" : Elem; B . |- "b" : Elem; Ok . |- "ok" : Elem; }
    Rewrites { "Fire" . |- {(A), (B)} ~> {(Ok)}; }
  }
  theory Items()
}''')
    program = compile_module(binary, work, bag, "Items", 1)
    ok = ['((HashBag "Elem") ("Ok"))']
    compare_successors(command, file, program, '(HashBag "Elem")', [
        ('((HashBag "Elem") ("B") ("A"))', ok),
        ('((HashBag "Elem") ("A") ("B"))', ok),
        ('((HashBag "Elem") ("A") ("A"))', []),
    ])


def negative_calls(binary, command, work):
    module = work / "Negative.module"
    module.write_text('''Module Negative {
  Theory Negative() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; P . x:T, y:T |- "pair" x y : T; }
    Judgments { listed(T) -> (T); outside(T) -> (T); bound(T); free(T);
      choose(T) -> (T); reaches(T); none(T); exists(T); forever(T); missing(T);
      grows(T); unbounded(T); }
    Inferences {
      First . |- listed((A), (B));
      Same . x:T |- listed((P x x), (A));
      Default . x:T | not listed(x) |- outside(x, x);
      Empty . x:T | not bound(x) |- free(x);
      Always . x:T |- choose(x, (B));
      Sometimes . |- choose((A), (A));
      Through . x:T, y:T, z:T | choose(x, y), listed(y, z) |- reaches(x);
      None . x:T | not reaches(x) |- none(x);
      Exists . x:T | not none(x) |- exists(x);
      Forever . x:T | forever(x) |- forever(x);
      Missing . x:T | not forever(x) |- missing(x);
      Grow . x:T | grows((P x (A))) |- grows(x);
      Unbounded . x:T | not grows(x) |- unbounded(x);
    }
  }
  theory Negative()
}''')
    file = work / "negative.tcalc"
    program = compile_module(binary, work, module, "Negative")
    # choose is called transitively, outside is never tried by a negative goal.
    helpers = {f[1].strip('"') for f in trees(program) if f[0] == "transform"}
    assert {s for s in helpers if s.startswith("search.ask.")} == {
        "search.ask." + j for j in ("listed", "bound", "reaches", "none", "forever", "grows")}
    # Always receives a distinct formal in every field. Only Sometimes
    # can fail here, even though both can be tried by the observer.
    assert {"search.offer.choose", "search.miss.Sometimes"} <= helpers
    assert helpers.isdisjoint({"search.miss.Always", "search.offer.outside", "search.miss.Default"})
    for data, absent in [('("A")', False), ('("B")', True), ('("P" ("A") ("A"))', False),
                         ('("P" ("A") ("B"))', True)]:
        goal = f'(goal (outside {data} $r) (@ (answer $r)))'
        got, stopped = answers(command, file, program, goal, "failed")
        assert got == (trees(data) if absent else []) and stopped == int(not absent), (goal, got, stopped)
    query = '(goal (free ("A")) (@ (answer yes)))'
    assert answers(command, file, program, query, "goal") == (["yes"], 0)
    # The first choice produces B. Only A has a second choice, and only
    # that second choice meets the next premise. Failure must not bind y
    # in the next attempt. The outer negation checks both directions.
    for name, value, yes in [("none", "A", False), ("none", "B", True),
                             ("exists", "A", True), ("exists", "B", False)]:
        question = f'(goal ({name} ("{value}")) (@ (answer yes)))'
        assert answers(command, file, program, question, "failed") == (
            (["yes"], 0) if yes else ([], 1)), question
    # A finite cyclic graph and a growing search both leave the
    # premise unanswered. Only the former has been fully explored.
    for query, finished, cycle in [
        ('(goal (outside $v $r) (@ (answer $r)))', "true", "false"),
        ('(goal (missing ("A")) (@ (answer wrong)))', "true", "true"),
        ('(goal (unbounded ("A")) (@ (answer wrong)))', "false", "false"),
    ]:
        state = execute(command, file, "(budget 3500)\n" + program, query)
        assert not any(a[0] == "answer" for k, *xs in state if k == "outcome" for a in xs)
        assert ["finished", finished] in state[-1] and ["cycle", cycle] in state[-1], state[-1]
        if finished == "false":
            assert ["work", "3500"] in state[-1], state[-1]
        if "outside" in query:
            assert any(a[0] == "waiting" for k, *xs in state if k == "outcome" for a in xs), state
    module.write_text(module.read_text().replace("not forever(x)", "not missing(x)"))
    compile_module(binary, work, module, "Negative",
                   invalid=("a judgment after not leads back to the one that asks", ("Missing", "missing")))
    print("Negative calls checked on facts, branching, nesting, empty, open and cyclic questions")


def scopes(command, file, program):
    a = '("Lam" (x. ("A")))'
    ident = '("Lam" (x. x))'
    f = '("Lam" (x. ("F" x)))'
    outer = '("Lam" (x. ("Lam" (y. ("F" x)))))'
    inner = '("Lam" (x. ("Lam" (y. ("F" y)))))'
    cases = [
        ("over", f, f), ("across", f, f), ("linked", ident, f),
        ("two", outer, outer), ("two", inner, inner), ("escapes", a, '("A")'),
    ]
    for name, term, expected in cases:
        request = f"(goal ({name} {term} $r) (@ (answer $r)))"
        got, waiting = answers(command, file, program, request, "under")
        assert not waiting and len(got) == 1 and alpha(got[0]) == alpha(trees(expected)[0]), (request, got)
    checks = [
        (f'(over {f} ("Lam" (y. ("F" y))))', None),
        (f"(over {f} {ident})", "run"),
        (f'(over {f} ("Lam" (y. $out)))', "run"),
        (f"(escapes {ident} $out)", "run"),
        (f"(accepts {ident})", None), (f"(accepts {f})", "failed"),
        (f"(accepts {a})", "failed"), (f"(differ {a})", None),
        (f"(differ {ident})", "failed"),
        (f"(separated {ident})", None), (f"(separated {a})", "run"),
    ]
    for term, blocked in checks:
        request = f"(goal {term} (@ (answer yes)))"
        result = answers(command, file, program, request, blocked)
        assert result == (([], 1) if blocked else (["yes"], 0)), (request, result)
    print(f"{len(cases) + len(checks)} scoped calls checked including nested binders and non-escape")


def arithmetic_annotations(binary, command, work):
    source = ROOT / "tests/tcalc/numbers_on_a_page.module"
    page = work / source.name
    # Compare identical observations. Selecting only the first answer
    # is a separate operation from deriving the answers.
    page.write_text(source.read_text().replace("*: first;", "*: all;"))
    plain = compile_module(binary, work, page, "Kernel", strategy="ByInferences")
    named = compile_module(binary, work, page, "Kernel", strategy="ByMachine")
    assert plain == named
    one = '("Odd" ("Zero"))'
    nine = f'("Odd" ("Even" ("Even" {one})))'
    request = f'(goal (nine {one} $r) (@ (answer $r)))'
    assert answers(command, work / "run.tcalc", named, request, "goal") == (trees(nine), 0)
    for strategy, reason, detail in [
        ("TwoDigits", "numbers are written with zero, twice a number and twice a number and one", 2),
        ("OneVariable", "a variable stands once among the known arguments", "sum"),
    ]:
        compile_module(binary, work, page, "Kernel", strategy=strategy, invalid=(reason, detail))
    print("Arithmetic annotations preserve the program and the answer")


def compiled_claims(binary, command, work):
    clock_page = ROOT / "tests/tcalc/modules/gslt/Clock.module"
    facts = work / "Guards.module"
    one, two, four = (json.dumps(f'"{name}"()') for name in ("One", "Two", "Four"))
    a, b = (json.dumps(f'"{name}"()') for name in ("A", "B"))
    cases = [
        (clock_page, "Clock", f'(outgoing {one})', ['("Two")']),
        (clock_page, "Clock", f'(prove {one} "~>" {two})', ['("Two")']),
        (clock_page, "Clock", f'(prove {one} "~>" {four})', []),
        (clock_page, "Clock", f'(prove {one} "~>*" {four})', ['("Four")']),
        (clock_page, "Clock", f'(prove {one} "~>*" {one})', ['("One")']),
        (clock_page, "Clock", f'(prove {one} "=" {two})', []),
        (clock_page, "Clock", f'(prove {one} "=" {one})', ['("One")']),
        (facts, "Guards", f'(derive "rel" ({a} {b}))', ['(rel ("A") ("B"))']),
        (facts, "Guards", f'(derive "rel" ({b} {a}))', []),
    ]
    driver = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self (library fs))']
    targets = []
    for i, (page, theory, claim, _) in enumerate(cases):
        dest = work / f"claim-{i}.tcalc"
        dest.unlink(missing_ok=True)
        targets.append(dest)
        driver.append(f'!(case (gslt:compile-claim {json.dumps(str(page))} "{theory}" LNil {claim}) '
                      f'(((Compiled $n $m $t) (fs:write {json.dumps(str(dest))} $t)) ($other $other)))')
    output = run([binary, "--lang", "petta", "-e", "\n".join(driver)], 30)
    for (_, _, claim, want), path in zip(cases, targets):
        assert path.is_file(), (claim, output)
        forms = trees(path.read_text())
        assert all(t[0] in {"step", "native-binder", "transform", "goal", "focus", "walk",
                            "convert"} for t in forms), (claim, forms[-1])
        replies = trees(run([*command, path]))
        assert replies[-1][0] == "explored" and ["finished", "true"] in replies[-1], replies[-1]
        got = [atom[1] for kind, *atoms in replies if kind == "outcome"
               for atom in atoms if atom[0] == "answer"]
        assert got == [trees(s)[0] for s in want], (claim, got, want)
    print(f"{len(cases)} compiled requests checked through space outcomes")


def language_calls(command, file, program, truth):
    """Direct calls into a complete definition. No guest files or prelude are run here."""
    word = f'("Basic" ("Place" ("Word" ("{truth}"))))'
    finished = '("Void") ("Do" ("Done"))'
    cases = [
        ('truth ("tt") $a', '$a', word),
        (f'leaf {finished} $r', '$r', '("End")'),
        (f'leaf ("Void") ("Choose" {word} ("End") ("Fail")) $r', '$r', '("End")'),
        (f'goes {finished} $r', '$r', '("End")'),
        (f'runs {finished} $w $r $s', '($w $r $s)', '(("Void") ("End") ("Fail"))'),
    ]
    for call, template, expected in cases:
        question = f'(goal ({call}) (@ (answer {template})))'
        forms = execute(command, file, program, question)
        assert forms[-1][0] == "explored" and ["finished", "true"] in forms[-1], (call, forms[-1])
        assert ["cycle", "false"] in forms[-1]
        replies = [v[1] for kind, *atoms in forms if kind == "outcome"
                   for v in atoms if v[0] == "answer"]
        assert replies == trees(expected), (call, replies, expected)
    print(f"{len(cases)} direct calls agreed, including the empty program")


def load_declaration(binary, command, work, program, dialect):
    """Run a guest file in the empty world. The stored equation must
    retain both references to the same binder across the read and add."""
    page = work / f"echo-{dialect}.metta"
    page.write_text("(= (echo $x) $x)\n")
    forms = Writer({"="}).forms(atoms_of(binary, page, dialect=dialect.lower()))
    source = work / "load.tcalc"
    source.write_text(f'{program}\n(budget 2000000)\n'
                      f'(goal (runs ("Void") ("Do" {forms}) $w $r $s) (@ (answer ($w $r $s))))\n')
    output = run([*command, source], limit=75)
    assert "(finished true)" in output and "(shortcuts disagreed)" not in output
    rows = [trees(s)[0][1][1] for s in output.splitlines() if s.startswith("(outcome (answer ")]
    nil = '("Basic" ("Nil"))'
    eq = '("Basic" ("Place" ("Word" ("="))))'
    echo = """("Basic" ("Place" ("Word" ("'6563686f"))))"""
    call = f'("Cons" {echo} ("Cons" z {nil}))'
    entry = f'("Any" (z. ("One" ("Cons" {eq} ("Cons" {call} ("Cons" z {nil}))))))'
    expected = f'(("Holds" ("Void") ("Word" ("&self")) {entry}) ("End") ("Fail"))'
    assert list(map(alpha, rows)) == [alpha(trees(expected)[0])], (dialect, rows)
    print(f"{dialect} read and stored a source equation with shared variable occurrences")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--standalone", type=Path)
    args = parser.parse_args()
    binary, work = args.binary.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    command = [args.standalone.resolve(strict=True)] if args.standalone else [binary, "--lang", "tcalc"]
    admission(binary, command, work)
    focus_library(binary)
    first_answers(binary, command, work)
    negative_calls(binary, command, work)
    compiled_claims(binary, command, work)
    arithmetic_annotations(binary, command, work)
    allocation(binary, command, work)
    scoped_operands(binary, command, work)
    free_names(binary, command, work)
    for check, page, entry, count in [
        (scopes, "tests/tcalc/judgment_scopes.module", "JudgmentScopes", 34),
        (voting, "examples/Voting.module", "HonestVoting", 4),
        (secrets, "examples/Secrets.module", "SafeProtocol", 7),
        (lambdas, "tests/tcalc/modules/gslt/FullLambda.module", "FullLambda", 4),
        (exchange, "tests/tcalc/modules/gslt/PermutingRule.module", "Scope", 1),
        (clock, "tests/tcalc/modules/gslt/Clock.module", "Clock", 2),
        (vectors, "tests/tcalc/modules/gslt/Vectors.module", "Vectors", 1),
        (poll, "examples/IterPoll.module", "IterPoll", 4),
        (arithmetic, "langdef/definitions/ho/BinArithText.module", "ArithText", 190),
    ]:
        check(command, work / "run.tcalc", compile_module(binary, work, page, entry, count))
    compiler_entries(binary, work)
    for dialect, truth in [("PeTTa", "true"), ("HE", "True")]:
        page = ROOT / f"langdef/definitions/ho/{dialect}.module"
        program = compile_module(binary, work, page, "Language",
                                 destination=work / f"{dialect}.tcalc", limit=120)
        language_calls(command, work / "run.tcalc", program, truth)
        load_declaration(binary, command, work, program, dialect)


if __name__ == "__main__":
    main()
