"""One goal through every entry form of native Prolog.

Each goal runs as a command-line query, a ?- query in a source file, a
piped REPL query, a once/1 query, a directive and each kind of
initializer. Forms that ask for every answer must agree with each other.
Forms that ask for the first answer must agree with each other and with
the first answer of the others. The comparison covers answers in order,
effects, exceptions and the point where cleanup runs. Automatic answer
display is compared separately.

    python3 tests/prolog/entry.py CETTA [--swipl SWIPL]

With --swipl, SWI-Prolog independently checks the expected answers,
effects and outcomes.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PROGRAM = r"""
out(T) :- write('| '), writeq(T), nl.
pick(a). pick(b). pick(b).
parent(alice,bob). parent(alice,carol). parent(bob,dave).
ancestor(X,Y) :- parent(X,Y).
ancestor(X,Y) :- parent(X,Z), ancestor(Z,Y).
gen(X) :- pick(X), out(effect(X)).
p(X) :- pick(X), !.
q(X) :- pick(X), call(!).
r(X) :- once((pick(X), !)) ; X = z.
'z\0\b'(X) :- pick(X).
"""

# A query in a file asks for every answer in the iso profile. In SWI-Prolog it is a
# directive.
ALL = {"iso": ("query", "source_query", "repl"), "swi": ("query", "repl")}
FIRST = {"iso": ("once", "directive", "init"),
         "swi": ("once", "directive", "source_query", "init", "now", "after_load", "program", "main")}


class Case:
    def __init__(self, name, goal, all_lines, first_lines, all_outcome="true",
                 first_outcome=None, profiles=("iso", "swi")):
        self.name, self.goal = name, goal
        self.all_lines, self.first_lines = all_lines, first_lines
        self.all_outcome = all_outcome
        self.first_outcome = first_outcome or all_outcome
        self.profiles = profiles


A = lambda x: f"answer({x})"
CASES = [
    Case("ancestor", "ancestor(alice,X), out(answer(X))",
         [A("bob"), A("carol"), A("dave")], [A("bob")]),
    Case("sharing", "X = f(Y,Y), Y = ok, out(answer(X))", [A("f(ok,ok)")], [A("f(ok,ok)")]),
    Case("anonymous", "_ = a, _ = b, out(answer(ok))", [A("ok")], [A("ok")]),
    Case("open", "functor(T, f, 2), out(answer(T))", [A("f(_A,_B)")], [A("f(_A,_B)")]),
    Case("alias", "X = Y, Y = Z, Z = W, W = a, out(answer(X-Y-Z))", [A("a-a-a")], [A("a-a-a")]),
    Case("cycle", r"X = f(X,Y), Y = b, \+ acyclic_term(X), X = f(_,Z), out(answer(Z))",
         [A("b")], [A("b")]),
    Case("failure", "pick(c), out(answer(c))", [], [], "false"),
    Case("error", "atom_length(_, 3)", [], [], ("error", "instantiation_error")),
    Case("throw", "out(before), throw(ball)", ["before"], ["before"], ("throw", "ball")),
    Case("effects", "gen(X), out(answer(X))",
         ["effect(a)", A("a"), "effect(b)", A("b"), "effect(b)", A("b")],
         ["effect(a)", A("a")]),
    Case("once", "once(pick(X)), out(answer(X))", [A("a")], [A("a")]),
    Case("once_or", "(once(pick(X)) ; X = z), out(answer(X))", [A("a"), A("z")], [A("a")]),
    Case("clause_cut", "p(X), out(answer(X))", [A("a")], [A("a")]),
    Case("call_cut", "q(X), out(answer(X))", [A("a"), A("b"), A("b")], [A("a")]),
    Case("once_cut_alternative", "(once((pick(X), !)) ; X = z), out(answer(X))",
         [A("a"), A("z")], [A("a")]),
    Case("compiled_once", "r(X), out(answer(X))", [A("a"), A("z")], [A("a")]),
    # The text of the goal does not show what is called.
    Case("meta_once", "G = once(pick(X)), call(G), out(answer(X))", [A("a")], [A("a")]),
    Case("collect_once", "findall(X, (once(pick(X)) ; X = z), L), out(answer(L))",
         [A("[a,z]")], [A("[a,z]")]),
    Case("negation", r"pick(X), \+ X = a, out(answer(X))", [A("b"), A("b")], [A("b")]),
    Case("condition", "(pick(X) -> out(answer(X)) ; out(answer(none)))", [A("a")], [A("a")]),
    Case("unvisited_throw", "pick(X), (X == b -> throw(late) ; true), out(answer(X))",
         [A("a")], [A("a")], ("throw", "late"), "true"),
    Case("recovery", "catch(once((pick(X), X == b, throw(found(X)))), found(Y), true), "
         "out(answer(Y))", [A("b")], [A("b")]),
    Case("zero_byte", r"'z\0\b'(X), out(answer(X))", [A("a"), A("b"), A("b")], [A("a")]),
    Case("zero_byte_unknown", r"catch('n\0\b'(1), error(existence_error(procedure,N/1),_), true), "
         "atom_codes(N, L), out(answer(L))", [A("[110,0,98]")], [A("[110,0,98]")]),
    Case("halt", "pick(X), out(answer(X)), halt(3)", [A("a")], [A("a")], ("halt", 3)),
    Case("forall", "forall(pick(X), atom(X)), out(answer(ok))", [A("ok")], [A("ok")],
         profiles=("swi",)),
    Case("not", "not(pick(z)), out(answer(ok))", [A("ok")], [A("ok")], profiles=("swi",)),
    # ignore(G) is (call(G) -> true ; true): one answer, or success.
    Case("ignore", "ignore(pick(X)), out(answer(X))", [A("a")], [A("a")], profiles=("swi",)),
    Case("ignore_fail", "ignore(pick(z)), out(answer(none))", [A("none")], [A("none")],
         profiles=("swi",)),
    Case("ignore_cut", "(ignore((pick(X), !)) ; X = z), out(answer(X))", [A("a"), A("z")],
         [A("a")], profiles=("swi",)),
    Case("meta_ignore", "G = ignore(pick(X)), call(G), out(answer(X))", [A("a")], [A("a")],
         profiles=("swi",)),
    # The same after a change of the database.
    Case("ignore_effect", "assertz(seen), ignore(pick(X)), out(answer(X))", [A("a")], [A("a")],
         profiles=("swi",)),
    Case("ignore_fail_effect", "assertz(seen), ignore(pick(z)), out(answer(none))",
         [A("none")], [A("none")], profiles=("swi",)),
    Case("cleanup", "setup_call_cleanup(true, pick(X), out(cleanup(X))), out(answer(X))",
         [A("a"), A("b"), "cleanup(b)", A("b")], [A("a"), "cleanup(a)"], profiles=("swi",)),
    Case("cleanup_throw", "setup_call_cleanup(true, pick(X), throw(closed)), out(answer(X))",
         [A("a"), A("b")], [A("a")], ("throw", "closed"), profiles=("swi",)),
]

VARIABLE = re.compile(r"\b_[A-Za-z0-9_]*")


def rename(text):
    names = {}
    return VARIABLE.sub(lambda m: names.setdefault(m.group(0), f"_{chr(65 + len(names) % 26)}"
                                                    + ("" if len(names) < 26 else str(len(names)))),
                        text)


class Run:
    def __init__(self, cetta, profile, case, form, work):
        self.case, self.form, self.profile = case, form, profile
        goal = case.goal
        source = PROGRAM
        args = ["--lang", "prolog", "--profile", profile]
        stdin = ""
        if form == "query":
            args += ["--query", f"{goal}."]
        elif form == "once":
            args += ["--query", f"once(({goal}))."]
        elif form == "source_query":
            source += f"?- {goal}.\n"
        elif form == "repl":
            args += ["--repl"]
            # The prompt of SWI-Prolog asks after an answer whether to go on.
            stdin = f"{goal}, fail.\n" if profile == "swi" else f"{goal}.\n"
        elif form == "directive":
            source += f":- {goal}.\n"
        elif form == "init":
            source += f":- initialization(({goal})).\n"
        else:
            source += f":- initialization(({goal}), {form}).\n"
        path = work / f"{case.name}-{profile}-{form}.pl"
        path.write_text(source)
        self.result = self.execute(cetta, args, path, stdin)
    @staticmethod
    def execute(exe, args, path, stdin):
        env = dict(os.environ, PATH="")
        proc = subprocess.run([exe, *args, path], input=stdin, capture_output=True, text=True,
                              timeout=30, env=env)
        return proc.returncode, proc.stdout, proc.stderr

    def explicit(self):
        return [rename(line[2:]) for line in self.result[1].splitlines() if line.startswith("| ")]

    def display(self):
        return [rename(line) for line in self.result[1].splitlines() if not line.startswith("| ")]


def expected_status(form, outcome):
    if outcome == "true":
        return 0
    if outcome == "false":
        return 0 if form in ("directive", "source_query", "repl") else 1
    if outcome[0] == "halt":
        return outcome[1]
    return 0 if form == "repl" else 2


def check_outcome(run, outcome):
    status, _, err = run.result
    where = (run.case.name, run.profile, run.form, run.result)
    if status != expected_status(run.form, outcome):
        raise AssertionError(("status",) + where)
    if outcome in ("true",) or (outcome != "false" and outcome[0] == "halt"):
        if err:
            raise AssertionError(("diagnostic",) + where)
    elif outcome == "false":
        warned = run.form in ("directive", "source_query")
        said = (r"Warning: \S+:\d+:\nWarning:    Goal \(directive\) failed: user:.*\n" if run.profile == "swi"
                else r".*: warning: directive failed\n")
        if bool(re.fullmatch(said, err)) != warned:
            raise AssertionError(("failure diagnostic",) + where)
    else:
        kind, value = outcome
        term = f"uncaught({value})" if kind == "throw" else f"error({value},"
        if run.profile == "swi" and run.form not in ("query", "once"):
            # The loader and the prompt say what the error means.
            term = (f"Unknown message: {value}" if kind == "throw" else
                    "Arguments are not sufficiently instantiated")
        if not err.startswith("ERROR: ") or term not in err:
            raise AssertionError(("exception",) + where)


def check_case(cetta, case, profile, work):
    forms = list(ALL[profile] + FIRST[profile])
    if profile == "swi" and case.name == "zero_byte_unknown":
        forms.remove("repl")  # the prompt does not run a goal with an unknown name
    runs = {f: Run(cetta, profile, case, f, work) for f in forms}
    for form, run in runs.items():
        lines = case.all_lines if form in ALL[profile] else case.first_lines
        outcome = case.all_outcome if form in ALL[profile] else case.first_outcome
        if run.explicit() != lines:
            raise AssertionError(("answers and effects", case.name, profile, form, run.explicit(),
                                  lines, run.result))
        check_outcome(run, outcome)
    # Automatic display is a separate observation of the same answers.
    shown = {f: runs[f].display() for f in ALL[profile] if f != "repl" or profile != "swi"}
    if any(lines != shown["query"] for lines in shown.values()):
        raise AssertionError(("display", case.name, profile, shown))
    if case.first_outcome == "true":
        first = runs["once"].display()
        if not first or not shown["query"] or first[0] != shown["query"][0]:
            raise AssertionError(("first display", case.name, profile, first, shown["query"]))
    for form in FIRST[profile][1:]:
        if form in runs and runs[form].display():
            raise AssertionError(("a first-answer form displayed bindings", case.name, profile,
                                  form, runs[form].result))
    return len(runs)


def check_exact(cetta, work):
    """Answers of a startup goal are never displayed. Shared slots cover
    repeated and anonymous variables in copied goals, and an initializer
    never inherits the names of a preceding command-line query."""
    checks = [
        ("swi", ":- initialization((X=f(Y,Y),Y=ok,write(X)),main).", [], "f(ok,ok)"),
        ("iso", ":- initialization((X=f(Y,Y),Y=ok,write(X))).", [], "f(ok,ok)"),
        ("swi", ":- initialization((_=a,_=b,write(ok)),main).", [], "ok"),
        ("iso", ":- initialization((_=a,_=b,write(ok))).", [], "ok"),
        ("iso", ":- X = Y, Y = Z, Z = a, write(X-Y-Z).", [], "a-a-a"),
        ("swi", ":- initialization((T=g(A,B,A),A=1,B=2,write(T)),main).",
         ["--query", "X = shown, Y = shown."], "X = shown, Y = shown ;\nfalse.\ng(1,2,1)"),
    ]
    for profile, source, args, stdout in checks:
        path = work / "exact.pl"
        path.write_text(source + "\n")
        proc = subprocess.run([cetta, "--lang", "prolog", "--profile", profile, *args, path],
                              capture_output=True, text=True, timeout=30,
                              env=dict(os.environ, PATH=""))
        if (proc.returncode, proc.stdout, proc.stderr) != (0, stdout, ""):
            raise AssertionError((source, args, proc.returncode, proc.stdout, proc.stderr))
    return len(checks)


# Goals that cannot be called, with their errors. No part of a goal runs
# when another part of it is no goal.
NOT_CALLABLE = [
    ("3", "type_error(callable,3)"),
    ("_", "instantiation_error"),
    ("(write(ran), 3)", "type_error(callable,','(write(ran),3))"),
    ("(fail, 3)", "type_error(callable,','(fail,3))"),
    ("(write(ran) ; 3)", "type_error(callable,;(write(ran),3))"),
    ("(3 -> true ; true)", "type_error(callable,;(->(3,true),true))"),
]


def check_entry_errors(cetta, work):
    """A goal that cannot be called raises the same error, with the same
    context, whether it is a query, a directive or an initializer. A
    built-in that ran before it is no part of that context."""
    checks = 0
    for profile in ("iso", "swi"):
        for goal, error in NOT_CALLABLE:
            forms = {"query": (["--query", f"{goal}."], ""),
                     "directive": ([], f":- {goal}.\n"),
                     "init": ([], f":- initialization({goal}).\n")}
            if profile == "swi":
                forms["main"] = ([], f":- initialization({goal},main).\n")
            seen = {}
            for form, (args, source) in forms.items():
                for before in ("", ":- atom_length(abc, _).\n"):
                    path = work / "entry-error.pl"
                    path.write_text(before + source)
                    proc = subprocess.run([cetta, "--lang", "prolog", "--profile", profile, *args,
                                           path], stdin=subprocess.DEVNULL, capture_output=True,
                                          text=True, timeout=30, env=dict(os.environ, PATH=""))
                    message = rename(proc.stderr[proc.stderr.find("ERROR: "):])
                    seen[form, before] = (proc.returncode, proc.stdout, message)
            # In the SWI profile the loader says what the error means.
            means = ("Arguments are not sufficiently instantiated" if error == "instantiation_error"
                     else "Type error: `callable' expected, found `")
            for (form, _), (status, output, message) in seen.items():
                said = (means in message if profile == "swi" and form != "query" else
                        message == seen["query", ""][2] and message.startswith(f"ERROR: error({error},"))
                if status != 2 or output or not said:
                    raise AssertionError(("entry error", profile, goal, form, seen))
            checks += 1
    return checks


# The same goals as structured calls from MeTTa, through prolog:query and
# prolog:begin. A MeTTa comment starts with a semicolon, so the outer
# alternatives are second clauses. The answers equal those of the text
# forms above: ancestor, once, once_or, once_cut_alternative, failure,
# error and effects.
METTA = r"""
!(import! &self lib_prolog)
!(let* (($db (prolog:open))
        ($c1 (prolog:assertz $db (quote (pick a))))
        ($c2 (prolog:assertz $db (quote (pick b))))
        ($c3 (prolog:assertz $db (quote (pick b))))
        ($p1 (prolog:assertz $db (quote (parent alice bob))))
        ($p2 (prolog:assertz $db (quote (parent alice carol))))
        ($p3 (prolog:assertz $db (quote (parent bob dave))))
        ($r1 (prolog:assertz $db (quote (:- (ancestor $x $y) (parent $x $y)))))
        ($r2 (prolog:assertz $db (quote (:- (ancestor $x $y) (, (parent $x $z) (ancestor $z $y))))))
        ($g1 (prolog:assertz $db (quote (:- (gen $x) (, (pick $x) (assertz (row $x)))))))
        ($o1 (prolog:assertz $db (quote (:- (alt $x) (once (pick $x))))))
        ($o2 (prolog:assertz $db (quote (alt z))))
        ($o3 (prolog:assertz $db (quote (:- (cut $x) (once (, (pick $x) !))))))
        ($o4 (prolog:assertz $db (quote (cut z))))
        ($all (prolog:query $db (quote (ancestor alice $a)) (quote $a)))
        ($first (prolog:query $db (quote (once (ancestor alice $b))) (quote $b)))
        ($alt (prolog:query $db (quote (alt $c)) (quote $c)))
        ($cut (prolog:query $db (quote (cut $d)) (quote $d)))
        ($none (prolog:query $db (quote (pick c)) (quote yes)))
        ($error (prolog:query $db (quote (atom_length $e 3)) (quote $e)))
        ($effect (prolog:query $db (quote (once (gen $f))) (quote $f)))
        ($rows (prolog:query $db (quote (row $g)) (quote $g)))
        ($begin (prolog:begin $db (quote (once (ancestor alice $h))) (quote $h)))
        ($s1 (prolog:next $db 0))
        ($s2 (prolog:next $db 100))
        ($s3 (prolog:next $db 100))
        ($closed (prolog:close $db)))
   (entry $all $first $alt $cut $none $error $effect $rows $s1 $s2 $s3))
"""
METTA_ANSWERS = ("(entry (bob carol dave) (bob) (a z) (a z) () "
                 "(prolog:raised (error instantiation_error (/ atom_length 2))) (a) (a) "
                 "prolog:pending (prolog:answer bob) prolog:done)")


def check_metta(cetta, work):
    """prolog:query and prolog:begin from HE and both PeTTa execution paths
    give the answers of the text forms."""
    path = work / "entry.metta"
    path.write_text(METTA)
    runs = 0
    for language, machine in (("he", None), ("petta", "1"), ("petta", "0")):
        env = dict(os.environ, PATH="")
        if machine:
            env["CETTA_PETTA_SEARCH_MACHINE"] = machine
        proc = subprocess.run([cetta, "--lang", language, path], capture_output=True,
                              text=True, timeout=60, env=env)
        expected = ["[()]", f"[{METTA_ANSWERS}]"] if language == "he" else \
            ["true", METTA_ANSWERS]
        if proc.returncode or proc.stderr or proc.stdout.splitlines() != expected:
            raise AssertionError(("metta", language, machine, proc.returncode, proc.stdout,
                                  proc.stderr))
        runs += 1
    return runs


ORDER_MAIN = """w(X) :- write(X), nl.
:- w(directive).
:- initialization(w(init)).
:- initialization(w(now), now).
:- ensure_loaded(worker).
:- initialization(w(after), after_load).
:- initialization(w(program), program).
:- initialization(w(main1), main).
:- initialization(w(main2), main).
:- w(directive2).
"""
ORDER_ISO = """w(X) :- write(X), nl.
:- w(directive).
:- initialization(w(init)).
:- ensure_loaded(worker).
:- w(directive2).
"""
ORDER_WORKER = """pick(a). pick(b).
:- w(worker_directive).
:- initialization((once(pick(X)), w(worker(X)))).
"""
# An initializer that loads a unit runs that unit's initializers on its own
# continuation and then continues itself.
NESTED_MAIN = """w(X) :- write(X), nl.
:- initialization((w(outer_start), ensure_loaded(nested_worker), w(outer_end))).
:- initialization(w(second_init)).
:- w(directive).
"""
NESTED_WORKER = """pick(a). pick(b).
:- w(worker_directive).
:- initialization((once(pick(X)), w(worker(X)))).
:- initialization(w(worker_init2)).
"""
# Reader settings made by a directive apply to the very next sentence.
READER = """w(X) :- write(X), nl.
:- op(700, xfx, ===>).
r(a ===> b).
:- set_prolog_flag(double_quotes, codes).
s("ab").
show :- r(X), s(S), w(X-S).
"""
READER_NOW = READER.replace(":- op(700, xfx, ===>).", ":- initialization(op(700, xfx, ===>), now).") \
    .replace(":- set_prolog_flag(double_quotes, codes).",
             ":- initialization(set_prolog_flag(double_quotes, codes), now).")
# An initializer runs after the text is read, too late for the next sentence.
READER_LATE = """:- initialization(op(700, xfx, ===>)).
r(a ===> b).
"""
# A running goal loads a unit; the unit's directive and initializer run when
# it is loaded, and the goal continues afterwards.
PURE_MAIN = """:- initialization(main).
main :- write(main_start), nl, ensure_loaded(pure_unit), write(main_end), nl.
"""
PURE_UNIT = """app([],L,L).
app([H|T],L,[H|R]) :- app(T,L,R).
nrev([],[]).
nrev([H|T],R) :- nrev(T,RT), app(RT,[H],R).
nl_(N,N,[N]) :- !.
nl_(I,N,[I|T]) :- I1 is I+1, nl_(I1,N,T).
work :- nl_(1,30,L), nrev(L,[F|_]), write(unit_init(F)), nl.
:- initialization(work).
:- work.
"""
QUERY_UNIT = """pick(a). pick(b).
:- w(unit_directive).
:- initialization((once(pick(X)), w(unit_init(X)))).
"""
# A loaded unit whose goals read a dynamic predicate.
DYNAMIC_MAIN = PURE_MAIN.replace("pure_unit", "dynamic_unit")
DYNAMIC_UNIT = """:- dynamic(count/1).
count(3).
:- count(N), write(count(N)), nl.
:- initialization((count(M), write(init(M)), nl)).
"""
# A loaded unit with a goal on a static predicate followed by one reading a
# dynamic predicate.
MIXED_MAIN = PURE_MAIN.replace("pure_unit", "mixed_unit")
MIXED_UNIT = """q(1).
:- q(X), write(e(X)), nl.
:- dynamic(c/1).
c(1).
:- c(X), write(c(X)), nl.
"""
# Consecutive initializers: the first binds two variables of its own, the
# next has none and inherits nothing.
INVENTORY = """w(X) :- write(X), nl.
:- initialization((X = f(Y), Y = 1, w(X))).
:- initialization(op(200, xfy, ^^)).
"""
# Calling a predicate that an autoload declaration provides loads its unit
# runs the unit's initializer, then calls.
LAZY_UNIT = """:- module(lazy_unit, [pick/1]).
:- initialization((write(loaded), nl)).
pick(a). pick(b).
"""
# Program, profiles, the command-line goal and the expected lines.
ORDER = [
    ("order", {"order.pl": ORDER_MAIN, "worker.pl": ORDER_WORKER}, ("swi",), "w(query)",
     ["directive", "now", "worker_directive", "worker(a)", "directive2", "init", "after",
      "query", "program", "main2"]),
    ("order", {"order.pl": ORDER_ISO, "worker.pl": ORDER_WORKER}, ("iso",), "w(query)",
     ["directive", "worker_directive", "worker(a)", "directive2", "init", "query"]),
    ("nested", {"nested.pl": NESTED_MAIN, "nested_worker.pl": NESTED_WORKER}, ("swi",), "w(query)",
     ["directive", "outer_start", "worker_directive", "worker(a)", "worker_init2", "outer_end",
      "second_init", "query"]),
    ("nested_pure", {"pure.pl": PURE_MAIN, "pure_unit.pl": PURE_UNIT}, ("swi",), "true",
     ["main_start", "unit_init(30)", "unit_init(30)", "main_end"]),
    ("nested_query", {"nested_query.pl": "w(X) :- write(X), nl.\n", "query_unit.pl": QUERY_UNIT},
     ("swi",), "ensure_loaded(query_unit), w(after)", ["unit_directive", "unit_init(a)", "after"]),
    ("nested_autoload", {"lazy.pl": ":- autoload(lazy_unit, [pick/1]).\n"
                                    "show :- findall(X, pick(X), L), write(L), nl.\n",
                         "lazy_unit.pl": LAZY_UNIT},
     ("swi",), "show", ["loaded", "[a,b]"]),
    ("nested_dynamic", {"dynamic.pl": DYNAMIC_MAIN, "dynamic_unit.pl": DYNAMIC_UNIT}, ("swi",),
     "true", ["main_start", "count(3)", "init(3)", "main_end"]),
    ("nested_mixed", {"mixed.pl": MIXED_MAIN, "mixed_unit.pl": MIXED_UNIT}, ("swi",), "true",
     ["main_start", "e(1)", "c(1)", "main_end"]),
    ("inventory", {"inventory.pl": INVENTORY}, ("iso", "swi"), "true", ["f(1)"]),
    ("reader", {"reader.pl": READER}, ("iso", "swi"), "show", ["(a===>b)-[97,98]"]),
    ("reader_now", {"reader_now.pl": READER_NOW}, ("swi",), "show", ["(a===>b)-[97,98]"]),
]


def run_order(exe, profile, files, goal, work):
    main = work / next(iter(files))
    return subprocess.run([exe, "--lang", "prolog", "--profile", profile, "--query",
                           goal + ".", main], cwd=work, stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=30, env=dict(os.environ, PATH=""))


def check_order(cetta, swipl, work):
    """A directive and initialization(G,now) run as they are read, so their
    reader settings apply to the next sentence. A loaded unit runs its own
    initializers when it is loaded, and an initializer that loads one
    continues afterwards. The other initializers follow the text in source
    order, then the command-line goal, the program initializers and the
    last main initializer."""
    checks = 0
    for name, files, profiles, goal, expected in ORDER:
        for file, text in files.items():
            (work / file).write_text(text)
        main = work / next(iter(files))
        if swipl:
            if "swi" in profiles:
                proc = subprocess.run([swipl, "-q", "-f", "none", "-g", goal, "-t", "halt", main],
                                      cwd=work,
                                      stdin=subprocess.DEVNULL, capture_output=True, text=True,
                                      timeout=30)
                if proc.returncode or proc.stderr or proc.stdout.splitlines() != expected:
                    raise AssertionError(("swipl order", name, proc.returncode, proc.stdout,
                                          proc.stderr))
                checks += 1
            continue
        for profile in profiles:
            proc = run_order(cetta, profile, files, goal, work)
            lines = [l for l in proc.stdout.splitlines() if l not in ("true ;", "false.")]
            if proc.returncode or proc.stderr or lines != expected:
                raise AssertionError(("order", name, profile, proc.returncode, proc.stdout,
                                      proc.stderr))
            checks += 1
    (work / "late.pl").write_text(READER_LATE)
    if swipl:
        proc = subprocess.run([swipl, "-q", "-f", "none", "-g", "true", work / "late.pl"],
                              cwd=work, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                              timeout=30)
        if "late.pl:2:5: Syntax error" not in proc.stderr:
            raise AssertionError(("swipl late reader setting", proc.returncode, proc.stderr))
        return checks + 1
    for profile in ("iso", "swi"):
        proc = run_order(cetta, profile, {"late.pl": READER_LATE}, "true", work)
        said = "Syntax error" if profile == "swi" else "ERROR: error(syntax_error("
        if proc.returncode != 2 or f"late.pl:2:5: {said}" not in proc.stderr:
            raise AssertionError(("late reader setting", profile, proc.returncode, proc.stderr))
        checks += 1
    return checks


# A load that fails inside a running goal raises an ordinary exception of
# the loading goal. ISO/IEC 13211-1 makes ensure_loaded/1 a
# directive (7.4.2) and has no ignore/1, so as goals in the ISO profiles
# both are unknown procedures, an existence error (7.7.7, 7.11.2.4).
LOADING = "w(X) :- write(X), nl.\nl :- ensure_loaded(unit).\n"
LOADING_CHECKS = [
    ("swi", "catch(ensure_loaded(nosuch), error(E,_), w(caught(E))), w(after)",
     ["caught(existence_error(source_sink,nosuch))", "after"]),
    ("swi", "catch(l, error(E,_), w(caught(E))), w(after)",
     ["caught(existence_error(source_sink,unit))", "after"]),
] + [(profile, "catch((true, ensure_loaded(unit)), error(existence_error(procedure,P),_), w(P)),"
      " catch(ignore(fail), error(existence_error(procedure,Q),_), w(Q)),"
      " catch(l, error(existence_error(procedure,R),_), w(R))",
      ["ensure_loaded/1", "ignore/1", "ensure_loaded/1"]) for profile in ("iso", "iso-strict")]


def check_loading(cetta, swipl, work):
    """A load error is caught by the handler of the goal that loads. The ISO
    profiles load no unit from a running goal and have no ignore/1."""
    path = work / "loading.pl"
    path.write_text(LOADING)
    checks = 0
    for profile, goal, lines in LOADING_CHECKS:
        if swipl:
            if profile != "swi":
                continue
            proc = subprocess.run([swipl, "-q", "-f", "none", "-s", path, "-g", goal, "-t", "halt"],
                                  cwd=work, stdin=subprocess.DEVNULL, capture_output=True,
                                  text=True, timeout=30)
            if proc.returncode or proc.stdout.splitlines() != lines:
                raise AssertionError(("swipl loading", goal, proc.returncode, proc.stdout,
                                      proc.stderr))
            checks += 1
            continue
        proc = subprocess.run([cetta, "--lang", "prolog", "--profile", profile, "--query",
                               goal + ".", path], cwd=work, stdin=subprocess.DEVNULL,
                              capture_output=True, text=True, timeout=30,
                              env=dict(os.environ, PATH=""))
        # The query's answer display follows the written lines.
        got = [l for l in proc.stdout.splitlines() if " = " not in l and l != "false."]
        if proc.returncode or proc.stderr or got != lines:
            raise AssertionError(("loading", profile, goal, proc.returncode, proc.stdout,
                                  proc.stderr))
        checks += 1
    return checks


def swi_check(swipl, case, profile, work):
    """SWI-Prolog 10 produces the expected answers, effects and outcomes."""
    path = work / f"swi-{case.name}.pl"
    # SWI-Prolog 10 unwinds halt/1 through catch/3 as unwind(halt(S)). Let it
    # continue, so the comparison observes answers, effects and the status.
    path.write_text(PROGRAM + "report(E) :- E = unwind(_), !, throw(E).\n"
                    "report(E) :- (E = error(F,_) -> out(error(F)) ; out(thrown(E))).\n")
    results = []
    for mode, goal in (("all", f"catch((({case.goal}), fail ; true), E, report(E))"),
                       ("first", f"catch((once(({case.goal})) -> true ; out(failed)), E, report(E))")):
        proc = subprocess.run([swipl, "-q", "-f", "none", "-s", path, "-g", goal, "-t", "halt"],
                              stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
        lines = [rename(l[2:]) for l in proc.stdout.splitlines() if l.startswith("| ")]
        expected = list(case.all_lines if mode == "all" else case.first_lines)
        outcome = case.all_outcome if mode == "all" else case.first_outcome
        status = 0
        if outcome == "false" and mode == "first":
            expected.append("failed")
        elif outcome not in ("true", "false"):
            kind, value = outcome
            if kind == "halt":
                status = value
            else:
                expected.append(f"error({value})" if kind == "error" else f"thrown({value})")
        if (proc.returncode, lines) != (status, expected):
            raise AssertionError(("swipl", case.name, mode, proc.returncode, lines, expected,
                                  proc.stderr))
        results.append(mode)
    return len(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--swipl")
    args = parser.parse_args()
    cetta = args.cetta.resolve()
    runs = cases = exact = oracle = 0
    with tempfile.TemporaryDirectory() as root:
        work = Path(root)
        if args.swipl:
            for case in CASES:
                oracle += swi_check(args.swipl, case, "swi", work)
            order = check_order(None, args.swipl, work)
            loading = check_loading(None, args.swipl, work)
            print(f"PASS: SWI-Prolog agrees with {oracle} expected answer sequences of "
                  f"{len(CASES)} entry cases, {order} startup orders and {loading} load errors")
            return
        for case in CASES:
            for profile in case.profiles:
                runs += check_case(cetta, case, profile, work)
                cases += 1
        exact = check_exact(cetta, work)
        errors = check_entry_errors(cetta, work)
        metta = check_metta(cetta, work)
        order = check_order(cetta, None, work)
        loading = check_loading(cetta, None, work)
    print(f"PASS: {cases} goals through {runs} entry forms agree, {exact} startup goals, "
          f"{errors} entry errors, {metta} MeTTa structured runs, {order} startup orders, "
          f"{loading} loading goals")


if __name__ == "__main__":
    main()
