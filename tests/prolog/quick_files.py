#!/usr/bin/env python3
"""Quick load files: what qcompile/1,2 puts into them, and when they are used.

    python3 tests/prolog/quick_files.py CETTA [--swipl SWIPL]

Each step is a process of its own in one directory, and prints what is listed here. With
--swipl the same steps run on SWI-Prolog. Only what it does with files that are broken is
left out then: it aborts on one that is cut off.
"""
import argparse
import os
import subprocess
import sys
import tempfile

TEXTS = {
    "a.pl": "v(1).\n:- writeln(loading_a).\n",
    "c.pl": """:- module(c, []).
:- source_location(F, L), file_base_name(F, B), writeln(B:L).
:- prolog_load_context(module, S), writeln(S).
:- compiling -> writeln(compiling) ; writeln(loading).
:- initialization((compiling -> writeln(early) ; writeln(late))).
term_expansion(x, [y(1), y(2), (:- writeln(from_expansion))]).
goal_expansion(gx(X), X = expanded).
x.
s(X) :- gx(X).
:- set_prolog_flag(double_quotes, atom).
q("abc", 1r3, "é\\n", 0'a, 123456789012345678901234567890).
:- dynamic h/1.
h(1).
:- if(fail).
no.
:- elif(true).
yes.
:- endif.
gg --> [a], !, {true}, gg.
gg --> [].
:- table f/1.
f(1).
""",
    "n.pl": """:- [n1].
:- load_files(n2, [qcompile(part)]).
:- load_files(n3, []).
:- ensure_loaded(n4).
:- include(n5).
:- [n6, n7].
:- use_module(n8).
n0(0).
""",
    "n8.pl": ":- module(n8, [n8/1]).\n:- use_module(library(lists)).\nn8(X) :- member(X, [8]).\n",
    "e.pl": "e1(1).\ne2(.\ne3(3).\n:- fail.\n:- atom_length(_, _).\ne4(4).\n",
    "g.pl": "g(1).\n:- throw(stop).\ng(2).\n",
    "o.pl": "o(1).\n",
    "w.pl": "w(1).\n:- initialization((w(X), writeln(X), halt(7)), main).\n",
}
TEXTS.update({f"n{i}.pl": f"n{i}({i}).\n:- writeln(n{i}).\n" for i in range(1, 8)})
SHOWS = "v(X),source_file(v(_),F),file_base_name(F,B),writeln(X-B)"
WHICH = ("[n],forall(between(0,8,I),(atom_concat(n,I,N),G=..[N,_],(catch(G,_,fail)->write(I);write(-)))),nl")
PARTS = [f"n{i}.pl" for i in range(1, 9)]


def changed(name, text):
    """The text is another one and younger."""
    def step(where):
        path = os.path.join(where, name)
        before = os.stat(path).st_mtime
        with open(path, "w", encoding="utf8") as file:
            file.write(text)
        os.utime(path, (before + 2, before + 2))
    return step


def moved(names, to):
    def step(where):
        for name in names:
            new = os.path.join(where, to, os.path.basename(name))
            os.makedirs(os.path.dirname(new), exist_ok=True)
            os.replace(os.path.join(where, name), new)
    return step


def without(name):
    return lambda where: os.remove(os.path.join(where, name))


STEPS = [
    ("the text is loaded while its file is made", "qcompile(a),exists_file('a.qlf')", "loading_a\n"),
    changed("a.pl", "v(2).\n:- writeln(loading_a2).\n"),
    ("a changed text is compiled again", f"[a],{SHOWS}", "loading_a2\n2-a.pl\n"),
    ("the text itself", f"['a.pl'],{SHOWS}", "loading_a2\n2-a.pl\n"),
    ("the file itself", f"['a.qlf'],{SHOWS}", "loading_a2\n2-a.pl\n"),
    moved(["a.pl"], "away"),
    ("the text is not needed", f"[a],{SHOWS}", "loading_a2\n2-a.pl\n"),
    ("a path and the format", f"load_files('a.qlf',[format(qlf)]),{SHOWS}", "loading_a2\n2-a.pl\n"),
    moved(["away/a.pl"], "."),
    ("what a sentence sees while the file is made", "qcompile(c)",
     "c.pl:2\nc\ncompiling\nfrom_expansion\nlate\n"),
    ("and while it is loaded", "[c]", "c.pl:2\nc\nloading\nfrom_expansion\nlate\n"),
    ("terms of all kinds", "[c],c:q(A,B,C,D,E),print([A,B,C,D,E]),nl",
     "c.pl:2\nc\nloading\nfrom_expansion\nlate\n[abc,1r3,'é\\n',97,123456789012345678901234567890]\n"),
    ("clauses, lines, properties and grammars",
     "with_output_to(string(_),[c]),forall(clause(c:y(Y),true,R),(clause_property(R,line_count(L)),writeln(Y-L))),"
     "c:s(Z),writeln(Z),(predicate_property(c:h(_),dynamic)->writeln(dynamic);true),"
     "(predicate_property(c:f(_),tabled)->writeln(tabled);true),(c:yes->writeln(yes);true),"
     "(catch(c:no,_,fail)->writeln(no);true),(phrase(c:gg,[a,a])->writeln(gg);true)",
     "1-8\n2-8\nexpanded\ndynamic\ntabled\nyes\ngg\n"),
    ("the files that a text asks for", "qcompile(n)", "n1\nn2\nn3\nn4\nn5\nn6\nn7\n"),
    ("all of them are there", WHICH, "n1\nn2\nn3\nn4\nn5\nn6\nn7\n012345678\n"),
    moved(PARTS, "away"),
    ("those that are part of the file", WHICH, "n1\nn2\nn5\nn6\nn7\n012--567-\n"),
    moved(["away/" + part for part in PARTS], "."),
    ("all that is no library goes in", "qcompile(n,[include(user)])", "n1\nn2\nn3\nn4\nn5\nn6\nn7\n"),
    moved(PARTS, "away"),
    ("a program in one file", WHICH, "n1\nn2\nn3\nn4\nn5\nn6\nn7\n012345678\n"),
    moved(["away/" + part for part in PARTS], "."),
    changed("n2.pl", "n2(22).\n"),
    ("a part that has changed", "with_output_to(string(_),[n]),n2(X),writeln(X)", "22\n"),
    without("a.qlf"),
    ("made when the text is loaded", "load_files(a,[qcompile(auto)]),exists_file('a.qlf')", "loading_a2\n"),
    without("a.qlf"),
    ("a small text is not worth it", "load_files(a,[qcompile(large)]),\\+exists_file('a.qlf')", "loading_a2\n"),
    ("no such text", "catch(qcompile(nofile),error(E,_),(print(E),nl))", "existence_error(source_sink,nofile)\n"),
    ("a text with mistakes", "qcompile(e)", None),
    ("the rest of it", "[e],forall(member(G,[e1(_),e2(_),e3(_),e4(_)]),(catch(G,_,fail)->writeln(G);true))",
     "e1(1)\ne3(3)\ne4(4)\n"),
    ("a text that is given up", "catch(qcompile(g),stop,true),\\+exists_file('g.qlf'),writeln(none)", "none\n"),
]
FOREIGN = b"SWI-Prolog .qlf file\nof another system"


def foreign(where):
    with open(os.path.join(where, "o.qlf"), "wb") as file:
        file.write(FOREIGN)


OWN = [
    foreign,
    ("a file of another system stays as it is", "[o],o(X),writeln(X)", "1\n"),
    ("also if its text has changed", "['o.qlf'],load_files(o,[qcompile(auto)]),o(X),writeln(X)", "1\n"),
    ("the flag source prefers the text", "set_prolog_flag(source,true),qcompile(a),[a],v(X),writeln(X)",
     "loading_a2\nloading_a2\n2\n"),
]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cetta")
    parser.add_argument("--swipl")
    args = parser.parse_args()
    cetta, wrong, count = os.path.abspath(args.cetta), 0, 0
    with tempfile.TemporaryDirectory() as where:
        for name, text in TEXTS.items():
            with open(os.path.join(where, name), "w", encoding="utf8") as file:
                file.write(text)

        def run(goal):
            if args.swipl:
                command = [args.swipl, "-q", "-f", "none", "-g", goal, "-t", "halt"]
            else:
                with open(os.path.join(where, "run_goal.pl"), "w", encoding="utf8") as file:
                    file.write(f":- initialization((({goal})->halt;halt(1))).\n")
                command = [cetta, "--lang", "prolog", "--profile", "swi", "run_goal.pl"]
            done = subprocess.run(command, cwd=where, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, timeout=60)
            return done.stdout.decode()

        for step in STEPS + ([] if args.swipl else OWN):
            if callable(step):
                step(where)
                continue
            name, goal, want = step
            count += 1
            got = run(goal)
            if want is not None and got != want:
                print(f"FAIL: {name}: expected {want!r}, got {got!r}")
                wrong += 1
        if not args.swipl:
            with open(os.path.join(where, "o.qlf"), "rb") as file:
                if file.read() != FOREIGN:
                    print("FAIL: a file of another system was overwritten")
                    wrong += 1
            # The file is the program itself.
            run("qcompile(w),halt")
            os.remove(os.path.join(where, "w.pl"))
            done = subprocess.run([cetta, "--lang", "prolog", "--profile", "swi", "w.qlf"], cwd=where,
                                  stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            count += 1
            if (done.stdout, done.returncode) != (b"1\n", 7):
                print(f"FAIL: a quick load file as the program: {done.stdout!r}, {done.returncode}")
                wrong += 1
            os.remove(os.path.join(where, "a.pl"))
            count += 1
            got = run("catch(['a.pl'],error(E,_),true),print(E),nl")
            if got != "existence_error(source_sink,'a.pl')\n":
                print(f"FAIL: a text that is not there: {got!r}")
                wrong += 1
            with open(os.path.join(where, "a.qlf"), "rb") as file:
                whole = file.read()
            for n in [0, 10, 40, len(whole) // 2, len(whole) - 3]:
                with open(os.path.join(where, "a.qlf"), "wb") as file:
                    file.write(whole[:n])
                count += 1
                got = run("catch([a],error(E,_),(E=syntax_error(_)->writeln(refused);print(E),nl))")
                if not got.endswith("refused\n"):
                    print(f"FAIL: a file of which {n} bytes are there: got {got!r}")
                    wrong += 1
        left = sorted(name for name in os.listdir(where) if ".qlf." in name)
        if left:
            print(f"FAIL: files that were never finished: {left}")
            wrong += 1
    if wrong:
        sys.exit(1)
    print(f"PASS: {count} steps with quick load files" + (", as in SWI-Prolog" if args.swipl else ""))


if __name__ == "__main__":
    main()
