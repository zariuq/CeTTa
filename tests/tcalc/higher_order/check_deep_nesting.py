#!/usr/bin/env python3
"""Terms that nest deep are read, compared, computed with and printed; a program that is wrong at such a depth is
refused at its place.  A variable and a premise nest only as deep as docs/tcalc.md says."""

import subprocess
import sys
import tempfile
from pathlib import Path

PAGE = """(budget 100000000)
(step one)
(native-binder lam)
(result-sort "Nat" "Sort")
(result-sort "Fun" "Sort")
(result-sort "Prop" "Sort")
(result-sort Arrow "Sort")
(congruence Arrow 0 "Sort")
(congruence Arrow 1 "Sort")
(result-sort "zero" "Nat")
(result-sort "one" "Nat")
(result-sort "true" "Prop")
(result-sort "suc" "Nat")
(congruence "suc" 0 "Nat")
(telescope "fun" (Pi (Arrow ("Nat") ("Nat")) (f. (result ("Fun")))))
(mode same (in 0 1) (out) (sorts "Nat" "Nat"))
(family same same)
(mode copy (in 0) (out 1) (sorts "Nat" "Nat"))
(mode copyfun (in 0) (out 1) (sorts "Fun" "Fun"))
(mode less (in 0) (out 1) (sorts "Nat" "Nat"))
(infer same (($n ("Nat"))) --- (same $n $n))
(infer copy (($n ("Nat"))) --- (copy $n $n))
(infer copyfun (($f ("Fun"))) --- (copyfun $f $f))
(infer less (($n ("Nat"))) --- (less ("suc" $n) $n))
"""


def term(levels, inner='("zero")'):
    return '("suc" ' * levels + inner + ")" * levels


def nested(levels, left, inner, right=")"):
    return left * levels + inner + right * levels


def run(cetta, program, status, *expected, store=()):
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "program.tcalc"
        source.write_text(program)
        done = subprocess.run([cetta, "--lang", "tcalc", *store, str(source)], capture_output=True, text=True)
    said = done.stdout + done.stderr
    missing = [text for text in expected if text not in said]
    if done.returncode != status or missing:
        shown = [text if len(text) < 200 else text[:80] + " ... " + text[-80:] for text in missing]
        raise SystemExit(f"FAIL: {program[len(PAGE):][:90]!r} ... : status {done.returncode}, expected {status}; "
                         f"not in the answer: {shown}; its end: {said[-200:]!r}")


def right(cetta, levels):
    deep = term(levels)
    run(cetta, PAGE + f"(query (same {deep} {deep}))\n", 0, "(queried same answered)")
    run(cetta, PAGE + f"(query copy {deep})\n", 0, deep, "(queried copy answered)")
    run(cetta, PAGE + f'(query less ("suc" {deep}))\n', 0, deep, "(queried less answered)")
    # the name of a binder may be written as an index: the term is the same
    run(cetta, PAGE + f'(query copyfun ("fun" (x. {term(levels, "x")})))\n', 0,
        '("fun" (lam ' + term(levels, "^0") + "))" if levels > 5000 else '("fun" (x. ' + term(levels, "x") + "))",
        "(queried copyfun answered)")
    run(cetta, PAGE + f"(derive-sequent (context (binding @0 (\"Nat\")) (given (same {term(levels, '@0')} (\"one\")))) "
        f"(same {term(levels, '@0')} (\"one\")))\n", 0, "(queried same answered)")
    # atoms of the store: beside a question, published by a command, and found by a part that is known
    run(cetta, PAGE + f"(seen {deep})\n(infer seen (($n (\"Nat\")) ($m (\"Nat\"))) (read (seen $n)) --- (same $n $m))\n"
        f"(query (same {deep} (\"one\")))\n", 0, "(queried same answered)")
    run(cetta, PAGE + "(admit Put (read (put $x)) (same $x $x) --- (seen $x))\n"
        f"(fire put {deep})\n(fire put (\"one\"))\n", 0, f"(published (seen {deep}))", "(published (seen (\"one\")))")
    for store in ((), ("--space-engine", "native")):
        run(cetta, f"(step one)\n(go {deep} here)\n(want {deep})\n(want ({deep} {deep}))\n"
            "(transform r (take (want $x)) (take (go $x $y)) (make (done $x $y)))\n", 0, f"(done {deep} here)", store=store)


def wrong(cetta, levels):
    deep = term(levels)
    run(cetta, PAGE + f"(query (same {deep} {term(levels, '(' + chr(34) + 'one' + chr(34) + ')')}))\n", 0, "(queried same refused)")
    run(cetta, PAGE + f"(query (same {deep} {term(levels + 1)}))\n", 0, "(queried same refused)")
    # a term of another sort at the bottom
    ill = term(levels, '("true")')
    run(cetta, PAGE + f"(query (same {ill} {ill}))\n", 0, "(queried same refused)")
    # an atom that differs at the bottom is another atom
    for store in ((), ("--space-engine", "native")):
        run(cetta, f"(step one)\n(go {deep})\n(want {term(levels, 'other')})\n"
            "(transform r (take (want $x)) (take (go $x)) (make (done)))\n", 0, "(explored (states 1) ", store=store)
    # brackets
    line = PAGE.count("\n") + 1
    run(cetta, "(" * levels, 2, f"error: 1:{levels}: this list is never closed")
    run(cetta, PAGE + f"(query copy {deep}\n", 2, f"error: {line}:1: this list is never closed")
    run(cetta, PAGE + f"(query copy {deep}))\n", 2, f"error: {line}:{len(deep) + 14}: ")


def bounds(cetta):
    """The depth of variables, of premises and of the sides of a rewrite."""
    def inference(levels):
        return PAGE + f'(infer up (($n ("Nat"))) --- (less {term(levels, "$n")} $n))\n(query (same ("zero") ("zero")))\n'
    # a judgment, its argument and the lists of the term
    run(cetta, inference(4000), 0, "(queried same answered)")
    run(cetta, inference(4200), 2, "a variable stands at most 4096 lists deep in a term")

    def premises(levels):
        return PAGE + "(infer deep " + nested(levels, '(with (same ("zero") ("one")) ', '(same ("one") ("zero"))') + \
            ' --- (less ("zero") ("zero")))\n(query (same ("zero") ("zero")))\n'
    run(cetta, premises(1000), 0, "(queried same answered)")
    run(cetta, premises(1100), 2, "premises nest at most 1024 deep")

    def rewrite(levels):
        return '(step one)\n(result-sort "zero" "Nat")\n(result-sort "suc" "Nat")\n(congruence "suc" 0 "Nat")\n' + \
            f'(rewrite "Zero" (at "Nat" {term(levels)} ~> ("zero")))\n(prove "Nat" {term(1000)} ~> ("zero"))\n'
    run(cetta, rewrite(1000), 0, "(proof proved ")
    run(cetta, rewrite(4200), 2, "the contextual template for Zero nests at most 4096 deep")


def main():
    cetta = sys.argv[1]
    for levels in (100, 10_000, 1_000_000):
        right(cetta, levels)
        wrong(cetta, levels)
    bounds(cetta)
    print("PASS: terms a million levels deep are read, compared, answered and printed; faults at that depth are plain errors")


if __name__ == "__main__":
    main()
