#!/usr/bin/env python3
"""Scoped proof substitution preserves free de Bruijn indices across binders."""

import subprocess
import sys


def run_checks(binary, exprs):
    cmd = [binary]
    for expr in exprs:
        cmd.extend(["-e", expr])
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return [line for line in p.stdout.splitlines() if line.startswith("(CHECK ")]


def check_abstract_scope(binary):
    lines = run_checks(binary, [
        '!(import! &self "lib/tcalc_gslt_theory_maps.metta")',
        '!(println! (CHECK abs (gslt:abstract-scope (LCons @0 LNil) 0 (f (x. (pair ^0 ^1 @0)) ^0))))',
        '!(println! (CHECK inst1 (gslt:instantiate-scope (LCons (@0 Seed) LNil) (f (x. (pair ^0 ^1 @0)) ^0) "budget=50000")))',
        '!(println! (CHECK inst2 (gslt:instantiate-scope (LCons (@0 (g ^0)) (LCons (@1 SeedB) LNil)) (f (x. (pair ^0 ^1 @0 @1)) ^0 ^1) "budget=50000")))',
        '!(println! (CHECK shadow (gslt:instantiate-scope (LCons (x Seed) (LCons (@0 Other) LNil)) (pair (x. (pair x @0)) x) "budget=50000")))',
        '!(println! (CHECK not-captured (let (Ok $res) (gslt:instantiate-scope (LCons (@0 Seed) LNil) (f (x. (pair ^0 ^1 @0)) ^0) "budget=50000") (gslt:alpha-eq $res (f (x. (pair x Seed Seed)) Seed)))))',
    ])
    expected = [
        "(CHECK abs (f (x. (pair ^0 ^2 ^1)) ^1))",
        "(CHECK inst1 (Ok (f (x. (pair x ^1 Seed)) ^0)))",
        "(CHECK inst2 (Ok (f (x. (pair x ^1 (g ^1) SeedB)) ^0 ^1)))",
        "(CHECK shadow (Ok (pair (x. (pair x Other)) Seed)))",
        "(CHECK not-captured false)",
    ]
    assert lines == expected, (lines, expected)


def check_same_proof_sequent(binary):
    lines = run_checks(binary, [
        '!(import! &self "lib/tcalc_gslt_theory_maps.metta")',
        '!(println! (CHECK alpha-seq (gslt:same-proof-sequent (sequent 0 (arguments (x. (y. (Pair x y)))) (arguments (u. u)) (context (binding @0 "T") (hypothesis 0 0 (arguments (a. (Wrap a))) arguments))) (sequent 0 (arguments (p. (q. (Pair p q)))) (arguments (v. v)) (context (hypothesis 0 0 (arguments (b. (Wrap b))) arguments) (binding @0 "T"))))))',
        '!(println! (CHECK anon-seq (gslt:same-proof-sequent (sequent 0 (arguments (lam (Pair ^0 ^0))) (context)) (sequent 0 (arguments (w. (Pair w w))) (context)))))',
        '!(println! (CHECK swap-refused (gslt:same-proof-sequent (sequent 0 (arguments (x. (y. (Pair x y)))) (arguments) (context)) (sequent 0 (arguments (p. (q. (Pair q p)))) (arguments) (context)))))',
        '!(println! (CHECK free-refused (gslt:same-proof-sequent (sequent 0 (arguments (x. x)) (arguments) (context)) (sequent 0 (arguments (y. x)) (arguments) (context)))))',
        '!(println! (CHECK ctx-refused (gslt:same-proof-sequent (sequent 0 (arguments (x. x)) (arguments) (context (hypothesis 0 0 (arguments (a. a)) arguments))) (sequent 0 (arguments (y. y)) (arguments) (context (hypothesis 0 0 (arguments (a. b)) arguments))))))',
    ])
    expected = [
        "(CHECK alpha-seq true)",
        "(CHECK anon-seq true)",
        "(CHECK swap-refused false)",
        "(CHECK free-refused false)",
        "(CHECK ctx-refused false)",
    ]
    assert lines == expected, (lines, expected)


RULES = """(step one)
(native-binder lam)
(result-sort A T)
(result-sort g T)
(congruence g 0 T)
(result-sort f (Arrow T T))
(result-sort k (Arrow T T))
(result-sort Text T)
(congruence Text 0 (Arrow T T))
(result-sort Kept T)
(congruence Kept 0 (Arrow T T))
(result-sort Pair T)
(congruence Pair 0 (Arrow T T))
(congruence Pair 1 (Arrow T T))
(result-sort Same T)
(congruence Same 0 (Arrow T T))
(rewrite wrap (at T (Text (x. (@text $b))) ~> (Kept (y. $b))))
(rewrite same (at T (Pair (x. (@apply $u x)) $u) ~> (Same $u)))
"""


def check_rule_binders(binary):
    """A value placed under another binder keeps its own variables, and an atom may stand for a function."""

    def ask(goal):
        p = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=RULES + goal + "\n",
                           capture_output=True, text=True, check=True)
        return p.stdout.splitlines()

    for left, right, succeeds in (
        ("(Text (x. (g A)))", "(Kept (z. (g A)))", True),
        ("(Text (x. (g x)))", "(Kept (z. (g z)))", False),
        ("(Pair (x. (@apply f x)) f)", "(Same f)", True),
        ("(Pair (x. (g x)) (y. (g y)))", "(Same (z. (g z)))", True),
        ("(Pair (x. (@apply f x)) k)", "(Same f)", False),
    ):
        goal = f"(prove T {left} ~> {right})"
        result = ask(goal)
        if not succeeds:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (goal, result)
            continue
        assert len(result) == 2 and result[1].startswith("(proof proved "), (goal, result)
        [read] = ask(f"{goal[:-1]} {result[0]})")
        assert read.startswith("(proof checked "), (goal, read)


def check_expression_heads(binary):
    """The applied symbol, the tuple and the comma expression of the same parts are three terms."""
    terms = """(native-binder lam)
(mode pair (in $t) (out $a $b))
(infer pair --- (pair (($a) $b) $a $b))
(mode comma (in $t) (out $a $b))
(infer comma --- (comma (, $a $b) $a $b))
(mode call (in $f) (out $value))
(infer call --- (call $f ($f A)))
(mode same (in $x $y))
(infer same --- (same $x $x))
(mode before (in $x) (out $t))
(infer before --- (before $x (($x) b)))
"""
    published = """(store set)
(mode view (in $x) (out $t))
(infer view --- (view $x ((f) $x)))
(admit Record (read (submit $n)) (view $n $t) --- (Result $t))
(fire submit x)
(mode stored (in $as))
(infer tuple (read (Result ((f) x))) --- (stored tuple))
(infer application (read (Result (f x))) --- (stored application))
"""
    collected = """(collection C bag)
(mode first (in $t) (out $x))
(infer first --- (first ((f) (C $x (s $y))) $x))
"""
    sorted_terms = """(step one)
(result-sort f S) (congruence f 0 X) (result-sort x X) (result-sort done S)
(rewrite Finish (at S (f $x) ~> done))
(mode formed (in $t) (sorts S))
(infer formed --- (formed $t))
(mode next (in $t) (out $r) (sorts S S) (observe ~>))
"""
    cases = (
        (terms, (
            ("pair ((f) x)", "f x"),
            ("pair (@tuple f x)", "f x"),
            ("pair (7 x)", "7 x"),
            ("pair (f x)", None),
            ("pair (, (f) x)", None),
            ("comma (, f x)", "f x"),
            ("comma ((,) f x)", None),
            ('comma ("," f x)', None),
            ("comma ((f) x)", None),
            ("call (x. (g x x))", "(g A A)"),
            ("same (, (f) x) (, f x)", ""),
            ("same (, (f) x) ((f) x)", None),
            ("before f", "((f) b)"),
            ("before (s f)", "((s f) b)"),
            ("before 7", "(7 b)"),
            ("before true", "(@tuple true b)"),
            ("same (@tuple true b) ((true) b)", None),
        )),
        (published, (("stored tuple", ""), ("stored application", None))),
        (collected, (
            ("first ((f) (C (s c) b))", "b"),
            ("first (f (C (s c) b))", None),
        )),
        (sorted_terms, (
            ("formed (f x)", ""),
            ("formed ((f) x)", "undecided"),
            ("formed (, f x)", "undecided"),
            ("next (f x)", "done"),
            ("next ((f) x)", "undecided"),
        )),
    )
    for program, asked in cases:
        source = program + "".join(f"(query {question})\n" for question, _ in asked)
        p = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=source,
                           capture_output=True, text=True, check=True)
        replies = [line.split(" (evidence ")[0] for line in p.stdout.splitlines()
                   if line.startswith(("(answer ", "(queried ")) and not line.startswith("(answer submit ")]
        expected = []
        for question, reply in asked:
            judgment = question.split()[0]
            status = {None: "refused", "undecided": "undecided"}.get(reply, "answered")
            if status == "answered":
                expected.append(f"(answer {judgment} {f'(arguments {reply})' if reply else 'arguments'}")
            expected.append(f"(queried {judgment} {status})")
        assert replies == expected, (program, replies, expected)


def main(binary):
    check_abstract_scope(binary)
    check_same_proof_sequent(binary)
    check_rule_binders(binary)
    check_expression_heads(binary)
    print("Scoped proof substitution, alpha-equal sequents, binders in rules and expression heads passed.")


if __name__ == "__main__":
    main(sys.argv[1])
