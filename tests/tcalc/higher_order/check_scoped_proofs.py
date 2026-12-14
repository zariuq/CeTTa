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


def main(binary):
    check_abstract_scope(binary)
    check_same_proof_sequent(binary)
    print("Scoped proof substitution and alpha-equal sequent checks passed.")


if __name__ == "__main__":
    main(sys.argv[1])
