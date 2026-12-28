#!/usr/bin/env python3
"""Differential and adversarial verification for Relay's prepared pure path.

Every test program is checked against:
  1. Default accelerated Relay (CETTA_RELAY_PURE=1)
  2. Accelerated Relay with register bytecode only (CETTA_PREPARED_PURE_NATIVE=0)
  3. Canonical Relay general evaluator via CETTA_RELAY_PURE=0
  4. Canonical Relay general evaluator via CETTA_PREPARED_PURE_REFERENCE=1

All four lanes must match byte-for-byte on stdout and exit status, and pure
list/arithmetic cases are additionally checked against an independent Python
reference oracle.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
from typing import Callable


ROOT = Path(__file__).resolve().parents[2]
PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def run_cetta(
    binary: Path,
    program_path: Path,
    extra_env: dict[str, str],
    *,
    timeout: int = 60,
    cwd: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    for key in (
        "CETTA_RELAY_PURE",
        "CETTA_RELAY_PURE_DEBUG",
        "CETTA_PREPARED_PURE_REFERENCE",
        "CETTA_PREPARED_PURE_NATIVE",
        "CETTA_PREPARED_PURE_DEBUG",
        "CETTA_OPEN_EQUATIONS_REFERENCE",
        "CETTA_PETTA_MACHINE_STATS",
    ):
        env.pop(key, None)
    env.update(extra_env)
    return subprocess.run(
        [str(binary), "--lang", "relay", str(program_path)],
        cwd=cwd or ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def verify_differential(
    binary: Path,
    label: str,
    source: str,
    *,
    expected_stdout: str | None = None,
    expect_rc: int | None = 0,
    extra_files: dict[str, str] | None = None,
    check_debug: Callable[[str], bool] | None = None,
    debug_desc: str = "",
) -> str:
    lanes = (
        ("accel-default", {"CETTA_RELAY_PURE": "1"}),
        ("accel-bytecode", {"CETTA_RELAY_PURE": "1", "CETTA_PREPARED_PURE_NATIVE": "0"}),
        ("canonical-flag", {"CETTA_RELAY_PURE": "0"}),
        ("canonical-ref", {"CETTA_PREPARED_PURE_REFERENCE": "1"}),
    )
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        if extra_files:
            for rel, text in extra_files.items():
                dst = td_path / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text(text)
        prog = td_path / f"{label}.metta"
        prog.write_text(source)

        results: dict[str, subprocess.CompletedProcess[str]] = {}
        for name, env in lanes:
            results[name] = run_cetta(binary, prog, env, cwd=td_path)

        ref = results["canonical-flag"]
        if expect_rc is not None:
            check(
                ref.returncode == expect_rc,
                f"{label}: canonical-flag rc={ref.returncode}, expected {expect_rc}; "
                f"stderr={ref.stderr[:300]!r}",
            )
        for name, res in results.items():
            check(
                res.returncode == ref.returncode,
                f"{label}: rc mismatch {name}={res.returncode} vs canonical={ref.returncode}",
            )
            check(
                res.stdout == ref.stdout,
                f"{label}: stdout mismatch in {name}:\n"
                f"  {name}: {res.stdout!r}\n  canonical: {ref.stdout!r}",
            )
            if expect_rc == 0:
                check(
                    not res.stderr,
                    f"{label}: unexpected stderr in {name}: {res.stderr[:300]!r}",
                )
            else:
                check(
                    res.stderr == ref.stderr,
                    f"{label}: stderr mismatch in {name}:\n"
                    f"  {name}: {res.stderr!r}\n  canonical: {ref.stderr!r}",
                )
        if expected_stdout is not None:
            check(
                ref.stdout == expected_stdout,
                f"{label}: oracle mismatch:\n  got:      {ref.stdout!r}\n"
                f"  expected: {expected_stdout!r}",
            )
        if check_debug is not None:
            dbg = run_cetta(
                binary,
                prog,
                {"CETTA_RELAY_PURE": "1", "CETTA_RELAY_PURE_DEBUG": "1"},
                cwd=td_path,
            )
            check(
                dbg.returncode == ref.returncode and dbg.stdout == ref.stdout,
                f"{label}: debug run diverged from canonical output",
            )
            check(
                check_debug(dbg.stderr),
                f"{label}: expected debug evidence ({debug_desc}), got stderr={dbg.stderr!r}",
            )
        return ref.stdout


def py_item(i: int) -> int:
    return (37 * i + 13) % 97


def py_seq(n: int) -> list[int]:
    return [py_item(i) for i in range(1, n + 1)]


def fmt_expr(vals: list[int]) -> str:
    return "(" + " ".join(str(v) for v in vals) + ")"


def fmt_cons(vals: list[int]) -> str:
    out = "Nil"
    for v in reversed(vals):
        out = f"(Cons {v} {out})"
    return out


def test_core_lists_and_activation(binary: Path) -> None:
    xs = py_seq(120)
    rev_xs = list(reversed(xs))
    mapped_xs = [v * 3 + 1 for v in xs]
    filtered_xs = [v for v in xs if v % 2 == 0]
    offset_xs = [v + 17 for v in xs]

    source = """
(= (item $i) (% (+ (* $i 37) 13) 97))
(= (step $x) (+ (* $x 3) 1))
(= (is-even $x) (== (% $x 2) 0))

(= (build-expr $n $acc)
   (if (== $n 0)
       $acc
       (build-expr (- $n 1) (cons-atom (item $n) $acc))))

(= (build-cons $n $acc)
   (if (== $n 0)
       $acc
       (build-cons (- $n 1) (Cons (item $n) $acc))))

(= (cons-sum Nil $acc) $acc)
(= (cons-sum (Cons $h $t) $acc) (cons-sum $t (+ $acc $h)))

(= (cons-rev Nil $acc) $acc)
(= (cons-rev (Cons $h $t) $acc) (cons-rev $t (Cons $h $acc)))

(= (cons-map Nil) Nil)
(= (cons-map (Cons $h $t)) (Cons (step $h) (cons-map $t)))

(= (fold-left $f $z $xs) (foldl-atom $xs $z $acc $x ($f $acc $x)))
(= (map-list $f $xs) (map-atom $xs $x ($f $x)))
(= (filter-list $p $xs) (filter-atom $xs $x ($p $x)))
(= (add-offset $k $xs) (map-atom $xs $x (+ $x $k)))

!(foldl-atom (build-expr 0 ()) 0 $acc $x (+ $acc $x))
!(foldl-atom (build-expr 120 ()) 0 $acc $x (+ $acc $x))
!(foldl-atom (build-expr 120 ()) () $acc $x (cons-atom $x $acc))
!(map-atom (build-expr 120 ()) $x (step $x))
!(filter-atom (build-expr 120 ()) $x (is-even $x))
!(cons-sum (build-cons 0 Nil) 0)
!(cons-sum (build-cons 120 Nil) 0)
!(cons-rev (build-cons 120 Nil) Nil)
!(cons-map (build-cons 120 Nil))
!(fold-left + 0 (build-expr 120 ()))
!(map-list step (build-expr 120 ()))
!(filter-list is-even (build-expr 120 ()))
!(add-offset 17 (build-expr 120 ()))
!(map-atom (list:from (3 1 4 1 5)) $x (+ $x 10))
!(filter-atom (list:from (3 1 4 1 5)) $x (> $x 2))
!(foldl-atom (list:from (3 1 4 1 5)) 0 $acc $x (+ $acc $x))
"""
    expected = "\n".join(
        [
            "[0]",
            f"[{sum(xs)}]",
            f"[{fmt_expr(rev_xs)}]",
            f"[{fmt_expr(mapped_xs)}]",
            f"[{fmt_expr(filtered_xs)}]",
            "[0]",
            f"[{sum(xs)}]",
            f"[{fmt_cons(rev_xs)}]",
            f"[{fmt_cons(mapped_xs)}]",
            f"[{sum(xs)}]",
            f"[{fmt_expr(mapped_xs)}]",
            f"[{fmt_expr(filtered_xs)}]",
            f"[{fmt_expr(offset_xs)}]",
            "[[13 11 14 11 15]]",
            "[[3 4 5]]",
            "[14]",
            "",
        ]
    )
    verify_differential(
        binary,
        "core_lists",
        source,
        expected_stdout=expected,
        check_debug=lambda err: (
            "relay-pure: ran closed build-expr/2" in err
            and "relay-pure: ran closed cons-sum/2" in err
            and "relay-pure: ran closed cons-rev/2" in err
            and "relay-pure: ran closed cons-map/1" in err
            and "relay-pure: compiled iterate" in err
        ),
        debug_desc="closed calls and sequence loops must activate relay-pure",
    )

    # Also test lib/relay.metta standard wrappers directly.
    relay_lib = """
!(import! &self relay)
(= (step $x) (+ (* $x 3) 1))
(= (big $x) (> $x 3))
!(relay::sum (3 1 4 1 5 9 2 6))
!(relay::reverse (3 1 4 1 5 9 2 6))
!(relay::map step (3 1 4 1 5))
!(relay::filter big (3 1 4 1 5 9 2 6))
"""
    verify_differential(
        binary,
        "relay_stdlib_lists",
        relay_lib,
        expected_stdout="\n".join(
            [
                "[()]",
                "[31]",
                "[(6 2 9 5 1 4 1 3)]",
                "[(10 4 13 4 16)]",
                "[(4 5 9 6)]",
                "",
            ]
        ),
        check_debug=lambda err: "relay-pure: compiled iterate" in err,
        debug_desc="lib/relay.metta sequence helpers should accelerate via relay_pure_iterate",
    )


def test_nested_unmatched_and_unknowns(binary: Path) -> None:
    source = """
(= (partial 0) ok)
(= (wrap $x) (Cons (partial $x) Nil))
(= (walk Nil) Nil)
(= (walk (Cons $h $t)) (Cons (partial $h) (walk $t)))
(= (sum-c Nil $acc) $acc)
(= (sum-c (Cons $h $t) $acc) (sum-c $t (+ $acc $h)))

!(partial 0)
!(partial 99)
!(wrap 0)
!(wrap 99)
!(let $v (partial 99) (Box $v))
!(if (partial 99) yes no)
!(walk (Cons 0 (Cons 99 (Cons 0 Nil))))
!(map-atom (0 99 0) $x (partial $x))
!(foldl-atom (0 99) () $acc $x (cons-atom (partial $x) $acc))
"""
    verify_differential(
        binary,
        "nested_unmatched_and_unknowns",
        source,
        expected_stdout="\n".join(
            [
                "[ok]",
                "[(partial 99)]",
                "[(Cons ok Nil)]",
                "[(Cons (partial 99) Nil)]",
                "[(Box (partial 99))]",
                "[(if (partial 99) yes no)]",
                "[(Cons ok (Cons (partial 99) (Cons ok Nil)))]",
                "[(ok (partial 99) ok)]",
                "[((partial 99) ok)]",
                "",
            ]
        ),
    )
    open_out = verify_differential(
        binary,
        "open_var_preserved_in_map",
        "!(map-atom (1 $u 3) $x (Pair $x 1))\n",
    )
    check(
        re.fullmatch(r"\[\(\(Pair 1 1\) \(Pair \$u(?:#\d+)? 1\) \(Pair 3 1\)\)\]\n", open_out)
        is not None,
        f"open_var_preserved_in_map: unexpected output {open_out!r}",
    )
    verify_differential(
        binary,
        "unknown_suspends_in_cons_sum",
        """
(= (sum-c Nil $acc) $acc)
(= (sum-c (Cons $h $t) $acc) (sum-c $t (+ $acc $h)))
!(sum-c (Cons 1 (Cons $u Nil)) 0)
""",
        expect_rc=1,
    )
    verify_differential(
        binary,
        "unknown_suspends_in_foldl",
        "!(foldl-atom (1 $u 3) 0 $acc $x (+ $acc $x))\n",
        expect_rc=1,
    )
    verify_differential(
        binary,
        "nested_unmatched_in_arith",
        "(= (partial 0) 10)\n(= (f $x) (+ 1 (partial $x)))\n!(f 99)\n",
        expect_rc=None,
    )


def test_code_valued_elements_and_quoted_programs(binary: Path) -> None:
    source = """
(= (cons-rev Nil $acc) $acc)
(= (cons-rev (Cons $h $t) $acc) (cons-rev $t (Cons $h $acc)))
(= (mk-quoted $x) (quote (+ $x 1)))
(= (tag-all $c $xs) (map-atom $xs $x (Tag $c $x)))
(= (apply-map $f $xs) (map-atom $xs $x ($f $x)))

!(foldl-atom (quote ((+ 1 2) (foo 3) (add-atom &self (poison 1)) (work:once (amb 1 2)) (empty)))
             () $acc $x (cons-atom $x $acc))
!(map-atom (quote ((+ 1 2) (add-atom &self (poison 2)))) $x (Box $x))
!(cons-rev (Cons (quote (+ 1 2)) (Cons (quote (add-atom &self (poison 3))) Nil)) Nil)
!(tag-all (quote (+ 1 2)) (10 20))
!(mk-quoted 5)
!(let $p (foldl-atom (quote (2 1 +)) () $acc $x (cons-atom $x $acc))
      (Pair $p (run $p)))
!(apply-map (fn x (+ x 10)) (1 2 3))
!(apply-map quote (1 2))
!(apply-map amb (1 2))
!(count (reify (match &self (poison $p) $p)))
"""
    verify_differential(
        binary,
        "code_valued_and_quoted",
        source,
        expected_stdout="\n".join(
            [
                "[((empty) (work:once (amb 1 2)) (add-atom &self (poison 1)) (foo 3) (+ 1 2))]",
                "[((Box (+ 1 2)) (Box (add-atom &self (poison 2))))]",
                "[(Cons (add-atom &self (poison 3)) (Cons (+ 1 2) Nil))]",
                "[((Tag (+ 1 2) 10) (Tag (+ 1 2) 20))]",
                "[(+ 5 1)]",
                "[(Pair (+ 1 2) 3)]",
                "[(11 12 13)]",
                "[((quote 1) (quote 2))]",
                "[((amb 1) (amb 2))]",
                "[0]",
                "",
            ]
        ),
    )


def test_shadowing_overrides_replacements_and_modules(binary: Path) -> None:
    # 1. Lexical shadowing in let / let* / iterate_sequence, plus 0-ary symbol equations.
    shadow_src = """
(= zero-const 42)
(= (add-zero $x) (+ $x zero-const))
(= (shadow-let $x) (let $x (+ $x 10) (let $x (* $x 2) $x)))
(= (shadow-let-star $x) (let* (($x (+ $x 1)) ($x (* $x 3))) $x))
(= (shadow-iter $y $xs) (map-atom $xs $x (+ (let $y (+ $x 1) $y) $y)))
(= (non-shadow-let $x) (let $a (+ $x 1) (let* (($b (* $a 2)) ($c (+ $b 3))) $c)))
(= (pair-match-eq $p) (let (Pair $a $a) $p (Matched $a)))
(= (filter-truth $xs) (filter-atom $xs $x $x))
(= (param-shadow-fold $acc $x $xs) (foldl-atom $xs 0 $acc $x (+ $acc $x)))
(= (param-shadow-filter $x $xs) (filter-atom $xs $x (> $x 2)))

!(add-zero 8)
!(shadow-let 3)
!(shadow-let-star 4)
!(shadow-iter 10 (1 2 3))
!(non-shadow-let 4)
!(pair-match-eq (Pair 7 7))
!(count (reify (pair-match-eq (Pair 7 8))))
!(filter-truth (True False 0 Foo True))
!(param-shadow-fold 999 888 (1 2 3 4))
!(param-shadow-filter 999 (1 2 3 4))
"""
    verify_differential(
        binary,
        "lexical_shadowing",
        shadow_src,
        expected_stdout="\n".join(
            [
                "[50]",
                "[26]",
                "[15]",
                "[(12 13 14)]",
                "[13]",
                "[(Matched 7)]",
                "[0]",
                "[(True True)]",
                "[10]",
                "[(3 4)]",
                "",
            ]
        ),
    )

    # 2. TmProgram.overrides & TmCode.authored for default Relay operations.
    overrides_src = """
(= (empty) 42)
(= (run $x) (UserRun $x))
(= (delay $x) (UserDelay $x))
(= (use-overrides $x) (Pair (empty) (Pair (run $x) (delay $x))))

!(empty)
!(run 7)
!(delay 9)
!(use-overrides 5)
!(map-atom (1 2) $x (run $x))
!(foldl-atom (1 2) 0 $acc $x (+ $acc (empty)))
"""
    verify_differential(
        binary,
        "program_overrides_authored",
        overrides_src,
        expected_stdout="\n".join(
            [
                "[42]",
                "[(UserRun 7)]",
                "[(UserDelay 9)]",
                "[(Pair 42 (Pair (UserRun 5) (UserDelay 5)))]",
                "[((UserRun 1) (UserRun 2))]",
                "[84]",
                "",
            ]
        ),
    )

    # 3. Live bind! redirects (head and operand) + add-atom/remove-atom replacements.
    replace_src = """
(= (f $x) (+ $x 1))
(= (g $x) (+ $x 50))
(= (call-f $x) (f $x))
(= (use-k $x) (+ $x k))
(= (apply-f $xs) (map-atom $xs $x (f $x)))
(= (apply-k $xs) (map-atom $xs $x (use-k $x)))

!(f 5)
!(call-f 5)
!(apply-f (1 2 3))
!(remove-atom &self (= (f $x) (+ $x 1)))
!(add-atom &self (= (f $x) (+ $x 100)))
!(f 5)
!(call-f 5)
!(apply-f (1 2 3))
!(bind! k 10)
!(use-k 5)
!(apply-k (1 2 3))
!(bind! k 200)
!(use-k 5)
!(apply-k (1 2 3))
!(bind! f g)
!(call-f 5)
!(apply-f (1 2 3))
"""
    verify_differential(
        binary,
        "live_replacements_and_bind",
        replace_src,
        expected_stdout="\n".join(
            [
                "[6]",
                "[6]",
                "[(2 3 4)]",
                "[()]",
                "[()]",
                "[105]",
                "[105]",
                "[(101 102 103)]",
                "[()]",
                "[15]",
                "[(11 12 13)]",
                "[()]",
                "[205]",
                "[(201 202 203)]",
                "[()]",
                "[55]",
                "[(51 52 53)]",
                "",
            ]
        ),
    )

    # 4. Module shared-word isolation (code->shared must keep unqualified words inert).
    mod_file = """
(= (wrap $x) (sharedword $x))
(= (map-wrap $xs) (map-atom $xs $x (sharedword $x)))
"""
    mod_main = """
!(import! &self localmod)
(= (sharedword $x) (+ $x 999))
!(sharedword 1)
!(localmod::wrap 1)
!(localmod::map-wrap (1 2 3))
"""
    verify_differential(
        binary,
        "module_shared_word_isolation",
        mod_main,
        extra_files={"localmod.metta": mod_file},
        expected_stdout="\n".join(
            [
                "[()]",
                "[1000]",
                "[(sharedword 1)]",
                "[((sharedword 1) (sharedword 2) (sharedword 3))]",
                "",
            ]
        ),
    )

    # 5. User equation on a builtin head & typed declaration guard (positive + negative calls).
    builtin_eq_src = """
(= (+ Foo Bar) 77)
(= (add-both $a $b) (+ $a $b))
(: typed-inc (-> Number Number))
(= (typed-inc $x) (+ $x 1))
!(add-both 2 3)
!(typed-inc 4)
"""
    verify_differential(
        binary,
        "builtin_eq_and_typed_decl",
        builtin_eq_src,
        expected_stdout="[5]\n[5]\n",
    )
    verify_differential(
        binary,
        "builtin_eq_non_numeric_call",
        "(= (+ Foo Bar) 77)\n(= (add-both $a $b) (+ $a $b))\n!(add-both Foo Bar)\n",
        expect_rc=None,
    )
    verify_differential(
        binary,
        "typed_decl_mismatch_call",
        "(: typed-inc (-> Number Number))\n(= (typed-inc $x) (+ $x 1))\n!(typed-inc Foo)\n",
        expect_rc=None,
    )
    # 6. Pre-bound registry symbol before first compilation (tests clean entry-arg clear).
    prebound_src = """
!(bind! k 10)
(= (bf (Box $x)) (+ $x k))
!(bf (Box 5))
!(bf (Box 7))
"""
    verify_differential(
        binary,
        "prebound_registry_before_first_compile",
        prebound_src,
        expected_stdout="[()]\n[15]\n[17]\n",
    )


def test_multiplicity_duplicates_effects_and_delimiters(binary: Path) -> None:
    # 1. Overlapping equations, duplicate answers, and multiplicity preservation.
    mult_src = """
(= (both $x) $x)
(= (both $x) (+ $x 10))
(= (dup $x) $x)
(= (dup $x) $x)
(= (call-both $x) (Cons (both $x) Nil))

!(both 5)
!(dup 7)
!(call-both 5)
!(map-atom (1 2) $x (both $x))
!(foldl-atom (1 2) 0 $acc $x (+ $acc (both $x)))
!(foldl-atom (1 1 2 2 1) () $acc $x (cons-atom $x $acc))
"""
    verify_differential(
        binary,
        "multiplicity_and_duplicates",
        mult_src,
    )

    # 2. Effectful & ambiguous neighbors, pending work:once delimiters, mutable spaces,
    #    and step-budgeted search/take partial progress.
    neighbors_src = """
(= (cons-sum Nil $acc) $acc)
(= (cons-sum (Cons $h $t) $acc) (cons-sum $t (+ $acc $h)))
(= (build-cons $n $acc)
   (if (== $n 0) $acc (build-cons (- $n 1) (Cons $n $acc))))

!(amb (let $_ (add-atom &self (logged first)) (cons-sum (build-cons 5 Nil) 0))
      (let $_ (add-atom &self (logged second)) (cons-sum (build-cons 4 Nil) 0)))
!(match &self (logged $tag) $tag)
!(map-atom (1 2 3) $x (let $_ (add-atom &self (seen $x)) (+ $x 10)))
!(match &self (seen $v) $v)
!(work:once (amb (cons-sum (build-cons 5 Nil) 0) (cons-sum (build-cons 4 Nil) 0)))
!(work:once (let $k (amb 1 2) (foldl-atom (10 20) $k $acc $x (+ $acc $x))))
!(new $s (let $_ (add-atom $s (fact 9))
           (map-atom ($s) $sp (match $sp (fact $v) $v))))
!(let $w (search (cons-sum (build-cons 20 Nil) 0))
      (Pair (take $w 1 5) (take $w 1 5000)))
"""
    verify_differential(
        binary,
        "effects_work_once_mutable_budget",
        neighbors_src,
    )


def test_arithmetic_order_and_numeric_boundaries(binary: Path) -> None:
    # 1. Exact arithmetic order, non-associative folds, bigints, truncating %,
    #    floats, == boundaries, non-boolean if, and partial decons/cons.
    arith_src = """
(= (sub-fold $xs) (foldl-atom $xs 100 $acc $x (- $acc $x)))
(= (rsub-fold $xs) (foldl-atom $xs 100 $acc $x (- $x $acc)))
(= (mod-pair $a $b) (% $a $b))
(= (div-pair $a $b) (/ $a $b))
(= (eq-pair $a $b) (== $a $b))
(= (if-test $c) (if $c yes no))
(= (if-box (Box $c)) (if $c (+ 1 2) (+ 3 4)))
(= (if-arith (Box $x)) (if (+ $x 1) yes no))
(= (add-pair $a $b) (+ $a $b))
(= (mul-pair $a $b) (* $a $b))
(= (head-tail $xs) (decons-atom $xs))
(= (prepend $x $xs) (cons-atom $x $xs))

!(sub-fold (10 20 30))
!(rsub-fold (10 20 30))
!(add-pair 9223372036854775807 1)
!(add-pair -9223372036854775808 -1)
!(mul-pair 9223372036854775807 2)
!(foldl-atom (9223372036854775807 1 2) 0 $acc $x (+ $acc $x))
!(mod-pair -7 3)
!(mod-pair 7 -3)
!(mod-pair -7 -3)
!(mod-pair -9223372036854775808 -1)
!(div-pair 1 2)
!(div-pair 6 2)
!(add-pair 1.5 2.25)
!(eq-pair 1 1.0)
!(eq-pair 1 Foo)
!(eq-pair (Cons 1 Nil) (Cons 1 Nil))
!(if-test True)
!(if-test False)
!(if-test 0)
!(if-test Foo)
!(if-test mystery)
!(if-box (Box True))
!(if-box (Box False))
!(if-box (Box mystery))
!(if-arith (Box 5))
!(map-atom (True False 0 mystery) $c (if $c yes no))
!(foldl-atom (True mystery) () $acc $c (cons-atom (if $c yes no) $acc))
!(head-tail (1 2 3))
!(count (reify (head-tail ())))
!(prepend 1 (2 3))
!(count (reify (prepend 1 42)))
"""
    sub_acc = 100
    rsub_acc = 100
    for val in (10, 20, 30):
        sub_acc = sub_acc - val
        rsub_acc = val - rsub_acc
    verify_differential(
        binary,
        "arithmetic_and_boundaries",
        arith_src,
        expected_stdout="\n".join(
            [
                f"[{sub_acc}]",
                f"[{rsub_acc}]",
                "[9223372036854775808]",
                "[-9223372036854775809]",
                "[18446744073709551614]",
                "[9223372036854775810]",
                "[-1]",
                "[1]",
                "[-1]",
                "[0]",
                "[1/2]",
                "[3]",
                "[3.75]",
                "[False]",
                "[False]",
                "[True]",
                "[yes]",
                "[no]",
                "[(if 0 yes no)]",
                "[(if Foo yes no)]",
                "[(if mystery yes no)]",
                "[3]",
                "[7]",
                "[(if mystery (+ 1 2) (+ 3 4))]",
                "[(if 6 yes no)]",
                "[(yes no (if 0 yes no) (if mystery yes no))]",
                "[((if mystery yes no) yes)]",
                "[(1 (2 3))]",
                "[0]",
                "[(1 2 3)]",
                "[0]",
                "",
            ]
        ),
    )

    # 2. Error-raising arithmetic boundaries (division/modulo by zero, non-numeric add)
    #    must decline cleanly and produce identical canonical diagnostics/exit codes.
    for tag, expr in (
        ("div_zero", "(= (f $x) (/ $x 0))\n!(f 1)\n"),
        ("mod_zero", "(= (f $x) (% $x 0))\n!(f 1)\n"),
        ("fold_non_num", "!(foldl-atom (1 2 bad 4) 0 $acc $x (+ $acc $x))\n"),
        ("map_non_num", "!(map-atom (1 bad 3) $x (+ $x 1))\n"),
    ):
        verify_differential(binary, tag, expr, expect_rc=None)


def test_same_session_alternating_bodies_and_arities(binary: Path) -> None:
    """Exercise address-reuse hazards across top-level queries, run-activated
    expressions, alternating bodies/parameters, and mixed arities in one session."""
    lines = [
        "(= (f1 $x) (+ $x 1))",
        "(= (f2 $x $y) (+ (* $x 10) $y))",
        "(= (f2 $x) (* $x 100))",
        "(= (run-lam $body $xs) ((fn ys (run $body)) $xs))",
    ]
    expected: list[str] = []
    # Alternate distinct top-level queries of identical AST size/shape so
    # freed query-local TmCode slabs are aggressively reused by the allocator.
    for round_idx in range(12):
        k = round_idx + 1
        lines.append(f"!(map-atom (1 2 3) $x (+ $x {k}))")
        expected.append(f"[({1 + k} {2 + k} {3 + k})]")
        lines.append(f"!(map-atom (1 2 3) $x (* $x {k}))")
        expected.append(f"[({1 * k} {2 * k} {3 * k})]")
        lines.append(f"!(map-atom (1 2 3) $y (- $y {k}))")
        expected.append(f"[({1 - k} {2 - k} {3 - k})]")
        lines.append(f"!(foldl-atom (1 2 3) {k} $acc $x (+ $acc $x))")
        expected.append(f"[{k + 6}]")
        lines.append(f"!(foldl-atom (1 2 3) {k} $acc $x (- $acc $x))")
        expected.append(f"[{k - 6}]")
        lines.append(f"!(filter-atom (1 2 3 4 5) $x (> $x {k % 4}))")
        kept = [v for v in (1, 2, 3, 4, 5) if v > (k % 4)]
        expected.append(f"[({ ' '.join(str(v) for v in kept) })]")
        # Alternating arity calls on overloaded head f2/1 vs f2/2.
        lines.append(f"!(f2 {k})")
        expected.append(f"[{k * 100}]")
        lines.append(f"!(f2 {k} 7)")
        expected.append(f"[{k * 10 + 7}]")
        # Same-session activated code via run / lambda with alternating bodies.
        lines.append(f"!(run (quote (map-atom (2 4 6) $z (+ $z {k}))))")
        expected.append(f"[({2 + k} {4 + k} {6 + k})]")
        lines.append(f"!(run (quote (map-atom (2 4 6) $z (* $z {k}))))")
        expected.append(f"[({2 * k} {4 * k} {6 * k})]")
        # Alternating captured outer variable count (1 capture vs 2 captures).
        lines.append(f"!(let $a {k} (map-atom (1 2) $x (+ $x $a)))")
        expected.append(f"[({1 + k} {2 + k})]")
        lines.append(f"!(let $a {k} (let $b 10 (map-atom (1 2) $x (+ (+ $x $a) $b))))")
        expected.append(f"[({11 + k} {12 + k})]")

    verify_differential(
        binary,
        "same_session_alternating_bodies_and_arities",
        "\n".join(lines) + "\n",
        expected_stdout="\n".join(expected) + "\n",
    )


def test_abt_binders_contextual_and_special_head_guards(binary: Path) -> None:
    """Regressions for ABT/HOAS binder patterns, ABTBind alpha-equality,
    ill-scoped de Bruijn indices, contextual normalization, and dynamic
    head-variable non-promotion (including let*)."""
    # 1. Dynamic head variable must never promote let* (or any special form).
    let_star_promo = """
(= (ap-map $f $xs) (map-atom $xs $x ($f () (+ $x 1))))
(= (ap-fold $f $xs) (foldl-atom $xs 0 $acc $x ($f () (+ $acc $x))))
(= (ap-filter $f $xs) (filter-atom $xs $x ($f () (> $x 1))))
!(ap-map let* (1 2))
!(ap-fold let* (1 2 3))
!(ap-filter let* (1 2 3))
"""
    verify_differential(
        binary,
        "dynamic_head_no_let_star_promotion",
        let_star_promo,
        expected_stdout="\n".join(
            [
                "[((let* () 2) (let* () 3))]",
                "[(let* () (+ (let* () (+ (let* () 1) 2)) 3))]",
                "[()]",
                "",
            ]
        ),
    )

    # 2. HOAS/ABT binder pattern matching must never leak de Bruijn indices.
    hoas_src = """
(: Forall (AbtSignature Forall (Fields type body) (Bind1 body)))
(= (pat-lam (Lam $body)) (Got $body))
(= (pat-lam (Other $x)) (Nope $x))
(= (let-lam (Box $x)) (let (Lam $body) $x (Got $body)))
(= (lets-lam (Box $x)) (let* (((Lam $body) $x)) (Got $body)))
(= (map-lam $xs) (map-atom $xs $f (let (Lam $body) $f (Got $body))))
(= (pat-forall (Forall $t $b)) (Got $t $b))
(= (pat-forall (Other $x)) (Nope $x))

!(pat-lam (fn x (+ x 1)))
!(pat-lam (Other 5))
!(count (reify (let-lam (Box (fn x (+ x 1))))))
!(count (reify (lets-lam (Box (fn x (+ x 1))))))
!(count (reify (map-lam ((fn x (+ x 1))))))
!(pat-forall (quote (Forall Nat (idx 0))))
!(pat-forall (Other 9))
"""
    verify_differential(
        binary,
        "hoas_abt_binder_patterns",
        hoas_src,
        expected_stdout="\n".join(
            [
                "[(pat-lam (Lam (+ (idx 0) 1)))]",
                "[(Nope 5)]",
                "[0]",
                "[0]",
                "[0]",
                "[(pat-forall (Forall Nat (idx 0)))]",
                "[(Nope 9)]",
                "",
            ]
        ),
    )

    # 3. ABTBind alpha-equality (both passed in and constructed via cons-atom).
    abt_eq_src = """
(= (eq-box (Box $a) (Box $b)) (== $a $b))
(= (mk $v) (cons-atom ABTBind (cons-atom lam (cons-atom (cons-atom Binders (cons-atom $v ())) (cons-atom $v ())))))
(= (same $a $b) (== (mk $a) (mk $b)))

!(eq-box (Box (cons-atom ABTBind (quote (lam (Binders x) x))))
         (Box (cons-atom ABTBind (quote (lam (Binders y) y)))))
!(same x y)
!(let $t (cons-atom ABTBind (quote (lam (Binders x) x)))
  (map-atom ((cons-atom ABTBind (quote (lam (Binders y) y)))) $e (== $e $t)))
"""
    verify_differential(
        binary,
        "abt_bind_alpha_equality",
        abt_eq_src,
        expected_stdout="[True]\n[True]\n[(True)]\n",
    )

    # 4. Ill-scoped de Bruijn terms (direct and constructed via cons-atom).
    ill_scoped_src = """
(= (id-box (Box $x)) $x)
(= (mk-bad $n) (id-box (Box (cons-atom idx (cons-atom $n ())))))
!(id-box (Box (cons-atom idx (0))))
!(mk-bad 0)
!(count (reify (map-atom ((cons-atom idx (0))) $x (Box $x))))
!(count (reify (foldl-atom ((cons-atom idx (0))) () $acc $x (cons-atom $x $acc))))
!(count (reify (filter-atom ((cons-atom idx (0))) $x True)))
"""
    verify_differential(
        binary,
        "ill_scoped_debruijn_terms",
        ill_scoped_src,
        expected_stdout="\n".join(
            [
                "[(id-box (Box (idx 0)))]",
                "[(id-box (Box (idx 0)))]",
                "[0]",
                "[0]",
                "[0]",
                "",
            ]
        ),
    )

    # 5. Runtime-constructed ctx/Contextual normalization and ContextualArityRefused.
    ctx_ok_src = """
(= (id-box (Box $x)) $x)
(= (mk-ctx $v) (cons-atom ctx (cons-atom (cons-atom Contextual (cons-atom 1 (cons-atom (cons-atom lam (cons-atom (cons-atom idx (cons-atom 0 ())) ())) ()))) (cons-atom $v ()))))
(= (check-ctx $v) (== (id-box (Box (mk-ctx $v))) $v))
!(check-ctx 42)
!(map-atom (1 2) $v (== (id-box (Box (mk-ctx $v))) $v))
"""
    verify_differential(
        binary,
        "runtime_contextual_normalization",
        ctx_ok_src,
        expected_stdout="[True]\n[(True True)]\n",
    )
    ctx_err_src = """
(= (id-box (Box $x)) $x)
(= (mk-bad-ctx $v) (cons-atom ctx (cons-atom (cons-atom Contextual (cons-atom 1 (cons-atom (cons-atom lam (cons-atom (cons-atom idx (cons-atom 0 ())) ())) ()))) (cons-atom $v (cons-atom 99 ())))))
(= (check-bad $v) (== (id-box (Box (mk-bad-ctx $v))) 0))
!(check-bad 42)
"""
    verify_differential(
        binary,
        "runtime_contextual_arity_refused",
        ctx_err_src,
        expect_rc=None,
    )


def test_extra_ops_worlds_strategies_and_eviction(binary: Path) -> None:
    """Cover remaining whitelisted ops, strategies, wildcards, in-worlds, and
    cache slot eviction (>64 closed calls, >32 iterate loops)."""
    # 1. Whitelisted sequence/boolean/math ops + Strategy + wildcard + in-world.
    ops_src = """
(= (seq-ops $xs) (Pair (car-atom $xs) (Pair (cdr-atom $xs) (Pair (size-atom $xs) (index-atom $xs 1)))))
(= (bool-ops $a $b) (Pair (and $a $b) (Pair (or $a $b) (not $a))))
(= (math-ops $x) (Pair (abs-math $x) (Pair (floor-math 3.7) (ceil-math 3.2))))
!(seq-ops (10 20 30))
!(seq-ops (list:from (10 20 30)))
!(bool-ops True False)
!(bool-ops False True)
!(math-ops -9)
!(new $w (let $_ (add-atom $w (= (wf $x) (+ $x 50))) (in $w (wf 7))))
"""
    verify_differential(
        binary,
        "extra_whitelisted_ops_and_world",
        ops_src,
        expected_stdout="\n".join(
            [
                "[(Pair 10 (Pair (20 30) (Pair 3 20)))]",
                "[(Pair 10 (Pair [20 30] (Pair 3 20)))]",
                "[(Pair False (Pair True False))]",
                "[(Pair False (Pair True True))]",
                "[(Pair 9 (Pair 3.0 4.0))]",
                "[57]",
                "",
            ]
        ),
    )

    # 2. Wildcard equation & custom Strategy declaration must stay canonical.
    wildcard_src = """
(= ($h 0) (HitZero $h))
(= (f 1) One)
!(f 0)
!(f 1)
"""
    verify_differential(
        binary,
        "wildcard_equation_guard",
        wildcard_src,
        expected_stdout="[(HitZero f)]\n[One]\n",
    )

    strategy_src = """
(: (Strategy HoldFirst) (seq (Fields a b)))
(: HoldFirst (AbtSignature HoldFirst (Fields a b) Bind0))
(= (HoldFirst $a $b) (Got $a $b))
!(HoldFirst (+ 1 2) (+ 3 4))
"""
    verify_differential(
        binary,
        "strategy_declaration_guard",
        strategy_src,
        expect_rc=None,
    )

    # 3. Cache eviction stress: >64 closed heads & >32 distinct iterate loops.
    evict_lines: list[str] = []
    evict_expected: list[str] = []
    for i in range(72):
        evict_lines.append(f"(= (cf{i} (Box $x)) (+ $x {i}))")
        evict_lines.append(f"!(cf{i} (Box 10))")
        evict_expected.append(f"[{10 + i}]")
    for i in range(40):
        evict_lines.append(f"!(map-atom (1 2) $x (+ $x {i}))")
        evict_expected.append(f"[({1 + i} {2 + i})]")
    # Re-invoke early evicted entries to verify clean recompilation.
    evict_lines.append("!(cf0 (Box 10))")
    evict_expected.append("[10]")
    evict_lines.append("!(map-atom (1 2) $x (+ $x 0))")
    evict_expected.append("[(1 2)]")
    verify_differential(
        binary,
        "cache_eviction_stress",
        "\n".join(evict_lines) + "\n",
        expected_stdout="\n".join(evict_expected) + "\n",
    )


def test_bounded_reads(binary: Path) -> None:
    verify_differential(binary, "typed space with inspected and reordered occurrences", """
        (: unrelated (-> Nat Nat))
        (edge a 1) (edge a 1) (edge a 2) (edge b 0)
        !(bind! &read (work:live (match &self (edge a $x) $x)))
        !(take &read 1 9)
        !(map-atom (work:choices &read) (InFlight $ticket $code) $code)
        !(take &read 1 1)
        !(let (($_ $one $_x) ($_ $two $_y)) (work:choices &read)
            (work:select &read (Order ($two $one))))
        !(take &read 1 1)
        !(take &read 5 99)
    """, expected_stdout="[()]\n[(Page () paused)]\n[(2 1 1)]\n[(Page (2) more)]\n"
                          "[selected]\n[(Page (1) more)]\n[(Page (1) complete)]\n")
    # Stop on both sides of selection and of each return. Include a later
    # read with a resolved join key and a stored row with an open field.
    for facts in ("", "(edge a $open)", "(edge (fn x x) 9)"):
        source = f"(edge a 1) (edge a 1) (edge a 2) (edge b 0) (cost 1 y) (cost 2 z) {facts}\n"
        for budget in range(15):
            source += f"""
                !(bind! &read{budget} (search (match &self (, (edge a $x) (cost $x $y)) (pair $x $y))))
                !(take &read{budget} 1 {budget})
                !(take &read{budget} 8)
            """
        verify_differential(binary, f"joined reads across every cut {facts}", source)


def test_stream_positions(binary: Path) -> None:
    # Each select moves one matching occurrence, leaving the order of the
    # others unchanged. Mismatching index candidates have no ordinal.
    for width in (6, 67, 521):
        rows = []
        values = []
        for i in range(width):
            value = (13 * i + 7) % 29
            rows.append(f"(sensor a {value} {value})")
            values.append(value)
            if i % 3 == 0:
                rows.append(f"(sensor a {value} {value + 1})")
            if i % 7 == 0:
                rows.append(f"(sensor b {value} {value})")
        values.reverse()
        rows.extend(("!(bind! &s (work:live (match &self (sensor a $v $v) $v)))",
                     "!(take &s 1 9)", "!(work:view &s)"))
        expected = ["()", "(Page () paused)", f"(Frontier 0 {width} 0 fifo 9)"]
        rng = random.Random(255 + width)
        for pos in [width // 2, width - 1, 0, 1, *[rng.randrange(width) for _ in range(8)]]:
            rows.append(f"!(let (InFlight $ticket $code) (index-atom (work:choices &s) {pos}) "
                        f"(work:select &s $ticket))")
            values.insert(0, values.pop(pos))
            expected.append("selected")
            rows.append("!(map-atom (work:choices &s) ($role $ticket $value) $value)")
            expected.append("(" + " ".join(map(str, values)) + ")")
        rows.extend(("!(take &s 2 2)", "!(work:view &s)", f"!(take &s {width})"))
        expected += [f"(Page ({values[0]} {values[1]}) more)",
                     f"(Frontier 2 {width - 2} 0 fifo 11)",
                     "(Page (" + " ".join(map(str, values[2:])) + ") complete)"]
        verify_differential(binary, f"indexed choices {width}", "\n".join(rows),
                            expected_stdout="".join(f"[{line}]\n" for line in expected))

    # Freeze an interior split with one result already delivered. A
    # subsequent permutation on the owner must leave the copy in the
    # promoted order, with both threes and without the delivered four.
    verify_differential(binary, "selected residual", """
        !(import! &self relay (stage-order))
        !(bind! &m (module:install (quote (Source
            (Record (= (lookup $key) (match &self (s $key $x) $x)))
            (Record (s a 2)) (Record (s a 3)) (Record (s a 3))
            (Record (s a 1)) (Record (s b 5)) (Record (s a 4))))))
        !(bind! &s (module:search &m (quote (lookup a))))
        !(take &s 1)
        !(bind! &ticket (let (InFlight $id $next) (index-atom (work:choices &s) 2) $id))
        !(work:select &s &ticket)
        !(work:select &s &ticket)
        !(bind! &copy (work:restore (work:freeze &s)))
        !(work:select &s (stage-order (fn n n) (work:choices &s)))
        !(take &s 8)
        !(take &copy 8)
    """, expected_stdout="[()]\n[()]\n[()]\n[(Page (4) more)]\n[()]\n[selected]\n[stale]\n"
                          "[()]\n[selected]\n[(Page (1 2 3 3) complete)]\n[(Page (3 1 3 2) complete)]\n")

    # A live query owns the original occurrence stream. A retained,
    # read-only search must first justify an edit to its space.
    verify_differential(binary, "live snapshot past edits", """
        (sensor a 1) (sensor a 2) (sensor a 3) (sensor b 9)
        !(bind! &s (work:live (match &self (sensor a $v) $v)))
        !(take &s 1 9)
        !(remove-atom &self (sensor a 2))
        !(add-atom &self (sensor a 77))
        !(work:view &s)
        !(take &s 1 1)
        !(take &s 2 2)
        !(work:view &s)
        !(take (search (match &self (sensor a $v) $v)) 10)
    """, expected_stdout="[()]\n[(Page () paused)]\n[()]\n[()]\n[(Frontier 0 3 0 fifo 9)]\n"
                          "[(Page (3) more)]\n[(Page (2 1) complete)]\n[(Frontier 3 0 0 fifo 12)]\n"
                          "[(Page (77 3 1) complete)]\n")
    verify_differential(binary, "retained read revalidation", """
        (sensor a 1) (sensor a 2) (sensor a 3)
        !(bind! &s (search (match &self (sensor a $v) $v)))
        !(take &s 1 9)
        !(add-atom &self (other 1))
        !(take &s 3)
        !(work:revalidate &s)
        !(take &s 1 1)
        !(add-atom &self (sensor a 77))
        !(work:revalidate &s)
        !(take &s 2 2)
        !(work:cancel &s)
    """, expected_stdout="[()]\n[(Page () paused)]\n[()]\n[invalidated]\n[revalidated]\n"
                          "[(Page (3) more)]\n[()]\n[invalidated]\n[invalidated]\n[cancelled]\n")
    verify_differential(binary, "cancel before later bodies", """
        (sensor a 1) (sensor a 2) (sensor a 3)
        !(bind! &r (work:live (match &self (sensor a $v) (let $_ (add-atom &self (seen $v)) $v))))
        !(work:schedule &r dfs)
        !(take &r 1)
        !(count (reify (match &self (seen $v) $v)))
        !(work:cancel &r)
        !(match &self (seen $v) $v)
    """, expected_stdout="[()]\n[dfs]\n[(Page (3) more)]\n[1]\n[cancelled]\n[3]\n")


def test_closed_destinations(binary: Path) -> None:
    source = """(= (glue nil $ys) $ys)
(= (glue (cell $x $xs) $ys) (cell $x (glue $xs $ys)))
!(let (cell 2 (cell 1 nil)) (glue $a $b) (Split $a $b))
!(let nil (glue $a $b) $a)
(= (trim z $x) $x)
(= (trim z $x) $x)
(= (trim (s $n) $x) (t (trim $n $x)))
!(let (t v) (trim $a $b) (Info $a $b))
(= (wrap $x) (K $x))
!(let (K 3) (wrap $x) $x)
!(let (D 3) (wrap $x) $x)
"""
    expected = (
        "[(Split (cell 2 (cell 1 nil)) nil), (Split (cell 2 nil) (cell 1 nil)), "
        "(Split nil (cell 2 (cell 1 nil)))]\n[nil]\n"
        "[(Info (s z) v), (Info (s z) v), (Info z (t v)), (Info z (t v))]\n[3]\n"
    )
    verify_differential(binary, "closed_outputs", source, expected_stdout=expected)
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "outputs.metta"
        path.write_text(source)
        for mode in ("", "CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PREPARED_PURE_REFERENCE"):
            flags = {"CETTA_PETTA_MACHINE_STATS": "1"}
            if mode:
                flags[mode] = "1"
            run = run_cetta(binary, path, flags)
            counts = re.findall(r"^PETTA_MACHINE_STATS transitions=[1-9].*? answers=(\d+)\b", run.stderr, re.M)
            want = [] if mode == "CETTA_PREPARED_PURE_REFERENCE" else ["3", "1", "4", "1", "0"]
            check(run.returncode == 0 and run.stdout == expected and counts == want,
                  f"closed outputs {mode or 'default'}: shared answer counts {counts}, {run.stdout!r}")


def test_eager_region_shared_machine_agreement(binary: Path) -> None:
    """Differential checks between Relay's shared-machine eager region and
    Relay's canonical evaluator (CETTA_PREPARED_PURE_REFERENCE=1), plus the
    canonical search machine (CETTA_OPEN_EQUATIONS_REFERENCE=1)."""
    cases: list[tuple[str, str, str | None]] = [
        (
            "rewritten_duplicate_unused_and_effectful_fields",
            """
(= (wrap $x) (K $x))
(= (through $x) (wrap $x))
!(let (K 7) (through $v) (got $v))
(= (twice $x) (D $x $x))
!(let (D a a) (twice $v) (got $v))
!(let (D a b) (twice $v) (got $v))
(= (forget $x $y) (K $x))
!(let (K a) (forget $v $w) (got $v))
!(let $x 1 (let $x 2 $x))
!(let (K b) (wrap $v) (add-atom &self (got $v)))
!(match &self (got $v) $v)
""",
            "[(got 7)]\n[(got a)]\n[(got a)]\n[2]\n[()]\n[b]\n",
        ),
        (
            "eager_amb_and_let_choices",
            """
(= (k 0) first)
(= (k 0) second)
!(amb (k 0) (k 2))
!(let $a (amb foo bar) (k 0))
!(let* (($a (k 0)) ($b (amb 5 6))) (p $a $b))
!(k (amb 0 0))
""",
            "[second, first, (k 2)]\n"
            "[second, first, second, first]\n"
            "[(p second 5), (p second 6), (p first 5), (p first 6)]\n"
            "[second, first, second, first]\n",
        ),
        (
            "eager_multimatch_order_duplicates_and_shadows",
            """
(edge a 1)
(edge a 3)
(edge a 3)
(edge a 4)
(= (fetch $x) (match &self (edge $x $y) (Hit $y)))
(= (k 0) one)
(= (k 0) two)
!(fetch a)
!(let $x (k 0) (let $x 99 $x))
!(let* (($x (k 0)) ($x 77)) $x)
!(match &self (edge a $x) (let $x 55 $x))
""",
            "[(Hit 4), (Hit 3), (Hit 3), (Hit 1)]\n"
            "[99, 99]\n"
            "[77, 77]\n"
            "[55, 55, 55, 55]\n",
        ),
        (
            "eager_relay_words_beside_choices",
            """
(= (k 0) 1)
(= (k 0) 2)
(fact 1)
(fact 2)
!(let $x (k 0) (if (== $x 1) (amb a b) c))
!(let $x (k 0) (run $x))
!(let $x (k 0) (fail))
!(let $x (k 0) (App (fn y (+ y 1)) $x))
!(match &self (fact $x) (amb $x 9))
!(let $x (k 0) (new $x 1))
!(let $x (k 0) (commit $x 1))
!(let $x (k 0) (propose $x))
!(let $x (k 0) (Fst (Pair $x 9)))
!(let $x (k 0) (Snd (Pair 9 $x)))
""",
            "[c, a, b]\n"
            "[2, 1]\n"
            "[3, 2]\n"
            "[2, 9, 1, 9]\n"
            "[1, 1]\n"
            "[unauthorized, unauthorized]\n"
            "[unauthorized, unauthorized]\n"
            "[2, 1]\n"
            "[2, 1]\n",
        ),
        (
            "eager_booleans_and_petta_builtins_as_data",
            """
(= (k 0) 1)
(= (k 0) 2)
(= (cmp $x) (< $x 2))
(= (cmp $x) (<= $x 1))
(= (cmp $x) (> $x 1))
(= (cmp $x) (>= $x 2))
(= (cmp $x) (== $x True))
!(cmp 1)
!(cmp 2)
!(let $x (k 0) (== (< $x 2) True))
!(let $x (k 0) (!= $x 1))
!(let $x (k 0) (argv $x))
!(let $x (k 0) (current-time))
!(let $x (k 0) (exists_file $x))
!(let $x (k 0) (format-time $x 1))
!(let $x (k 0) (random-int $x 1))
!(let $x (k 0) (random-float $x 1))
!(let $x (k 0) (min $x 1))
!(let $x (k 0) (max $x 1))
!(let $x (k 0) (Error $x bad))
""",
            "[False, False, False, True, True]\n"
            "[False, True, True, False, False]\n"
            "[False, True]\n"
            "[(!= 2 1), (!= 1 1)]\n"
            "[(argv 2), (argv 1)]\n"
            "[(current-time), (current-time)]\n"
            "[(exists_file 2), (exists_file 1)]\n"
            "[(format-time 2 1), (format-time 1 1)]\n"
            "[(random-int 2 1), (random-int 1 1)]\n"
            "[(random-float 2 1), (random-float 1 1)]\n"
            "[(min 2 1), (min 1 1)]\n"
            "[(max 2 1), (max 1 1)]\n"
            "[(Error 2 bad), (Error 1 bad)]\n",
        ),
        (
            "eager_undecided_if_and_stored_true_false_facts",
            """
(flag true)
(flag false)
(= (f $x) (if $x yes no))
(= (f $x) fallback)
(= (u 1) True)
(= (g $x) (if (u $x) yes no))
(= (g $x) alt)
(= (h $x $y) (if $x (let $z (+ $y 1) $z) $y))
(= (h $x $y) alt)
!(f foo)
!(f 2)
!(f true)
!(f True)
!(match &self (flag $v) (f $v))
!(g 1)
!(g 2)
!(h foo 5)
""",
            None,
        ),
        (
            "eager_undecided_arithmetic_errors_and_cross_type_eq",
            """
(= (mul $x) (* $x $x))
(= (mul $x) $x)
(= (bad $v2 $v3) (+ $v3 (* True a)))
(= (bad (s $v4) b) (== (if $v4 True $v4) $v4))
(= (eqi $x) (if (== (let $y $x True) 2) 1 (s $x)))
(= (eqi $x) (s a))
(= (eqb $x) (if (== (>= $x $x) (- $x $x)) $x (miss $x)))
(= (eqb $x) (let $y (if False $x $x) $x))
!(mul (p 1 b))
!(bad 3 b)
!(eqi a)
!(eqb 3)
!(eqb (s a))
""",
            None,
        ),
        (
            "eager_contextual_and_captured_stored_facts",
            """
(B 1 keep)
(B 1 skip)
(ctx (Contextual 0 (B 1 via-ctx)))
!(match &self (B 1 $x) $x)
!(bind! &dst (new-space))
!(add-atom &self (capture ($v) (Color $v)))
!(reflect (transform:commit-one &self (read (Color red)) Chosen &dst))
!(match &self (Color $v) $v)
""",
            "[via-ctx, skip, keep]\n[()]\n[()]\n[Chosen]\n[red]\n",
        ),
    ]

    for label, source, expected in cases:
        verify_differential(binary, label, source, expected_stdout=expected)
        with tempfile.TemporaryDirectory() as td:
            prog = Path(td) / f"{label}.metta"
            prog.write_text(source)
            ref = run_cetta(binary, prog, {"CETTA_PREPARED_PURE_REFERENCE": "1"})
            psm = run_cetta(binary, prog, {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"})
            check(
                psm.returncode == ref.returncode and psm.stdout == ref.stdout and not psm.stderr,
                f"{label}: open-equations-reference mismatch:\n"
                f"  psm: rc={psm.returncode} out={psm.stdout!r} err={psm.stderr!r}\n"
                f"  ref: rc={ref.returncode} out={ref.stdout!r}",
            )


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cetta",
        type=Path,
        default=ROOT / "cetta",
        help="Path to the CeTTa executable to verify",
    )
    args = parser.parse_args(argv)
    binary = args.cetta.resolve()
    check(binary.is_file(), f"CeTTa binary not found: {binary}")

    test_core_lists_and_activation(binary)
    test_nested_unmatched_and_unknowns(binary)
    test_code_valued_elements_and_quoted_programs(binary)
    test_shadowing_overrides_replacements_and_modules(binary)
    test_multiplicity_duplicates_effects_and_delimiters(binary)
    test_arithmetic_order_and_numeric_boundaries(binary)
    test_same_session_alternating_bodies_and_arities(binary)
    test_abt_binders_contextual_and_special_head_guards(binary)
    test_extra_ops_worlds_strategies_and_eviction(binary)
    test_bounded_reads(binary)
    test_stream_positions(binary)
    test_closed_destinations(binary)
    test_eager_region_shared_machine_agreement(binary)

    print(f"PASS: relay pure differential suite ({PASSED} checks passed)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
