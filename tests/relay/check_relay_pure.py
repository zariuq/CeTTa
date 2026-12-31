#!/usr/bin/env python3
"""Differential and adversarial verification for Relay's prepared pure path.

Every test program is checked against:
  1. Default accelerated Relay (CETTA_RELAY_PURE=1)
  2. Accelerated Relay with register bytecode only (CETTA_PREPARED_PURE_NATIVE=0)
  3. Relay with pure entry and automatic machine code off, shared search enabled
  4. Reference evaluator with shared search and automatic machine code off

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
    language: str = "relay",
    arguments: tuple[str, ...] = (),
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    for key in (
        "CETTA_RELAY_PURE",
        "CETTA_RELAY_PURE_DEBUG",
        "CETTA_PREPARED_PURE_REFERENCE",
        "CETTA_PREPARED_PURE_NATIVE",
        "CETTA_PREPARED_PURE_DEBUG",
        "CETTA_OPEN_EQUATIONS_REFERENCE",
        "CETTA_OPEN_EQUATIONS_DEBUG",
        "CETTA_OPEN_QUERY_BODIES",
        "CETTA_PETTA_WHOLE_CONSTANTS",
        "CETTA_OEM_COLLECT_STRESS",
        "CETTA_MAM_MEASURE_REFERENCE",
        "CETTA_MAM_FINITE_SCAN_REFERENCE",
        "CETTA_MAM_CHARGED_REFERENCE",
        "CETTA_PETTA_MACHINE_STATS",
    ):
        env.pop(key, None)
    env.update(extra_env)
    return subprocess.run(
        [str(binary), "--lang", language, *arguments, str(program_path)],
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
        ("canonical-flag", {"CETTA_RELAY_PURE": "0", "CETTA_PREPARED_PURE_NATIVE": "0"}),
        ("canonical-ref", {"CETTA_PREPARED_PURE_REFERENCE": "1", "CETTA_PREPARED_PURE_NATIVE": "0"}),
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

        # Only the reference switch also disables the shared search machine.
        ref = results["canonical-ref"]
        if expect_rc is not None:
            check(
                ref.returncode == expect_rc,
                f"{label}: canonical-ref rc={ref.returncode}, expected {expect_rc}; "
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
        "(= (tag $a $b) (cons-atom $b $a))",
        "(= (listed $f $xs) (foldl-atom $xs () $a $x ($f $a \"text\")))",
        "(= (paired $f $xs) (map-atom $xs $x ($f () (pair $x \"text\" 7 b))))",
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
        # A body that calls a function held in a variable and has constants of
        # its own, compiled once and used again by later queries.
        lines.append(f"!(listed tag (1 {k}))")
        expected.append('[("text" "text")]')
        lines.append(f"!(paired tag (1 {k}))")
        expected.append(f'[(((pair 1 "text" 7 b)) ((pair {k} "text" 7 b)))]')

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
    check_shared_answers(binary, "closed_outputs", source, expected, ["3", "1", "4", "1", "0"])

    # A missing input, or a call in the output, breaks the argument
    # that the variables in a successful split must denote closed data.
    verify_differential(binary, "open_and_computed_fields", """
(= (project $x $y) (K $x))
!(let (K 3) (project $a $b) (Pair $a $b))
(= (wrap $x) (K $x))
(= (K $x) (Y $x))
!(let (Y 3) (wrap $x) $x)
""")


def test_split_publication(binary: Path) -> None:
    """A closed destination gives one publication per cut, in the caller's order."""
    def cells(values: range) -> str:
        return "".join(f"(cell {n} " for n in values) + "nil" + ")" * len(values)

    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "cuts.metta"
        # Cross the limits for keeping a literal whole and for inspecting
        # a deep pattern. Use the actual workload at its published size.
        for n in (21, 22, 25, 63, 64, 100):
            xs = range(n, 0, -1)
            path.write_text("(= (join nil $y) $y)\n"
                            "(= (join (cell $a $x) $y) (cell $a (join $x $y)))\n"
                            f"!(let {cells(xs)} (join $a $b) (S $a $b))\n")
            source = ROOT / "benchmarks/relay/closed_splits.metta" if n == 25 else path
            cuts = [f"(S {cells(xs[:i])} {cells(xs[i:])})" for i in range(n + 1)]
            for language in ("relay", "petta"):
                expected = ("[" + ", ".join(reversed(cuts)) + "]\n" if language == "relay"
                            else "\n".join(cuts) + "\n")
                for flags in ({}, {"CETTA_OPEN_QUERY_BODIES": "0"},
                              {"CETTA_OEM_COLLECT_STRESS": "1", "CETTA_PETTA_WHOLE_CONSTANTS": "eager"}):
                    run = run_cetta(binary, source, {"CETTA_PETTA_MACHINE_STATS": "1", **flags},
                                    language=language, arguments=("--quiet",))
                    label = f"{language} {n} cells {flags}"
                    check(run.returncode == 0 and run.stdout == expected,
                          f"{label}: different ordered cuts {run.stdout[:120]!r} {run.stderr[:120]}")
                    if not flags:
                        stats = dict(re.findall(r"(\w+)=(\d+)", run.stderr))
                        check(stats.get("answers") == stats.get("transitions") == str(n + 1) and
                              stats.get("atom_copy_visible_variable_calls") == "0",
                              f"{label}: expected one transition per cut without exporting variables")

        # A long prefix of ordinary constructors does not make the tail
        # passive. The machine must still inspect the last field.
        deep = cells(range(72)).replace("nil", "(print! hit)")
        path.write_text("(= (glue nil $ys) $ys)\n"
                        "(= (glue (cell $x $xs) $ys) (cell $x (glue $xs $ys)))\n"
                        f"!(let {deep} (glue $a $b) (S $a $b))\n")
        runs = [run_cetta(binary, path, {"CETTA_PETTA_MACHINE_STATS": "1",
                                         "CETTA_OPEN_QUERY_BODIES": mode},
                          language="petta", arguments=("--quiet",)) for mode in ("0", "1")]
        transitions = [re.findall(r"^PETTA_MACHINE_STATS transitions=(\d+)", run.stderr, re.M)
                       for run in runs]
        check(all(run.returncode == 0 for run in runs) and runs[0].stdout == runs[1].stdout and
              transitions[0] == transitions[1] and len(transitions[0]) == 1 and
              int(transitions[0][0]) > 73, "a deep effect was admitted as plain data")


def test_split_observations(binary: Path) -> None:
    source = """(= (glue nil $ys) $ys)
(= (glue (cell $x $xs) $ys) (cell $x (glue $xs $ys)))
!(let (cell 2 (cell 1 nil)) (glue $a $b) Ok)
!(let (cell 2 (cell 1 nil)) (glue $a $b) (Pair tag $a))
!(let (cell 2 (cell 1 nil)) (glue $a $b) (Seen $b $b 7))
!(let (cell 2 (cell 1 nil)) (glue $a $b) 7)
!(let (cell 2 (cell 1 nil)) (glue $a $b) (Pair $a $b))
"""
    expected = """[Ok, Ok, Ok]
[(Pair tag (cell 2 (cell 1 nil))), (Pair tag (cell 2 nil)), (Pair tag nil)]
[(Seen nil nil 7), (Seen (cell 1 nil) (cell 1 nil) 7), (Seen (cell 2 (cell 1 nil)) (cell 2 (cell 1 nil)) 7)]
[7, 7, 7]
[(Pair (cell 2 (cell 1 nil)) nil), (Pair (cell 2 nil) (cell 1 nil)), (Pair nil (cell 2 (cell 1 nil)))]
"""
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "answers.metta"
        path.write_text(source)
        for flags, args in (({}, ()), ({"CETTA_PREPARED_PURE_REFERENCE": "1"}, ()),
                            ({}, ("--fuel", "600"))):
            run = run_cetta(binary, path, {"CETTA_PETTA_MACHINE_STATS": "1", **flags},
                            arguments=args, timeout=8)
            counts = re.findall(r"^PETTA_MACHINE_STATS transitions=\d+.*? answers=(\d+)\b",
                                run.stderr, re.M)
            check(run.returncode == 0 and run.stdout == expected and
                  counts == ([] if flags or args else ["3"] * 5),
                  f"split observations {flags} {args}: {counts} {run.stdout[:240]!r}")

        # A binder captures its argument. An equation for the previously
        # passive constructor changes its meaning on the next query.
        path.write_text("""(= (pack $n) (K $n))
!(let (K 3) (pack $x) (Fst (Pair $x 9)))
!(let (K 3) (pack $x) (Lam $x))
!(let (K 3) (pack $x) (Pair $x))
!(let (K 3) (pack $x) (App $x 8))
(= (Pair $a $b) (Swapped $b $a))
!(let (K 3) (pack $x) (Pair $x 9))
(= (Mark $x) (+ $x 1))
!(let (K 3) (pack $x) (Mark $x))
""")
        run = run_cetta(binary, path, {"CETTA_PETTA_MACHINE_STATS": "1"})
        check(run.returncode == 0 and "PETTA_MACHINE_STATS" not in run.stderr and
              run.stdout == "[3]\n[(Closure (Env 3) (Lam (Lam (idx 1))))]\n"
                            "[(Pair 3)]\n[(App 3 8)]\n[(Swapped 9 3)]\n[4]\n",
              f"admitted an active answer field: {run.stdout!r} {run.stderr[:140]}")


def test_inverse_clauses(binary: Path) -> None:
    """Keep clause order, repeated slots, discarded fields and open answers observable."""
    base = "(= (rev n $y) $y)"
    step = "(= (rev (C $x $xs) $y) (C $x (rev $xs $y)))"
    swap = "(= (rev (C $x $xs) $y) (C $x (rev $y $xs)))"
    programs = (
        (base, step), (base, base, step), (base, "(= (rev m $y) $y)", swap),
        ("(= (rev $x $x) (T $x))", "(= (rev $y $x) (C $x $y))"),
        ("(= (rev a b) (Z))", "(= (rev $x $y) (C $y $x))"),
        ("(= (rev $x $y) (C $x $y))", step),
        ("(= (rev a $y) (T $y))", "(= (rev (T $x) $y) (C $y $x))"),
        ("(= (rev n $x) (T $x))", step), ("(= (rev z $y) (T $y))", swap),
        ("(= (rev $x $y) (C $x $x))", "(= (rev (C $x $xs) $y) (C $x $y))"),
        ("(= (rev (K $x $x) m) (T $x))", "(= (rev m (K $x $x)) (T $x))"),
    )
    targets = ("m", "n", "(C m n)", "(C n n)", "(C m (C n n))", "(T n)", "(N 3)",
               "(C (N 7) n)", "(C (C n m) (C n m))", "(C n (T m))")
    outputs = ("$a", "$b", "(Show $a $b)", "(Show $b $a $a)", "Ok", "7",
               "(Pair $a $b)", "(Result $b 3)", "(Pair tag $a)")
    queries = [f"!(let {t} (rev $a $b) {o})" for t in targets for o in outputs]
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "inverse.metta"
        for program in programs:
            for clauses in (program, program[::-1]):
                path.write_text("\n".join([*clauses, *queries]) + "\n")
                ref = run_cetta(binary, path, {"CETTA_PREPARED_PURE_REFERENCE": "1"})
                check(ref.returncode == 0 and bool(ref.stdout), f"{clauses}: {ref.stderr[:120]}")
                for flags in ({}, {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"},
                              {"CETTA_OPEN_QUERY_BODIES": "0"}, {"CETTA_OEM_COLLECT_STRESS": "1"}):
                    run = run_cetta(binary, path, flags)
                    check(run.returncode == 0 and run.stdout == ref.stdout and run.stderr == ref.stderr,
                          f"inverse observation mismatch {clauses} {flags}: {run.stderr[:140]}")


def test_fresh_constructor_fields(binary: Path) -> None:
    # Keep both occurrences of the same answer and all nine combinations.
    # A repeated field tests equality. A shadowing field gets its own slot.
    source = """(= (choices demo) (Cut 1 11))
(= (choices demo) (Other 2 22))
(= (choices demo) (Cut 1 11))
(= (choices demo) (Cut 3 33))
!(let (Cut $a $b) (choices demo) (Answer $b $a))
!(let* (((Cut $a $b) (choices demo)) ($c (+ $a $b))) (Answer $a $c))
!(let (Missing $a $b) (choices demo) (Answer $a $b))
!(let (Cut $a $a) (choices demo) $a)
!(let $a 100 (let (Cut $a $b) (choices demo) (Answer $a $b)))
!(let (Cut $a $b) (choices demo) (let (Cut $c $d) (choices demo) (Seen $a $c)))
"""
    expected = (
        "[(Answer 33 3), (Answer 11 1), (Answer 11 1)]\n"
        "[(Answer 3 36), (Answer 1 12), (Answer 1 12)]\n"
        "[(Answer 3 33), (Answer 1 11), (Answer 1 11)]\n"
        "[" + ", ".join(f"(Seen {x} {y})" for x in (3, 1, 1) for y in (3, 1, 1)) + "]\n"
    )
    check_shared_answers(binary, "fresh_fields", source, expected, ["3", "3", "0", "3", "9"])


def check_shared_answers(binary: Path, label: str, source: str, expected: str,
                         answers: list[str]) -> None:
    verify_differential(binary, label, source, expected_stdout=expected)
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "outputs.metta"
        path.write_text(source)
        for mode in ("", "CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PREPARED_PURE_REFERENCE"):
            flags = {"CETTA_PETTA_MACHINE_STATS": "1"}
            if mode:
                flags[mode] = "1"
            run = run_cetta(binary, path, flags)
            counts = re.findall(r"^PETTA_MACHINE_STATS transitions=[1-9].*? answers=(\d+)\b", run.stderr, re.M)
            want = [] if mode == "CETTA_PREPARED_PURE_REFERENCE" else answers
            check(run.returncode == 0 and run.stdout == expected and counts == want,
                  f"{label} {mode or 'default'}: shared answer counts {counts}, {run.stdout!r}")


def test_closed_calls_in_choices(binary: Path) -> None:
    verify_differential(binary, "closed_value_observers", """
(= (shift $x) (+ $x 10))
!(reflect (collapse (amb (shift 1) (shift 1) (shift 2))))
!(case (amb 0 (shift 3) 2) ((0 zero) (13 (shift 9)) ($_ (empty))))
!(case (empty) ((Empty (shift 2)) ($_ miss)))
!(work:once (amb (shift 5) (add-atom &self (skipped yes))))
!(match &self (skipped $x) $x)
!(superpose ((shift 1) (shift 3) (shift 1)))
""", expected_stdout="[12, 11, 11]\n[zero, 19]\n[12]\n[15]\n[11, 13, 11]\n")
    verify_differential(binary, "sequence_observers", """
!(reflect (collapse (map-atom (3 1 3) $v (+ $v 5))))
!(case (foldl-atom (1 2 3) 0 $acc $v (+ $acc $v)) ((6 hit) ($_ miss)))
!(superpose ((filter-atom (1 2 3 2) $v (> $v 1)) (map-atom (4 5) $v (+ $v 1))))
""", expected_stdout="[(8 6 8)]\n[hit]\n[(2 3 2), (5 6)]\n",
        check_debug=lambda err: err.count("relay-pure: compiled iterate") == 4,
        debug_desc="four prepared sequence bodies inside collectors, cases and alternatives")
    # A missing head and a selected empty body have different meanings
    # even under a constructor returned from a recursive call.
    verify_differential(binary, "partial_recursive_call", """
(= (source row) Nil)
(= (source row) (Cons 1 Nil))
(= (source row) unknown)
(= (source row) (Cons 2 unknown))
(= (source row) (Cons 3 (Cons 4 Nil)))
(= (walk Nil) End)
(= (walk (Cons $x $xs)) (Node $x (walk $xs)))
(= (optional Nil) (empty))
(= (optional (Cons $x $xs)) (Node $x (optional $xs)))
(= (run-walk $s) (let $item (source $s) (At $item (walk $item))))
(= (run-opt $s) (let $item (source $s) (Seen $item (optional $item))))
!(run-walk row)
!(run-opt row)
""", expected_stdout=(
        "[(At (Cons 3 (Cons 4 Nil)) (Node 3 (Node 4 End))), "
        "(At (Cons 2 unknown) (Node 2 (walk unknown))), (At unknown (walk unknown)), "
        "(At (Cons 1 Nil) (Node 1 End)), (At Nil End)]\n"
        "[(Seen (Cons 2 unknown) (Node 2 (optional unknown))), (Seen unknown (optional unknown))]\n"
    ))
    verify_differential(binary, "undecided_in_choice", """
(= (values in) 0)
(= (values in) 1)
(= (values in) 2)
(= (choices in) True)
(= (choices in) False)
(= (choices in) unknown)
(= (rec $n) (if (== $n 0) 0 (+ 1 (rec (- $n 1)))))
(= (branch $x $n) (if $x (rec $n) empty-value))
(= (outer $s) (let $n (values $s) (let $x (choices $s) (Row $n (branch $x $n)))))
!(outer in)
""", expected_stdout="[" + ", ".join(
        f"(Row {n} {value})" for n in (2, 1, 0)
        for value in (f"(if unknown (rec {n}) empty-value)", "empty-value", str(n))) + "]\n")

    # Keep the caller fixed. After the last edit the answers still
    # coincide, but there must be one visit per recursive step again.
    program = """(= (source row) 2)
(= (source row) 2)
(= (source row) 3)
(= (leaf $x) (+ $x 1))
(= (sum-of $n) (if (== $n 0) 0 (+ (leaf $n) (sum-of (- $n 1)))))
(= (run-sum $s) (let $n (source $s) (score $n (sum-of $n))))
!(run-sum row)
!(add-atom &self unrelated)
!(run-sum row)
!(remove-atom &self (= (leaf $x) (+ $x 1)))
!(add-atom &self (= (leaf $x) (+ $x 2)))
!(run-sum row)
!(remove-atom &self (= (leaf $x) (+ $x 2)))
!(add-atom &self (= (leaf $x) (let $u (add-atom &self (visited $x)) (+ $x 2))))
!(run-sum row)
!(match &self (visited $x) $x)
"""
    first = "[(score 3 9), (score 2 5), (score 2 5)]\n"
    later = "[(score 3 12), (score 2 7), (score 2 7)]\n"
    expected = first + "[()]\n" + first + "[()]\n" * 2 + later + "[()]\n" * 2 + later
    expected += "[1, 2, 1, 2, 1, 2, 3]\n"
    verify_differential(binary, "revised_recursive_callee", program, expected_stdout=expected)
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "recursive.metta"
        path.write_text(program)
        for enabled, want in (("1", [3, 3, 3, 10]), ("0", [10] * 4)):
            run = run_cetta(binary, path, {"CETTA_RELAY_PURE": enabled,
                                           "CETTA_OPEN_EQUATIONS_DEBUG": "calls:sum-of"})
            calls = [int(n) for n in re.findall(r"^open-equations body calls: sum-of=(\d+)$",
                                                 run.stderr, re.M)]
            check(run.returncode == 0 and run.stdout == expected and calls == want,
                  f"recursive callee {enabled}: {calls!r}, {run.stdout!r}, {run.stderr!r}")


def test_installed_equations(binary: Path) -> None:
    """Keep the caller's names, closed bags and fair pages distinct."""
    path = Path(__file__).with_name("installed_equations.metta")
    expected = (
        "[(Answers (1 11 11))]\n[(Answers (8 20))]\n[(Answers (1 11 11))]\n"
        "[(outer 10), (outer 10)]\n[90]\n[(Fault ReadOnlyCollection)]\n[(Answers ())]\n"
        "[(Answers (&role (w 10)))]\n[(result 42 90)]\n"
        "[(Page () paused)]\n[(Page (11) more)]\n[(Page (11 1) complete)]\n"
        "[(Page () paused)]\n[(Page ((Answers (1 11 11))) complete)]\n[cancelled]\n"
    )
    for mode, args, visits in (
        ({}, (), [3, 2, 3, 0]),
        ({"CETTA_OEM_COLLECT_STRESS": "1"}, (), [3, 2, 3, 0]),
        ({"CETTA_OPEN_EQUATIONS_REFERENCE": "1"}, (), []),
        ({"CETTA_PREPARED_PURE_REFERENCE": "1"}, (), []),
        ({}, ("--fuel", "10000"), []),
    ):
        result = run_cetta(binary, path, dict(mode, CETTA_OPEN_EQUATIONS_DEBUG="calls:w"),
                           arguments=("--quiet", *args))
        check(result.returncode == 0 and result.stdout == expected and
              result.stderr.splitlines() == [f"open-equations body calls: w={n}" for n in visits],
              f"module isolation {mode} {args}: {result.stdout} {result.stderr}")


def test_charged_module_reads(binary: Path) -> None:
    """A read crossing a page boundary owes the complete original debit."""
    source = Path(__file__).with_name("charged_queries.metta").read_text()
    prefix = source.split("!(bind! &work", 1)[0]
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "charged.metta"

        def run(code: str, *, log=False, reference=False, canonical=False):
            path.write_text(code)
            flags = {"CETTA_MAM_CHARGED_REFERENCE": str(int(reference))}
            if log:
                flags["CETTA_OPEN_EQUATIONS_DEBUG"] = "charged:weigh"
            if canonical:
                flags["CETTA_PREPARED_PURE_REFERENCE"] = "1"
            p = run_cetta(binary, path, flags, arguments=("--quiet",))
            check(not p.returncode and (log or not p.stderr), f"metered read {p.stderr[:320]}")
            return p.stdout, p.stderr.splitlines()

        def trace(code: str, events: list[str]):
            out, log = run(code, log=True)
            plain, evaluations = run(code, log=True, reference=True)
            canonical, _ = run(code, canonical=True)
            check(out == plain == canonical, f"metered read changed {out[:280]} / {plain[:280]}")
            debits = [line.rsplit(" ", 1)[-1] for line in evaluations]
            check(len(events) == len(debits) and
                  all(n.isdigit() and int(n) > 0 for n in debits) and
                  evaluations == [f"module charge: evaluated {n}" for n in debits] and
                  log == [f"module charge: {event} {n}" for event, n in zip(events, debits)],
                  f"wrong debit or call count {log} / {evaluations}, wanted {events}")
            return out

        once = ["evaluated", "reused", "reused", "reused"]
        out = trace(source, once)
        views = [int(n) for n in re.findall(r"\(Frontier \d+ \d+ 0 dfs (\d+)\)", out)]
        check(len(views) == 4 and "[moved]" in out and out.count("(At 2 5)") == 2,
              f"transfer lost repeated row: {out}")
        trace(source.replace("dfs", "fifo"), once)
        idle = source.split("!(take &work", 1)[0]
        stopped = trace(idle + "!(take &work 0 0) !(work:cancel &work)", [])
        check(stopped.endswith("[(Page () more)]\n[cancelled]\n"),
              f"zero demand computed a score: {stopped}")
        no_rows = trace(source.replace("(amb 1 2 2 3)", "(empty)"), [])
        check("(At " not in no_rows and "(Page () complete)" in no_rows,
              f"empty producer returned a score: {no_rows}")
        # One more than the exact price, plus every shorter allowance.
        second = views[2] - views[1]
        check(second > 1, f"missing nested work {views}")
        for begin in range(0, second + 2, 32):
            budgets = range(begin, min(begin + 32, second + 2))
            code = prefix + "".join(f"!(inspect-row {n})\n" for n in budgets)
            got, _ = run(code)
            ref, _ = run(code, reference=True)
            check(got == ref and len(got.splitlines()) == len(budgets),
                  f"changed frontier, choices, suffix or debit for {budgets}: {got[:270]}")
        # A change in the input, module instance, operation or owner must
        # not inherit a number from the previous observation.
        trace(source.replace("(probe $i 3)", "(probe $i $i)"),
              ["evaluated", "evaluated", "reused", "evaluated"])
        changed = prefix + """
!(bind! &other (module:install (quote (Source
    (Record (= (weigh $k) (+ $k 100)))
    (Record (= (plus-two $k) (+ $k 2)))))))
!(bind! &job (work:live (let* (($a (module:query &calc (quote (weigh 3))))
                              ($b (module:query &other (quote (weigh 3))))
                              ($c (module:query &other (quote (plus-two 3))))
                              ($d (module:query &other (quote (weigh 3)))))
                         (values $a $b $c $d))))
!(take &job 2 100000)
"""
        got = trace(changed, ["evaluated"] * 3)
        check("(values (Answers (5)) (Answers (103)) (Answers (5)) (Answers (103)))" in got,
              f"mixed module cells: {got}")
        trace(source + source[source.index("!(bind! &work"):], once * 2)
        for extra in ("(Record (= (weigh $k) 5))",
                      "(Record (= (weigh $k) (match &self (x $n) $n)))"):
            trace(source.replace("(Record (= (cost $m)", extra + "\n    (Record (= (cost $m)"), [])


def test_measured_calls(binary: Path) -> None:
    """Compare actual calls and ordered answers with the same law disabled."""
    source = (ROOT / "benchmarks/relay/rotation.metta").read_text()
    revisions = Path(__file__).with_name("rotation_revisions.metta").read_text()
    fast = source.replace("(cost (+ 19 $n))", "(+ 1 $n)")
    for lang in ("relay", "petta"):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "rows.metta"

            def observe(code, active, original, head="weigh"):
                path.write_text(code)
                flags = {"CETTA_OPEN_EQUATIONS_DEBUG": f"calls:{head}"}
                run = run_cetta(binary, path, flags, language=lang)
                ref = run_cetta(binary, path, dict(flags, CETTA_MAM_MEASURE_REFERENCE="1"),
                                language=lang)
                check(not run.returncode and not ref.returncode and run.stdout == ref.stdout,
                      f"{lang}: changed row observations {run.stdout[:240]} {ref.stdout[:240]}")
                for proc, counts in ((run, active), (ref, original)):
                    got = re.findall(rf"^open-equations body calls: {head}=([0-9]+)$",
                                     proc.stderr, re.M)
                    check(list(map(int, got)) == counts,
                          f"{lang}: expected {counts}, got {proc.stderr[:300]} {code[-240:]}")
                return run.stdout

            def scores(out):
                return [(int(i), int(x)) for i, x in re.findall(r"\(At (\d+) (\d+)\)", out)]

            def order(n):
                return range(n, -1, -1) if lang == "relay" else range(n + 1)

            check(scores(observe(source, [1], [4])) == [(i, 17711) for i in order(3)],
                  f"{lang}: wrong scores")
            for n in (0, 1, 4, 32, 192):
                out = observe(fast.replace("(cells 3)", f"(cells {n})"), [1], [n+1])
                check(scores(out) == [(i, n+1) for i in order(n)], f"{lang}: cut positions {n}")
            # A different spelling and two different occurrences of each
            # piece both admit the same reasoning.
            renamed = fast.replace("Cut ", "Slice ").replace("Cons ", "Node ").replace(
                "Nil", "End").replace("weigh ", "report ").replace("join-lists ", "glue ")
            observe(renamed, [1], [4], "report")
            twice = fast.replace("(join-lists $r $l)",
                                 "(join-lists (join-lists $r $l) (join-lists $l $r))")
            check(scores(observe(twice, [1], [4])) == [(i, 7) for i in order(3)],
                  f"{lang}: incorrect slope")
            empty = fast.replace("(let (Cut $l $r) (cuts $xs)\n     (At",
                                 "(let (NoCut $l $r) (cuts $xs)\n     (At")
            check(not scores(observe(empty, [0], [0])), f"{lang}: demanded absent score")
            observe(fast.replace("(Cut (Cons $x $l) $r)", "(Cut $l $r)"), [4], [4])
            observe(fast.replace("(+ 1 (len $xs))", "(+ 2 (len $xs))"), [4], [4])
            choices = fast.replace("!(measure-cuts", "(= (weigh 3) 4)\n!(measure-cuts")
            check(len(scores(observe(choices, [4], [4]))) == 8, f"{lang}: discarded choices")
            # The same operation also sees a varying argument at another
            # site. The one-call permission must not follow the name.
            second = fast.replace("(At (len $l)", "(At (weigh (len $l))")
            check(scores(observe(second, [5], [8])) == [(i+1, 4) for i in order(3)],
                  f"{lang}: crossed call sites")
            row = "(= (cuts (Cons $x $xs)) (Cut Nil (Cons $x $xs)))"
            repeated = fast.replace(row, row + "\n" + row)
            check(scores(observe(repeated, [1], [7])) ==
                  [(i, 4) for i in order(3) for _ in range(1 if i == 3 else 2)],
                  f"{lang}: coalesced equal cuts")
            sizes = fast + "\n!(measure-cuts (cells 0))\n!(measure-cuts (cells 6))"
            check(scores(observe(sizes, [1, 1, 1], [4, 1, 7])) ==
                  [(i, n+1) for n in (3, 0, 6) for i in order(n)],
                  f"{lang}: shared a score between cursors")
            # Relay returns to its general evaluator for the writing helper.
            writes = [4] if lang == "petta" else []
            effect = fast.replace("(+ 1 $n)", "(let $u (add-atom &self (touch)) (+ 1 $n))")
            effect += "\n!(match &self (touch) seen)"
            check(observe(effect, writes, writes).count("seen") == 4,
                  f"{lang}: sharing skipped a callee effect")
            out = observe(fast + "\n" + revisions, [1, 1, 4, 1] + writes, [4]*4 + writes)
            check(out.count("seen") == 4 and len(scores(out)) == 20,
                  f"{lang}: missing effect or row after editing the helper")
            # Only the outer score may be retained when its input is
            # independent of the current pair. The operand still runs.
            outer = fast.replace("(len (rotate $l $r))", "(total $xs)").replace(
                "!(measure-cuts", "(= (total Nil) 0)\n"
                "(= (total (Cons $x $xs)) (+ $x (total $xs)))\n!(measure-cuts")
            more_inputs = outer + "\n!(measure-cuts (Cons 1 (Cons 1 (Cons 1 Nil))))"
            check(scores(observe(more_inputs, [1, 1], [4, 4])) ==
                  [(i, s) for s in (7, 4) for i in order(3)], f"{lang}: different lists of one size")
            mixed = outer.replace("(At (len $l)", "(At (weigh (len $l))")
            check(scores(observe(mixed, [5], [8])) == [(i+1, 7) for i in order(3)],
                  f"{lang}: reused a second call site")
            none = outer.replace("(let (Cut $l $r) (cuts $xs)\n     (At",
                                 "(let (NoCut $l $r) (cuts $xs)\n     (At")
            check(not scores(observe(none, [0], [0])), f"{lang}: unused score ran")
            choice = outer.replace("(weigh (total $xs))", "(weigh (pick $xs))")
            def picking(values):
                rows = "".join(f"(= (pick $ys) {v})\n" for v in values)
                return choice.replace("!(measure-cuts", rows + "!(measure-cuts")

            check(scores(observe(picking([2, 2]), [1], [8])) ==
                  [(i, 3) for i in order(3) for _ in range(2)], f"{lang}: lost identical choices")
            # Only the second occurrence is saved. The mismatch retires
            # this site's permission for the rest of the cursor.
            changed = [2, 2, 3, 2, 2]
            check(scores(observe(picking(changed), [19], [20])) ==
                  [(i, v+1) for i in order(3) for v in changed], f"{lang}: reused after operand change")
            observe(picking([2.5]), writes, writes)
            varied = picking([3]).replace("!(measure-cuts", "(= (weigh 3) 42)\n!(measure-cuts")
            check(len(scores(observe(varied, [4], [4]))) == 8,
                  f"{lang}: erased one of the score's alternatives")
            effectful = picking(["(let $t (add-atom &self touched) (total $ys))"])
            effectful += "\n!(match &self touched seen)"
            counts = [1] if lang == "petta" else []
            check(observe(effectful, counts, writes).count("seen") == 4,
                  f"{lang}: skipped a read of the operand")

            for body, expected in ((fast, 4), (outer, 7)):
                path.write_text(body)
                # A request to measure the machine's representation observes
                # the dispatches. Knowing the equation does not erase them.
                measured = run_cetta(binary, path, {"CETTA_PETTA_MACHINE_STATS": "1",
                                     "CETTA_OPEN_EQUATIONS_DEBUG": "calls:weigh"}, language=lang)
                check(measured.returncode == 0 and
                      scores(measured.stdout) == [(i, expected) for i in order(3)] and
                      "open-equations body calls: weigh=4" in measured.stderr,
                      f"{lang}: changed the observed work")
                for fuel in (1, 43, 20000):
                    flags = {"CETTA_OPEN_EQUATIONS_DEBUG": "measure"}
                    args = ("--fuel", str(fuel))
                    run = run_cetta(binary, path, flags, language=lang, arguments=args)
                    ref = run_cetta(binary, path, dict(flags, CETTA_MAM_MEASURE_REFERENCE="1"),
                                    language=lang, arguments=args)
                    check((run.returncode, run.stdout, run.stderr) ==
                          (ref.returncode, ref.stdout, ref.stderr) and
                          "measure: reused" not in run.stderr and
                          (bool(scores(run.stdout)) if fuel == 20000 else "fuel-exhausted" in run.stderr),
                          f"{lang}: altered metered observation at {fuel}")


def test_finite_scan(binary: Path) -> None:
    """Compare indexed guards to the same full programs with indexing disabled."""
    source = Path(__file__).with_name("finite_scan.metta").read_text()
    stateful = Path(__file__).with_name("finite_scan_rows.metta").read_text()
    queens = (ROOT / "examples/relay/queens.metta").read_text()
    for lang in ("relay", "petta"):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "guard.metta"

            def observe(code, *, indexed=True, wide=False, flags=None, error=False):
                path.write_text(code)
                env = {"CETTA_OPEN_EQUATIONS_DEBUG": "finite-scan", **(flags or {})}
                run = run_cetta(binary, path, env, language=lang)
                ref = run_cetta(binary, path, dict(env, CETTA_MAM_FINITE_SCAN_REFERENCE="1"),
                                language=lang)
                check(run.returncode == ref.returncode and bool(run.returncode) == error and
                      run.stdout == ref.stdout and (not error or run.stderr == ref.stderr),
                      f"{lang}: changed guard answers {run.stdout[:240]} {ref.stdout[:240]}")
                check("finite-scan:" not in ref.stderr and
                      (indexed is None or
                       ("finite-scan: indexed" in run.stderr) == indexed and
                       ("finite-scan: reused" in run.stderr) == indexed) and
                      ("finite-scan: outside window" in run.stderr) == wide,
                      f"{lang}: wrong scan decision {run.stderr[:240]} {code[-170:]}")
                return run

            edits = observe(source, wide=True)
            check(edits.stdout.count("(answer 0 extra)") == 2 and
                  edits.stderr.count("finite-scan: indexed") == 5 and
                  edits.stderr.count("finite-scan: reused") == 20,
                  f"{lang}: lost a repeated witness or used a stale guard")
            first = source.split("!(ask (link 0", 1)[0]
            for lo in (-(1 << 63), -53, (1 << 63) - 64):
                result = observe(first.replace(" 63", f" {lo+63}").replace(" 0", f" {lo}"))
                hits = re.findall(r"\(answer (-?\d+) (?:True|true)\)", result.stdout)
                check(sorted(map(int, hits)) == [lo, lo, lo + 63],
                      f"{lang}: window starting at {lo} changed {hits}")
            observe(first.replace("(link 63 (link 0 end))",
                                  "(link 9223372036854775807 (link -9223372036854775808 end))"),
                    indexed=False, wide=True)
            shifted = observe(stateful)
            check(shifted.stderr.count("finite-scan: indexed") == 6 and
                  shifted.stderr.count("finite-scan: reused") == 24 and
                  shifted.stdout.count("(answer 3 ") == 12,
                  f"{lang}: changed initial state or repeated candidate")
            observe(queens)
            observe(queens, indexed=False, flags={"CETTA_PETTA_MACHINE_STATS": "1"})
            observe(queens.replace("(or (or", "(and (or").replace("8 8 nil", "4 4 nil"),
                    indexed=False)
            observe(stateful.replace("(miss (+ $d -2)", "(miss (+ $d $q)"), indexed=False)
            observe(stateful.replace("(* $d $x)", "(* $q $x)"), indexed=False)
            observe(stateful.replace(" end)", " open)"), indexed=False)
            # With an inert tail, no suffix can be indexed. PeTTa reports
            # an arithmetic error where Relay leaves the operation open.
            observe(re.sub(r"\(link [45] end\)", "(link unknown open)", stateful),
                    indexed=False, error=lang == "petta")
            # The rest of the list, behind the item outside the window, may be indexed.
            observe(stateful.replace("link 3", "link 9223372036854775807"),
                    indexed=None, wide=True)


def test_eager_region_shared_machine_agreement(binary: Path) -> None:
    """Differential checks between Relay's shared-machine eager region and
    Relay's canonical evaluator (CETTA_PREPARED_PURE_REFERENCE=1), plus the
    canonical search machine (CETTA_OPEN_EQUATIONS_REFERENCE=1)."""
    # A Boolean in a recursive guard must not eject the enclosing search.
    # Check entry separately from the detailed board oracle in conformance.
    queens = (ROOT / "examples/relay/queens.metta").read_text()
    check_shared_answers(
        binary, "boolean_guard", queens.replace("!(place 8 8 nil)", "!(place 4 4 nil)"),
        "[(cell 3 (cell 1 (cell 4 (cell 2 nil)))), "
        "(cell 2 (cell 4 (cell 1 (cell 3 nil))))]\n", ["2"],
    )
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
            "eager_booleans_keep_all_products",
            """
(= (coin 0) True)
(= (coin 0) False)
(= (combine $x $y) (result (or $x $y) (and $x $y) (xor $x $y)))
!(combine (coin 0) (coin 0))
!(let $x (coin 0) (or $x (coin 0)))
!(let $x (coin 0) (if (and (== $x True) (or (== 1 1) (== 2 3))) a b))
!(let $x (coin 0) (or True (empty)))
!(let $x (coin 0) (and False (empty)))
""",
            "[(result False False False), (result True False True), "
            "(result True False True), (result True True False)]\n"
            "[False, True, True, True]\n[b, a]\n",
        ),
        (
            "eager_booleans_unknowns_errors_and_edits",
            """
(= (coin 0) True)
(= (coin 0) False)
(= (combine $x $y) (result (or $x $y) (and $x $y) (xor $x $y)))
!(combine (coin 0) 3)
!(combine (coin 0) unknown)
!(let $x (coin 0) (let $y (add-atom &self (seen $x)) (or $x unknown)))
!(match &self (seen $x) $x)
""",
            None,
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
    test_split_publication(binary)
    test_split_observations(binary)
    test_inverse_clauses(binary)
    test_fresh_constructor_fields(binary)
    test_closed_calls_in_choices(binary)
    test_installed_equations(binary)
    test_charged_module_reads(binary)
    test_measured_calls(binary)
    test_finite_scan(binary)
    test_eager_region_shared_machine_agreement(binary)

    print(f"PASS: relay pure differential suite ({PASSED} checks passed)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
