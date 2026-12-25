#!/usr/bin/env python3
"""Comprehensive verification and benchmark suite for lib_ast and langdef/ast.

Covers all four CeTTa execution lanes:
  - --lang he
  - --lang petta
  - --lang he --profile extended
  - --lang petta --profile extended

Checks:
  1. Positive tests for all AST constructors, algebraic combinators, operations, and laws.
  2. Capture-avoidance, shift-underflow, and shadowing traps across lambda, mlambda, and subst.
  3. Hostile fail-closed refusal tests (validate, admit, admit-core, underflow, maps/sets, BNF, tcalc).
  4. Canonical BNF lossless round-trip (including fvar), native ABT named-binding bridge, and sealed tcalc forms.
  5. Backtracking isolation under superpose, exact-== inert-element dedup, buckets/groups, and map spaces.
  6. Authored GSLT deterministic-equation oracle vs fast path equivalence + determinism.
  7. Live performance benchmarks: ast:dedup-fast vs O(n^2) dedup, linear vs append traversal,
     and O(1) immutable hash map vs O(n) association lookup.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_CETTA = ROOT / "cetta"

LANES = [
    ("he-base", ["--lang", "he"]),
    ("petta-base", ["--lang", "petta"]),
    ("he-extended", ["--lang", "he", "--profile", "extended"]),
    ("petta-extended", ["--lang", "petta", "--profile", "extended"]),
]

CHECK_RE = re.compile(r'\(CHECK "([^"]+)" (PASS|FAIL)\)')
EXPECTED_ID_RE = re.compile(
    r'\((?:ast-test:check(?:-det)?|oracle-eq-term\s+\$oracle)\s+"([^"]+)"'
)


def lane_imports(lane_name: str, modules: list[str]) -> str:
    is_petta = lane_name.startswith("petta")
    lines = []
    for mod in modules:
        if is_petta:
            lines.append(f"!(import! &self (library {mod}))")
        else:
            lines.append(f"!(import! &self {mod})")
    return "\n".join(lines)


def run_metta(
    cetta: Path, lane_args: list[str], code: str, timeout: int = 120
) -> tuple[str, str, list[str], float]:
    with tempfile.NamedTemporaryFile("w", suffix=".metta", delete=False) as tf:
        tf.write(code)
        script = Path(tf.name)
    try:
        t0 = time.perf_counter()
        proc = subprocess.run(
            [str(cetta), *lane_args, str(script)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        dt = time.perf_counter() - t0
    finally:
        script.unlink(missing_ok=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"cetta {' '.join(lane_args)} failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    lines = []
    for raw in proc.stdout.splitlines():
        s = raw.strip()
        if not s or s in ("[()]", "true", "()"):
            continue
        if s.startswith("[") and s.endswith("]"):
            s = s[1:-1]
        lines.append(s)
    return proc.stdout, proc.stderr, lines, dt


SUITE_BODY = r'''
(= (ok-flag $b) (if $b PASS FAIL))
(= (ast-test:check $name $b) (CHECK $name (ok-flag $b)))
(= (ast-test:check-det $name $expr $expected)
   (let $ans (collapse $expr)
     (CHECK $name (ok-flag (and (== (size-atom $ans) 1) (== (car-atom $ans) $expected))))))

; ---- Fixture ASTs ----
(= (t-simple) (apply "Pair" (LCons (fvar "x") (LCons (bvar 0) LNil))))
(= (t-sym-label) (apply invoke (LCons (fvar "fn") (LCons (lit-int -7) (LCons (lit-string "hi") (LCons (lit-symbol "sym") LNil))))))
(= (t-lam) (lambda (some "x") (apply "Pair" (LCons (bvar 0) (LCons (fvar "y") LNil)))))
(= (t-lam-canon) (lambda none (apply "Pair" (LCons (bvar 0) (LCons (fvar "y") LNil)))))
(= (t-mlam) (mlambda 2 (LCons "a" (LCons "b" LNil))
              (apply "Tri" (LCons (bvar 0) (LCons (bvar 1) (LCons (fvar "z") LNil))))))
(= (t-mlam-canon) (mlambda 2 LNil
                    (apply "Tri" (LCons (bvar 0) (LCons (bvar 1) (LCons (fvar "z") LNil))))))
(= (t-coll-all)
   (apply "Mix"
     (LCons (coll bag (LCons (fvar "p") (LCons (bvar 0) LNil)) (some "rb"))
     (LCons (coll set (LCons (fvar "q") LNil) (some "rs"))
     (LCons (coll vec (LCons (fvar "v") LNil) (some "rv"))
     (LCons (coll vec (LCons (lit-int 3) LNil) none) LNil))))))
(= (t-subst-nested)
   (subst
     (lambda (some "inner") (apply "P" (LCons (bvar 0) (LCons (bvar 1) (LCons (fvar "w") LNil)))))
     (apply "Val" (LCons (bvar 0) (LCons (fvar "u") LNil)))))
(= (t-spanned)
   (spanned (lambda (some "x") (subst (apply "F" (LCons (bvar 0) (LCons (bvar 1) LNil))) (fvar "k")))
            (span 4 29)))
(= (t-deep)
   (lambda (some "x")
     (mlambda 3 (LCons "a" (LCons "b" (LCons "c" LNil)))
       (subst
         (coll bag (LCons (bvar 0) (LCons (bvar 4) (LCons (fvar "target") LNil))) (some "rest-deep"))
         (fvar "val-at-4")))))

; Custom user combinator algebras
(= (count-list LNil) 0)
(= (count-list (LCons $h $t)) (+ $h (count-list $t)))
(= (count-nodes-alg $node)
   (case $node
     (((apply $_l $args) (+ 1 (count-list $args)))
      ((coll $_k $es $_r) (+ 1 (count-list $es)))
      ((lambda $_o $b) (+ 1 $b))
      ((mlambda $_k $_ns $b) (+ 1 $b))
      ((subst $b $v) (+ 1 (+ $b $v)))
      ((spanned $t $_sp) (+ 1 $t))
      ($_leaf 1))))

(= (max2 $a $b) (if (> $a $b) $a $b))
(= (max-list LNil) 0)
(= (max-list (LCons $h $t)) (max2 $h (max-list $t)))
(= (max-depth-alg $d $node)
   (case $node
     (((apply $_l $args) (max2 $d (max-list $args)))
      ((coll $_k $es $_r) (max2 $d (max-list $es)))
      ((lambda $_o $b) (max2 $d $b))
      ((mlambda $_k $_ns $b) (max2 $d $b))
      ((subst $b $v) (max2 $d (max2 $b $v)))
      ((spanned $t $_sp) (max2 $d $t))
      ($_leaf $d))))

(= (prefix-fvar-leaf $d $leaf)
   (case $leaf
     (((fvar $x) (fvar (str:concat "p_" $x)))
      ($other $other))))

(= (tag-env-alg $env $node)
   (case $node
     (((fvar $x) (LCons (Pair $env $x) LNil))
      ((apply $_l $args) (flat-lcons $args))
      ((lambda $_o $b) $b)
      ($_other LNil))))
(= (flat-lcons LNil) LNil)
(= (flat-lcons (LCons $h $t)) (ast:list-append $h (flat-lcons $t)))

(= (acc-events-step $depth $acc $item)
   (case $item
     (((fvar $x) (LCons (Ev $depth (fvar $x)) $acc))
      ((coll-rest $k $r) (LCons (Ev $depth (coll-rest $k $r)) $acc))
      ($_ $acc))))

; ---- GROUP 1: Positive operations, admission, combinators & laws ----
!(ast-test:check "pos_admit_simple" (== (ast:admit (t-simple)) (AST:TermAdmitted (t-simple))))
!(ast-test:check "pos_admit_sym_label" (== (ast:admit (t-sym-label)) (AST:TermAdmitted (t-sym-label))))
!(ast-test:check "pos_admit_lam" (== (ast:admit (t-lam)) (AST:TermAdmitted (t-lam))))
!(ast-test:check "pos_admit_mlam" (== (ast:admit (t-mlam)) (AST:TermAdmitted (t-mlam))))
!(ast-test:check "pos_admit_mlam_zero" (== (ast:admit (mlambda 0 LNil (fvar "z"))) (AST:TermAdmitted (mlambda 0 LNil (fvar "z")))))
!(ast-test:check "pos_admit_coll_all" (== (ast:admit (t-coll-all)) (AST:TermAdmitted (t-coll-all))))
!(ast-test:check "pos_admit_subst" (== (ast:admit (t-subst-nested)) (AST:TermAdmitted (t-subst-nested))))
!(ast-test:check "pos_admit_spanned" (== (ast:admit (t-spanned)) (AST:TermAdmitted (t-spanned))))
!(ast-test:check "pos_admit_deep" (== (ast:admit (t-deep)) (AST:TermAdmitted (t-deep))))
!(ast-test:check "pos_core_roundtrip_sym" (== (ast:core->term (ast:term->core (t-sym-label))) (t-sym-label)))
!(ast-test:check "pos_core_roundtrip_deep" (== (ast:core->term (ast:term->core (t-deep))) (t-deep)))
!(ast-test:check "pos_core_roundtrip_spanned" (== (ast:core->term (ast:term->core (t-spanned))) (t-spanned)))

!(ast-test:check "pos_cata_count" (== (ast:cata count-nodes-alg (t-lam)) 4))
!(ast-test:check "pos_fold_scoped_maxdepth" (== (ast:fold-scoped max-depth-alg ast:depth-push 0 (t-deep)) 5))
!(ast-test:check "pos_map_scoped_prefix"
   (== (ast:map-scoped prefix-fvar-leaf ast:depth-push 0 (t-lam))
       (lambda (some "x") (apply "Pair" (LCons (bvar 0) (LCons (fvar "p_y") LNil))))))

!(ast-test:check "pos_erase_lam" (== (ast:erase-binders (t-lam)) (t-lam-canon)))
!(ast-test:check "pos_erase_mlam" (== (ast:erase-binders (t-mlam)) (t-mlam-canon)))
!(ast-test:check "pos_canonical_true" (and (ast:canonical? (t-lam-canon)) (ast:canonical? (t-mlam-canon))))
!(ast-test:check "pos_canonical_false_lam" (not (ast:canonical? (t-lam))))
!(ast-test:check "pos_canonical_false_mlam" (not (ast:canonical? (t-mlam))))
!(ast-test:check "pos_no_subst_true" (ast:no-subst? (t-mlam)))
!(ast-test:check "pos_no_subst_false" (not (ast:no-subst? (t-subst-nested))))
!(ast-test:check "pos_binder_free_true" (ast:binder-free? (t-coll-all)))
!(ast-test:check "pos_binder_free_false_lam" (not (ast:binder-free? (t-lam))))
!(ast-test:check "pos_binder_free_false_mlam" (not (ast:binder-free? (t-mlam))))
!(ast-test:check "pos_binder_free_false_subst" (not (ast:binder-free? (t-subst-nested))))
!(ast-test:check "pos_alpha_eq_diff_hints"
   (ast:alpha-eq?
     (lambda (some "alpha") (mlambda 2 (LCons "u" (LCons "v" LNil)) (bvar 1)))
     (lambda (some "beta") (mlambda 2 (LCons "p" (LCons "q" LNil)) (bvar 1)))))
!(ast-test:check "pos_alpha_neq_diff_bvar"
   (not (ast:alpha-eq? (lambda (some "x") (bvar 0)) (lambda (some "x") (bvar 1)))))
!(ast-test:check "pos_alpha_neq_diff_arity"
   (not (ast:alpha-eq? (mlambda 2 LNil (bvar 0)) (mlambda 3 LNil (bvar 0)))))

!(ast-test:check "pos_fvars_coll" (== (ast:fvars (t-coll-all)) (LCons "p" (LCons "q" (LCons "v" LNil)))))
!(ast-test:check "pos_names_coll" (== (ast:names (t-coll-all)) (LCons "p" (LCons "rb" (LCons "q" (LCons "rs" (LCons "v" (LCons "rv" LNil))))))))
!(ast-test:check "pos_rests_coll" (== (ast:rests (t-coll-all)) (LCons "rb" (LCons "rs" (LCons "rv" LNil)))))
!(ast-test:check "pos_vec_rests" (== (ast:vector-rests (t-coll-all)) (LCons "rv" LNil)))
!(ast-test:check "pos_bag_rests" (== (ast:bag-rests (t-coll-all)) (LCons (AST:KindedRest "rb" bag) (LCons (AST:KindedRest "rs" set) LNil))))
!(ast-test:check "pos_kinded_rests"
   (== (ast:kinded-rests (t-coll-all))
       (LCons (AST:KindedRest "rb" bag) (LCons (AST:KindedRest "rs" set) (LCons (AST:KindedRest "rv" vec) LNil)))))
!(ast-test:check "pos_cap_depth_deep_fvar" (== (ast:capture-depth "target" 0 (t-deep)) (some 5)))
!(ast-test:check "pos_cap_depth_deep_rest" (== (ast:capture-depth "rest-deep" 0 (t-deep)) (some 5)))
!(ast-test:check "pos_cap_depth_deep_val" (== (ast:capture-depth "val-at-4" 0 (t-deep)) (some 4)))
!(ast-test:check "pos_cap_depth_absent" (== (ast:capture-depth "missing" 0 (t-deep)) none))

; Algebraic laws
!(ast-test:check "law_shift_zero" (== (ast:shift 0 0 (t-deep)) (t-deep)))
!(ast-test:check "law_shift_add" (== (ast:shift 0 2 (ast:shift 0 3 (t-deep))) (ast:shift 0 5 (t-deep))))
!(ast-test:check "law_shift_inverse" (== (ast:shift 0 -2 (ast:shift 0 2 (t-deep))) (t-deep)))
!(ast-test:check "law_open_close_rt" (== (ast:open 0 (fvar "target") (ast:close 0 "target" (t-deep))) (t-deep)))
!(ast-test:check "law_close_open_rt" (== (ast:close 0 "fresh_z" (ast:open 0 (fvar "fresh_z") (t-lam))) (t-lam)))
!(ast-test:check "law_subst_left_unit" (== (ast:subst "x" (t-lam) (fvar "x")) (t-lam)))
!(ast-test:check "law_subst_right_unit" (== (ast:subst "target" (fvar "target") (t-deep)) (t-deep)))
!(ast-test:check "law_subst_fresh_noop" (== (ast:subst "not_there" (bvar 9) (t-deep)) (t-deep)))
!(ast-test:check "law_subst_many_swap"
   (let $m (ast:str-map-build-unique (LCons ("x" (fvar "y")) (LCons ("y" (fvar "x")) LNil)))
     (== (ast:subst-many $m (apply "Swap" (LCons (fvar "x") (LCons (fvar "y") LNil))))
         (apply "Swap" (LCons (fvar "y") (LCons (fvar "x") LNil))))))
!(ast-test:check "law_reduce_subst_clean" (ast:no-subst? (ast:reduce-subst (t-spanned))))
!(ast-test:check "law_alpha_erase" (and (ast:alpha-eq? (t-deep) (ast:erase-binders (t-deep)))
                               (ast:canonical? (ast:erase-binders (t-deep)))))

; ---- GROUP 2: Capture-avoidance & shadowing traps ----
!(ast-test:check "trap_subst_under_lambda_no_capture"
   (== (ast:subst "y" (bvar 0) (t-lam))
       (lambda (some "x") (apply "Pair" (LCons (bvar 0) (LCons (bvar 1) LNil))))))
!(ast-test:check "trap_subst_under_mlambda_lifts_by_k"
   (== (ast:subst "z" (bvar 0) (t-mlam))
       (mlambda 2 (LCons "a" (LCons "b" LNil))
         (apply "Tri" (LCons (bvar 0) (LCons (bvar 1) (LCons (bvar 2) LNil)))))))
!(ast-test:check "trap_subst_under_deep_5_binders"
   (== (ast:subst "target" (bvar 0) (t-deep))
       (lambda (some "x")
         (mlambda 3 (LCons "a" (LCons "b" (LCons "c" LNil)))
           (subst
             (coll bag (LCons (bvar 0) (LCons (bvar 4) (LCons (bvar 5) LNil))) (some "rest-deep"))
             (fvar "val-at-4"))))))
!(ast-test:check "trap_subst_body_vs_val_depth"
   (== (ast:subst "k" (bvar 0) (subst (fvar "k") (fvar "k")))
       (subst (bvar 1) (bvar 0))))
!(ast-test:check "trap_open_shadowing_preserves_inner_lifts_val"
   (== (ast:open 0 (bvar 0) (lambda (some "x") (apply "P" (LCons (bvar 0) (LCons (bvar 1) (LCons (bvar 2) LNil))))))
       (lambda (some "x") (apply "P" (LCons (bvar 0) (LCons (bvar 1) (LCons (bvar 1) LNil)))))))
!(ast-test:check "trap_open_shadowing_never_replaces_inner"
   (== (ast:open 0 (fvar "boom") (lambda (some "x") (bvar 0)))
       (lambda (some "x") (bvar 0))))
!(ast-test:check "trap_reduce_subst_no_capture"
   (== (ast:reduce-subst (t-subst-nested))
       (lambda (some "inner")
         (apply "P"
           (LCons (bvar 0)
           (LCons (apply "Val" (LCons (bvar 1) (LCons (fvar "u") LNil)))
           (LCons (fvar "w") LNil)))))))
!(ast-test:check "trap_locally_nameless_same_name_fvar_no_capture"
   (== (ast:subst "x" (fvar "z") (lambda (some "z") (apply "Pair" (LCons (bvar 0) (LCons (fvar "x") LNil)))))
       (lambda (some "z") (apply "Pair" (LCons (bvar 0) (LCons (fvar "z") LNil))))))

; ---- GROUP 3: Hostile / Negative Fail-Closed Tests ----
(= (is-fault $x) (case $x (((AST:Fault $_s $_d) True) ($_ False))))
(= (is-rejected $x) (case $x (((AST:TermRejected $_r $_m) True) ($_ False))))

!(ast-test:check "neg_bare_sym" (and (is-fault (ast:validate foo)) (is-rejected (ast:admit foo))))
!(ast-test:check "neg_bare_str" (and (is-fault (ast:validate "x")) (is-rejected (ast:admit "x"))))
!(ast-test:check "neg_bare_int" (and (is-fault (ast:validate 42)) (is-rejected (ast:admit 42))))
!(ast-test:check "neg_empty_expr" (and (is-fault (ast:validate ())) (is-rejected (ast:admit ()))))
!(ast-test:check "neg_unknown_ctor" (and (is-fault (ast:validate (bogus 1 2))) (is-rejected (ast:admit (bogus 1 2)))))
!(ast-test:check "neg_fvar_non_str" (and (is-fault (ast:validate (fvar 123))) (is-rejected (ast:admit (fvar 123)))))
!(ast-test:check "neg_bvar_neg" (and (is-fault (ast:validate (bvar -1))) (is-rejected (ast:admit (bvar -1)))))
!(ast-test:check "neg_bvar_str" (and (is-fault (ast:validate (bvar "zero"))) (is-rejected (ast:admit (bvar "zero")))))
!(ast-test:check "neg_apply_bad_label" (and (is-fault (ast:validate (apply 99 LNil))) (is-rejected (ast:admit (apply 99 LNil)))))
!(ast-test:check "neg_apply_bad_tail" (and (is-fault (ast:validate (apply "f" (LCons (fvar "x") 42)))) (is-rejected (ast:admit (apply "f" (LCons (fvar "x") 42))))))
!(ast-test:check "neg_coll_bad_kind" (and (is-fault (ast:validate (coll list LNil none))) (is-rejected (ast:admit (coll list LNil none)))))
!(ast-test:check "neg_coll_bad_rest" (and (is-fault (ast:validate (coll bag LNil (some 9)))) (is-rejected (ast:admit (coll bag LNil (some 9))))))
!(ast-test:check "neg_lambda_bad_hint" (and (is-fault (ast:validate (lambda (some 7) (bvar 0)))) (is-rejected (ast:admit (lambda (some 7) (bvar 0))))))
!(ast-test:check "neg_mlambda_neg_arity" (and (is-fault (ast:validate (mlambda -1 LNil (bvar 0)))) (is-rejected (ast:admit (mlambda -1 LNil (bvar 0))))))
!(ast-test:check "neg_mlambda_arity_mismatch" (and (is-fault (ast:validate (mlambda 2 (LCons "x" LNil) (bvar 0)))) (is-rejected (ast:admit (mlambda 2 (LCons "x" LNil) (bvar 0))))))
!(ast-test:check "neg_mlambda_non_str_hint" (and (is-fault (ast:validate (mlambda 2 (LCons "x" (LCons 9 LNil)) (bvar 0)))) (is-rejected (ast:admit (mlambda 2 (LCons "x" (LCons 9 LNil)) (bvar 0))))))
!(ast-test:check "neg_span_reversed" (and (is-fault (ast:validate (spanned (fvar "x") (span 10 5)))) (is-rejected (ast:admit (spanned (fvar "x") (span 10 5))))))
!(ast-test:check "neg_span_negative" (and (is-fault (ast:validate (spanned (fvar "x") (span -1 5)))) (is-rejected (ast:admit (spanned (fvar "x") (span -1 5))))))
!(ast-test:check "neg_admit_core_bad_int" (is-rejected (ast:admit-core (ast-v1:bvar "bad"))))
!(ast-test:check "neg_admit_core_unknown" (is-rejected (ast:admit-core (ast-v1:unknown 1))))
!(ast-test:check "neg_shift_underflow" (is-fault (ast:shift 0 -1 (bvar 0))))
!(ast-test:check "neg_shift_underflow_nested" (is-fault (ast:shift 0 -2 (lambda none (bvar 1)))))
!(ast-test:check "neg_map_nonstr_key" (is-fault (ast:str-map-build (LCons (42 "v") LNil))))
!(ast-test:check "neg_map_dup_key" (is-fault (ast:str-map-build-unique (LCons ("a" 1) (LCons ("a" 2) LNil)))))
!(ast-test:check "neg_set_nonstr_key" (is-fault (ast:str-set-build (LCons "ok" (LCons 99 LNil)))))
!(ast-test:check "neg_from_bnf_bad_head" (is-fault (ast:from-bnf (notbnf foo "a"))))
!(ast-test:check "neg_from_bnf_empty" (is-fault (ast:from-bnf ())))
!(ast-test:check "neg_to_bnf_bvar" (is-fault (ast:to-bnf (bvar 0))))
!(ast-test:check "neg_to_bnf_lambda" (is-fault (ast:to-bnf (t-lam))))
!(ast-test:check "neg_to_bnf_bag" (is-fault (ast:to-bnf (coll bag LNil none))))
!(ast-test:check "neg_to_bnf_vec_rest" (is-fault (ast:to-bnf (coll vec LNil (some "r")))))
!(ast-test:check "neg_to_bnf_subst" (is-fault (ast:to-bnf (t-subst-nested))))

; ---- GROUP 4: Canonical BNF round-trip, Native ABT bridge, Direct tcalc forms ----
!(let $bp (bnf:parser-from-ebnf-file "tests/langdef/bnf/ebnf_binders_v1.ebnf" "term")
   (let* (($src1 "\\X:o.(X Y)")
          ($src2 "\\X:o,Y:(o>i).(X let Z = Y in (Z a))")
          ($src3 "let X = Y in (X Z)")
          ((EBNF:Canonical $_b1 $_s1 $bnf1) (bnf:parse-canonical-text $bp $src1))
          ((EBNF:Canonical $_b2 $_s2 $bnf2) (bnf:parse-canonical-text $bp $src2))
          ((EBNF:Canonical $_b3 $_s3 $bnf3) (bnf:parse-canonical-text $bp $src3))
          ($ast1 (ast:from-bnf $bnf1))
          ($ast2 (ast:from-bnf $bnf2))
          ($ast3 (ast:from-bnf $bnf3))
          ($back1 (ast:to-bnf $ast1))
          ($back2 (ast:to-bnf $ast2))
          ($back3 (ast:to-bnf $ast3))
          ($oast2 (ast:oracle-from-bnf $bnf2))
          ($oback2 (ast:oracle-to-bnf $oast2))
          ($pr2 (bnf:print-canonical $bp "term" $back2))
          ($lang (bnf:canonical-language $bp))
          ($names (AbtNames (StringInitial "A" "Z")))
          ($sig (ast:bnf-binding-signature $lang $names
                  ((Binds term/2 (Fields declarations body)
                     (BindTelescope declarations (Scope body) (Annotated (Head bnf declaration) 2 3)))
                   (Binds term/4 (Fields variable named body)
                     (BindPattern variable (Scope body))))))
          ($fnames (ast:named-free-names $sig $bnf2))
          ($sub (ast:named-subst $sig (("Y" "X")) $bnf1))
          ($sub-text (bnf:print-canonical $bp "term" $sub))
          ($ren (ast:named-rename-apart $sig ("X" "Y") $bnf1))
          ($ren-text (bnf:print-canonical $bp "term" $ren))
          ($res-ctx (ast:named-resolve-context $sig ("Y") $bnf1))
          ($inst (ast:named-instantiate $sig ("X") $bnf1))
          ((EBNF:Canonical $_b4 $_s4 $bnf-alpha) (bnf:parse-canonical-text $bp "\\Z:o.(Z Y)"))
          ($aeq (ast:named-alpha-eq? $sig $bnf1 $bnf-alpha))
          ($f-unknown (ast:bnf-binding-signature $lang $names ((Binds nonexistent (Fields a) (BindPattern a (Scope a))))))
          ($f-arity (ast:bnf-binding-signature $lang $names ((Binds term/4 (Fields a b) (BindPattern a (Scope b))))))
          ($f-kind (ast:bnf-binding-signature $lang $names ((Binds term/4 (Fields a b c) (BindBogus a (Scope c))))))
          ($f-fields (ast:bnf-binding-signature $lang $names ((Binds term/4 (NotFields a b c) (BindPattern a (Scope c))))))
          ($f-fields-empty (ast:bnf-binding-signature $lang $names ((Binds term/4 () (BindPattern a (Scope c))))))
          ($f-fields-int (ast:bnf-binding-signature $lang $names ((Binds term/4 42 (BindPattern a (Scope c))))))
          ($f-lang (ast:bnf-binding-signature (not-a-lang) $names ()))
          ($_close (bnf:close-ebnf-parser $bp)))
     ((ast-test:check "bnf_rt_1" (and (== $bnf1 $back1) (== (ast:admit $ast1) (AST:TermAdmitted $ast1))))
      (ast-test:check "bnf_rt_2" (and (== $bnf2 $back2) (== $pr2 $src2)))
      (ast-test:check "bnf_rt_3" (== $bnf3 $back3))
      (ast-test:check "bnf_oracle_eq" (and (== $ast2 $oast2) (== $back2 $oback2)))
      (ast-test:check "abt_named_free" (== $fnames ()))
      (ast-test:check "abt_named_alpha" $aeq)
      (ast-test:check "abt_named_subst_capture_avoiding" (not (== $sub-text "\\X:o.(X X)")))
      (ast-test:check "abt_named_rename_resolve_inst"
        (and (not (== $ren-text $src1))
          (and (not (== $res-ctx ())) (not (== $inst ())))))
      (ast-test:check "abt_sig_unknown_ctor" (== $f-unknown (AST:Fault "no-such-constructor" "nonexistent")))
      (ast-test:check "abt_sig_bad_arity" (is-fault $f-arity))
      (ast-test:check "abt_sig_bad_binding_kind" (is-fault $f-kind))
      (ast-test:check "abt_sig_bad_fields_head" (is-fault $f-fields))
      (ast-test:check "abt_sig_empty_fields" (== $f-fields-empty (AST:Fault "malformed-binder-fields" ())))
      (ast-test:check "abt_sig_non_expr_fields" (is-fault $f-fields-int))
      (ast-test:check "abt_sig_bad_lang" (is-fault $f-lang)))))

(= (ast-test:lines LNil) "")
(= (ast-test:lines (LCons $form $forms))
   (let* (($line (repr $form)) ($rest (ast-test:lines $forms))) (format-args "{}\n{}" ($line $rest))))
!(let* (($prog (ast:tcalc-program-forms
                 (LCons (step one) LNil)
                 (LCons (tcrule inc
                          (LCons (take (num (var 0)))
                          (LCons (check (smallerThan (var 0) 5))
                          (LCons (make (done (var 0))) LNil))))
                        LNil)
                 (LCons (num 3) (LCons (num 9) LNil))))
        ($text (ast-test:lines (ast:tuple->list $prog)))
        ($res (tcalc:outcomes $text "")))
   (ast-test:check "tcalc_direct_forms"
     (== (index-atom $res 1) (outcome (done 3) (num 9)))))

(: check-inert-lt (-> Atom Bool))
(= (check-inert-lt $cmp)
   (and (== (size-atom $cmp) 3)
     (and (== (index-atom $cmp 1) 3) (== (index-atom $cmp 2) 5))))

!(let $rf (ast:tcalc-rule-form
            (tcrule litcmp
              (LCons (take (num (var 0)))
              (LCons (check (smallerThan 3 5))
              (LCons (make (ok (var 0))) LNil)))))
   (let $chk (index-atom $rf 3)
     (let $cmp (index-atom $chk 1)
       (ast-test:check "tcalc_rule_literal_lt_inert"
         (and (== (size-atom $rf) 5)
           (and (== (index-atom $chk 0) check)
                (check-inert-lt $cmp)))))))
!(ast-test:check "tcalc_rule_malformed" (is-fault (ast:tcalc-rule-form (not-a-rule foo))))
!(ast-test:check "tcalc_rule_bad_clauses" (is-fault (ast:tcalc-rule-form (tcrule foo 42))))
!(ast-test:check "tcalc_prog_bad_headers" (is-fault (ast:tcalc-program-forms 42 LNil LNil)))
!(ast-test:check "tcalc_prog_bad_facts" (is-fault (ast:tcalc-program-forms LNil LNil 42)))

; ---- GROUP 5: Backtracking isolation, exact-== inert dedup, buckets/groups & map spaces ----
!(let* (($base (ast:str-map-build-unique (LCons ("k" 0) LNil)))
        ($branches (collapse
                     (let $v (superpose (1 2))
                       (let $m (ast:str-map-build-unique (LCons ("k" $v) LNil))
                         ((ast:str-map-get $m "k") (ast:str-map-get $base "k")))))))
   (ast-test:check "backtrack_isolation_map"
     (== $branches (((some 1) (some 0)) ((some 2) (some 0))))))

!(let* (($s0 (ast:str-set-build (LCons "alpha" (LCons "beta" LNil))))
        ($branches (collapse
                     (let $k (superpose ("gamma" "delta"))
                       (let $s1 (ast:str-set-build (LCons $k LNil))
                         ((ast:str-set-has? $s1 $k) (ast:str-set-has? $s0 $k) (ast:str-set-has? $s0 "alpha")))))))
   (ast-test:check "backtrack_isolation_set"
     (== $branches ((True False True) (True False True)))))

(= (boom-fn $x) EXPLODED)
!(let* (($e1 (quote (boom-fn 1)))
        ($e2 (quote (boom-fn 2))))
   (ast-test:check "dedup_fast_inert_elements"
     (== (ast:dedup-fast (LCons $e1 (LCons $e2 (LCons $e1 LNil))))
         (LCons $e1 (LCons $e2 LNil)))))
!(ast-test:check "dedup_boom_sym"
   (== (ast:dedup-fast (LCons boom-fn (LCons 1 (LCons boom-fn LNil))))
       (LCons boom-fn (LCons 1 LNil))))
!(ast-test:check "dedup_plus_sym"
   (== (ast:dedup-fast (LCons + (LCons 1 (LCons 2 (LCons + LNil)))))
       (LCons + (LCons 1 (LCons 2 LNil)))))
!(ast-test:check "dedup_not_sym"
   (== (ast:dedup-fast (LCons not (LCons True (LCons not LNil))))
       (LCons not (LCons True LNil))))
!(ast-test:check "dedup_int_float"
   (== (ast:dedup-fast (LCons 1 (LCons 1.0 LNil)))
       (LCons 1 LNil)))
!(ast-test:check "dedup_float_int"
   (== (ast:dedup-fast (LCons 1.0 (LCons 1 LNil)))
       (LCons 1.0 LNil)))
!(ast-test:check "dedup_nested_int_float"
   (== (ast:dedup-fast (LCons (pair 1 "a") (LCons (pair 1.0 "a") LNil)))
       (LCons (pair 1 "a") LNil)))
!(ast-test:check "dedup_mixed_float_active"
   (== (ast:dedup-fast (LCons 1 (LCons 1.0 (LCons + (LCons + LNil)))))
       (LCons 1 (LCons + LNil))))
!(let $lv (ast:list->listval (LCons + (LCons 1 LNil)))
   (ast-test:check "listval_roundtrip"
     (and (list:is-list $lv) (== (ast:listval->list $lv) (LCons + (LCons 1 LNil))))))
!(ast-test:check "list2tuple_invalid_fault" (is-fault (ast:list->tuple 42)))

!(let* (($pairs (LCons ("a" 1) (LCons (42 99) (LCons ("b" 2) (LCons ("a" 3) LNil)))))
        ($strict (ast:str-map-build $pairs))
        ($lenient (ast:str-map-build-skip $pairs)))
   (ast-test:check "strmap_build_skip_lenient"
     (and (is-fault $strict)
       (and (== (ast:str-map-get-all $lenient "a") (LCons 1 (LCons 3 LNil)))
            (== (ast:str-map-get $lenient "b") (some 2))))))

!(let* (($m (ast:str-map-build (LCons ("k1" 10) (LCons ("k2" 20) (LCons ("k1" 11) LNil)))))
        ($bk (ast:str-map-buckets $m))
        ($gs (ast:str-map-groups $m)))
   (ast-test:check "strmap_buckets_and_groups"
     (and (list:is-list $bk)
       (and (== (size-atom $bk) 8)
         (and (== (ast:list-length $gs) 2)
              (or (== $gs (LCons ("k1" (LCons 10 (LCons 11 LNil))) (LCons ("k2" (LCons 20 LNil)) LNil)))
                  (== $gs (LCons ("k2" (LCons 20 LNil)) (LCons ("k1" (LCons 10 (LCons 11 LNil))) LNil)))))))))

!(let $badm (ast:str-map-build (LCons (42 "x") LNil))
   (ast-test:check "strmap_fault_prop"
     (and (is-fault (ast:str-map-get $badm "a"))
       (and (is-fault (ast:str-map-get-all $badm "a"))
         (and (is-fault (ast:str-map-has? $badm "a"))
           (and (is-fault (ast:str-map-buckets $badm))
             (and (is-fault (ast:str-map-groups $badm))
               (and (is-fault (ast:str-set-has? (ast:str-set-build (LCons 42 LNil)) "a"))
                 (and (is-fault (ast:str-map-get not-a-map "a"))
                      (is-fault (ast:str-set-has? not-a-set "a")))))))))))

!(let* (($ms (ast:map-space-new))
        ($p1 (ast:map-space-put! $ms "a" 1))
        ($p2 (ast:map-space-put! $ms "b" 2))
        ($p3 (ast:map-space-put! $ms "a" 99))
        ($ga (ast:map-space-get $ms "a"))
        ($gb (ast:map-space-get $ms "b"))
        ($gm (ast:map-space-get $ms "missing"))
        ($ha (ast:map-space-has? $ms "a"))
        ($hm (ast:map-space-has? $ms "missing"))
        ($bk (ast:map-space-put! $ms 42 "bad"))
        ($bm (ast:map-space-get not-a-space "a")))
   (ast-test:check "map_space_crud_and_overwrite"
     (and (== $p1 AST:Valid)
       (and (== $p2 AST:Valid)
         (and (== $p3 AST:Valid)
           (and (== $ga (some 99))
             (and (== $gb (some 2))
               (and (== $gm none)
                 (and $ha
                   (and (not $hm)
                     (and (is-fault $bk) (is-fault $bm))))))))))))

; ---- GROUP 5B: Binding, Collection Rest, Span & Combinator Regressions ----
!(ast-test:check "shift_cap_lam_fast" (== (ast:shift 0 -1 (lambda none (bvar 1))) (AST:Fault "shift-underflow" 1)))
!(ast-test:check "shift_cap_lam_oracle" (== (ast:oracle-shift 0 -1 (lambda none (bvar 1))) (AST:Fault "shift-underflow" 1)))
!(ast-test:check "shift_cap_mlam_fast" (== (ast:shift 0 -1 (mlambda 2 LNil (bvar 2))) (AST:Fault "shift-underflow" 2)))
!(ast-test:check "shift_cap_mlam_oracle" (== (ast:oracle-shift 0 -1 (mlambda 2 LNil (bvar 2))) (AST:Fault "shift-underflow" 2)))
!(ast-test:check "shift_cap_subst_fast" (== (ast:shift 0 -1 (subst (bvar 1) (fvar "x"))) (AST:Fault "shift-underflow" 1)))
!(ast-test:check "shift_cap_subst_oracle" (== (ast:oracle-shift 0 -1 (subst (bvar 1) (fvar "x"))) (AST:Fault "shift-underflow" 1)))
!(ast-test:check "shift_cap_cutoff_fast" (== (ast:shift 2 -1 (bvar 2)) (AST:Fault "shift-underflow" 2)))
!(ast-test:check "shift_cap_cutoff_oracle" (== (ast:oracle-shift 2 -1 (bvar 2)) (AST:Fault "shift-underflow" 2)))
!(ast-test:check "shift_valid_down" (== (ast:shift 0 -1 (lambda none (bvar 2))) (lambda none (bvar 1))))
!(ast-test:check "open_neg_depth_parity" (and (is-fault (ast:open -1 (fvar "x") (bvar 0))) (== (ast:open -1 (fvar "x") (bvar 0)) (ast:oracle-open -1 (fvar "x") (bvar 0)))))
!(ast-test:check "close_neg_depth_parity" (and (is-fault (ast:close -1 "x" (fvar "x"))) (== (ast:close -1 "x" (fvar "x")) (ast:oracle-close -1 "x" (fvar "x")))))

!(ast-test:check "annotated_rejected_validate" (== (ast:validate (annotated (fvar "x") (meta "t"))) (AST:Fault "unknown-constructor" "annotated")))
!(ast-test:check "annotated_rejected_admit_core" (is-rejected (ast:admit-core (ast-v1:annotated (ast-v1:fvar "x") (ast-v1:meta-tag "t")))))
!(ast-test:check "annotated_rejected_core2surf"
   (and (== (ast:core->term (ast-v1:annotated (ast-v1:fvar "x") (ast-v1:meta-tag "t")))
            (AST:Fault "malformed-core-ast" "ast-v1:annotated"))
        (== (ast:core->term (ast-v1:annotated (ast-v1:fvar "x") (ast-v1:meta-tag "t")))
            (ast:oracle-core->term (ast-v1:annotated (ast-v1:fvar "x") (ast-v1:meta-tag "t"))))))

!(ast-test:check "parity_bool_apply" (and (is-fault (ast:validate (apply True LNil))) (== (ast:validate (apply True LNil)) (ast:oracle-validate (apply True LNil)))))
!(ast-test:check "parity_bool_from_bnf" (and (is-fault (ast:from-bnf True)) (== (ast:from-bnf True) (ast:oracle-from-bnf True))))
!(ast-test:check "parity_float_lit" (and (is-fault (ast:validate (lit-int 3.14))) (== (ast:validate (lit-int 3.14)) (ast:oracle-validate (lit-int 3.14)))))
!(ast-test:check "parity_float_from_bnf" (and (is-fault (ast:from-bnf 3.14)) (== (ast:from-bnf 3.14) (ast:oracle-from-bnf 3.14))))
!(ast-test:check "parity_canonical_bad_lam" (and (is-fault (ast:canonical? (lambda bogus (bvar 0)))) (== (ast:canonical? (lambda bogus (bvar 0))) (ast:oracle-canonical? (lambda bogus (bvar 0))))))
!(ast-test:check "parity_canonical_bad_mlam" (and (is-fault (ast:canonical? (mlambda 2 bogus (bvar 0)))) (== (ast:canonical? (mlambda 2 bogus (bvar 0))) (ast:oracle-canonical? (mlambda 2 bogus (bvar 0))))))
!(ast-test:check "parity_to_bnf_bad_label" (and (is-fault (ast:to-bnf (apply 99 LNil))) (== (ast:to-bnf (apply 99 LNil)) (ast:oracle-to-bnf (apply 99 LNil)))))
!(ast-test:check "bnf_fvar_lossless_rt"
   (and (== (ast:from-bnf (ast:to-bnf (fvar "x"))) (fvar "x"))
        (== (ast:oracle-from-bnf (ast:oracle-to-bnf (fvar "x"))) (fvar "x"))))

!(ast-test:check "comb_cata_env_basic" (== (ast:cata-env tag-env-alg "TAG" (lambda (some "a") (fvar "x"))) (LCons (Pair "TAG" "x") LNil)))
!(ast-test:check "comb_cata_improper_list_fault" (is-fault (ast:cata count-nodes-alg (apply "f" 42))))
!(ast-test:check "comb_fold_scoped_improper_list_fault" (is-fault (ast:fold-scoped max-depth-alg ast:depth-push 0 (apply "f" 42))))
!(ast-test:check "comb_map_scoped_improper_list_fault" (is-fault (ast:map-scoped prefix-fvar-leaf ast:depth-push 0 (apply "f" 42))))
!(ast-test:check "comb_fold_acc_basic"
   (== (ast:fold-acc acc-events-step ast:depth-push 0 LNil (lambda (some "a") (coll bag (LCons (fvar "x") LNil) (some "r"))))
       (LCons (Ev 1 (coll-rest bag "r")) (LCons (Ev 1 (fvar "x")) LNil))))
!(ast-test:check "comb_fold_acc_fault_shortcircuit"
   (== (ast:fold-acc acc-events-step ast:depth-push 0 LNil (apply "f" (LCons (bogus 1) (LCons (fvar "ok") LNil))))
       (AST:Fault "fold-acc-malformed" (bogus 1))))
!(ast-test:check "list_append_basic" (== (ast:list-append (LCons 1 (LCons 2 LNil)) (LCons 3 LNil)) (LCons 1 (LCons 2 (LCons 3 LNil)))))
!(ast-test:check "oracle_call_generic" (== (ast:oracle-call ast-op:validate (LCons (fvar "x") LNil)) AST:Valid))
(= (with-oracle-probe $h)
   (and (== (ast:oracle-run $h ast-op:validate (LCons (fvar "x") LNil)) AST:Valid)
        (== (ast:oracle-run $h ast-op:fvars (LCons (fvar "x") LNil)) (LCons "x" LNil))))
!(ast-test:check "with_oracle_multi" (ast:with-oracle with-oracle-probe))

!(let* (($t (coll bag (LCons (fvar "a") LNil) (some "r")))
        ($sp (coll bag (LCons (fvar "b") LNil) (some "r2")))
        ($exp (coll bag (LCons (fvar "a") (LCons (fvar "b") LNil)) (some "r2"))))
   (ast-test:check "coll_rest_splice_same_kind"
     (and (== (ast:subst "r" $sp $t) $exp) (== (ast:oracle-subst "r" $sp $t) $exp))))
!(let* (($t (coll bag (LCons (fvar "a") LNil) (some "r")))
        ($exp (coll bag (LCons (fvar "a") LNil) (some "r2"))))
   (ast-test:check "coll_rest_rename_fvar"
     (and (== (ast:subst "r" (fvar "r2") $t) $exp) (== (ast:oracle-subst "r" (fvar "r2") $t) $exp))))
!(let $t (coll bag (LCons (fvar "a") LNil) (some "r"))
   (ast-test:check "coll_rest_wrong_kind_fault"
     (and (== (ast:subst "r" (coll set LNil none) $t) (AST:Fault "invalid-rest-subst" "r"))
          (== (ast:oracle-subst "r" (coll set LNil none) $t) (AST:Fault "invalid-rest-subst" "r")))))
!(let $t (coll bag (LCons (fvar "a") LNil) (some "r"))
   (ast-test:check "coll_rest_non_coll_fault"
     (and (== (ast:subst "r" (apply "k" LNil) $t) (AST:Fault "invalid-rest-subst" "r"))
          (== (ast:oracle-subst "r" (apply "k" LNil) $t) (AST:Fault "invalid-rest-subst" "r")))))
!(let* (($m (ast:str-map-build-unique (LCons ("a" (fvar "x")) (LCons ("r" (coll vec (LCons (fvar "y") LNil) none)) LNil))))
        ($t (coll vec (LCons (fvar "a") LNil) (some "r"))))
   (ast-test:check "coll_rest_subst_many_splice"
     (== (ast:subst-many $m $t) (coll vec (LCons (fvar "x") (LCons (fvar "y") LNil)) none))))
!(let $t (coll bag (LCons (fvar "a") LNil) (some "r"))
   (ast-test:check "coll_rest_close_fault"
     (and (== (ast:close 0 "r" $t) (AST:Fault "cannot-close-rest" "r"))
          (== (ast:oracle-close 0 "r" $t) (AST:Fault "cannot-close-rest" "r")))))
!(let $t (coll bag (LCons (fvar "a") LNil) (some "r"))
   (ast-test:check "coll_rest_close_other_ok"
     (== (ast:close 0 "a" $t) (coll bag (LCons (bvar 0) LNil) (some "r")))))

!(let* (($s1 (spanned (lambda (some "a") (spanned (bvar 0) (span 1 2))) (span 0 10)))
        ($s2 (spanned (lambda (some "b") (bvar 0)) (span 50 99)))
        ($plain (lambda (some "a") (bvar 0))))
   ((ast-test:check "spans_strip_fast_oracle"
      (and (== (ast:strip-spans $s1) $plain) (== (ast:oracle-strip-spans $s1) $plain)))
    (ast-test:check "spans_alpha_eq_diff_fast_oracle"
      (and (ast:alpha-eq? $s1 $s2) (ast:oracle-alpha-eq? $s1 $s2)))))

; ---- GROUP 6: Authored GSLT Oracle Equivalence Battery + Determinism ----
(= (oracle-eq-term $oracle $tag $t)
   (let* (($v-ok (== (ast:validate $t) (ast:oracle-run $oracle ast-op:validate (LCons $t LNil))))
          ($c-ok (== (ast:term->core $t) (ast:oracle-run $oracle ast-op:term->core (LCons $t LNil))))
          ($e-ok (== (ast:erase-binders $t) (ast:oracle-run $oracle ast-op:erase-binders (LCons $t LNil))))
          ($sp-ok (== (ast:strip-spans $t) (ast:oracle-run $oracle ast-op:strip-spans (LCons $t LNil))))
          ($ca-ok (== (ast:canonical? $t) (ast:oracle-run $oracle ast-op:canonical? (LCons $t LNil))))
          ($ns-ok (== (ast:no-subst? $t) (ast:oracle-run $oracle ast-op:no-subst? (LCons $t LNil))))
          ($bf-ok (== (ast:binder-free? $t) (ast:oracle-run $oracle ast-op:binder-free? (LCons $t LNil))))
          ($ae-ok (== (ast:alpha-eq? $t (ast:erase-binders $t))
                      (ast:oracle-run $oracle ast-op:alpha-eq? (LCons $t (LCons (ast:erase-binders $t) LNil)))))
          ($fv-ok (== (ast:fvars $t) (ast:oracle-run $oracle ast-op:fvars (LCons $t LNil))))
          ($nm-ok (== (ast:names $t) (ast:oracle-run $oracle ast-op:names (LCons $t LNil))))
          ($rs-ok (== (ast:rests $t) (ast:oracle-run $oracle ast-op:rests (LCons $t LNil))))
          ($vr-ok (== (ast:vector-rests $t) (ast:oracle-run $oracle ast-op:vector-rests (LCons $t LNil))))
          ($br-ok (== (ast:bag-rests $t) (ast:oracle-run $oracle ast-op:bag-rests (LCons $t LNil))))
          ($kr-ok (== (ast:kinded-rests $t) (ast:oracle-run $oracle ast-op:kinded-rests (LCons $t LNil))))
          ($cd-ok (== (ast:capture-depth "target" 0 $t) (ast:oracle-run $oracle ast-op:capture-depth (LCons "target" (LCons 0 (LCons $t LNil))))))
          ($sh-ok (== (ast:shift 0 3 $t) (ast:oracle-run $oracle ast-op:shift (LCons 0 (LCons 3 (LCons $t LNil))))))
          ($sh2-ok (== (ast:shift 1 -1 $t) (ast:oracle-run $oracle ast-op:shift (LCons 1 (LCons -1 (LCons $t LNil))))))
          ($op-ok (== (ast:open 0 (fvar "q") $t) (ast:oracle-run $oracle ast-op:open (LCons 0 (LCons (fvar "q") (LCons $t LNil))))))
          ($cl-ok (== (ast:close 0 "target" $t) (ast:oracle-run $oracle ast-op:close (LCons 0 (LCons "target" (LCons $t LNil))))))
          ($sb-ok (== (ast:subst "y" (bvar 0) $t) (ast:oracle-run $oracle ast-op:subst (LCons "y" (LCons (bvar 0) (LCons $t LNil))))))
          ($rsb-ok (== (ast:reduce-subst $t) (ast:oracle-run $oracle ast-op:reduce-subst (LCons $t LNil)))))
     (ast-test:check $tag
       (and $v-ok (and $c-ok (and $e-ok (and $sp-ok (and $ca-ok (and $ns-ok (and $bf-ok (and $ae-ok
       (and $fv-ok (and $nm-ok (and $rs-ok (and $vr-ok (and $br-ok (and $kr-ok (and $cd-ok
       (and $sh-ok (and $sh2-ok (and $op-ok (and $cl-ok (and $sb-ok $rsb-ok)))))))))))))))))))))))

!(let $oracle (ast:open-oracle)
   (let $results
     ((oracle-eq-term $oracle "oracle_eq_simple" (t-simple))
      (oracle-eq-term $oracle "oracle_eq_sym_label" (t-sym-label))
      (oracle-eq-term $oracle "oracle_eq_lam" (t-lam))
      (oracle-eq-term $oracle "oracle_eq_mlam" (t-mlam))
      (oracle-eq-term $oracle "oracle_eq_coll_all" (t-coll-all))
      (oracle-eq-term $oracle "oracle_eq_subst_nested" (t-subst-nested))
      (oracle-eq-term $oracle "oracle_eq_spanned" (t-spanned))
      (oracle-eq-term $oracle "oracle_eq_deep" (t-deep))
      (ast-test:check "oracle_eq_invalid_bvar" (== (ast:validate (bvar -3)) (ast:oracle-run $oracle ast-op:validate (LCons (bvar -3) LNil))))
      (ast-test:check "oracle_eq_invalid_mlam" (== (ast:validate (mlambda 2 (LCons "a" LNil) (bvar 0))) (ast:oracle-run $oracle ast-op:validate (LCons (mlambda 2 (LCons "a" LNil) (bvar 0)) LNil))))
      (ast-test:check "oracle_eq_shift_underflow" (== (ast:shift 0 -1 (bvar 0)) (ast:oracle-run $oracle ast-op:shift (LCons 0 (LCons -1 (LCons (bvar 0) LNil)))))))
     (let $_ (ast:close-oracle $oracle) $results)))

!(ast-test:check-det "det_erase" (ast:erase-binders (t-deep)) (ast:oracle-erase-binders (t-deep)))
!(ast-test:check-det "det_subst" (ast:subst "target" (bvar 0) (t-deep)) (ast:oracle-subst "target" (bvar 0) (t-deep)))
!(ast-test:check-det "det_validate_fault" (ast:validate (bvar -1)) (AST:Fault "invalid-bvar-index" "bvar index must be a non-negative integer"))

; ---- GROUP 7: BNF, Arithmetic, Sealing, Handle & Complete Public API Hardening ----
(: ast-test:multi A)
(: ast-test:multi B)
!(ast-test:check "bnf_nullary_unit"
   (and (== (ast:from-bnf (bnf Unit)) (apply Unit LNil))
        (== (ast:from-bnf (bnf Unit)) (ast:oracle-from-bnf (bnf Unit)))))
!(ast-test:check "bnf_nullary_astfvar"
   (and (== (ast:from-bnf (bnf ASTFVar)) (apply ASTFVar LNil))
        (== (ast:from-bnf (bnf ASTFVar)) (ast:oracle-from-bnf (bnf ASTFVar)))))
!(ast-test:check "bnf_nullary_roundtrip"
   (== (ast:from-bnf (ast:to-bnf (apply "Unit" LNil))) (apply Unit LNil)))

!(let $nul-str (str:concat "a" (str:concat (str:from-bytes (0)) "b"))
   (ast-test:check "to_bnf_empty_nul_int_symbol"
     (and (is-fault (ast:to-bnf (apply "" LNil)))
       (and (== (ast:to-bnf (apply "" LNil)) (ast:oracle-to-bnf (apply "" LNil)))
         (and (== (ast:to-bnf (lit-symbol "")) (ast:oracle-to-bnf (lit-symbol "")))
           (and (== (ast:to-bnf (apply $nul-str LNil)) (ast:oracle-to-bnf (apply $nul-str LNil)))
                (== (ast:to-bnf (lit-symbol 123)) (ast:oracle-to-bnf (lit-symbol 123)))))))))

!(ast-test:check "core2surf_payload_guards"
   (and (== (ast:core->term (ast-v1:fvar 123)) (ast:oracle-core->term (ast-v1:fvar 123)))
     (and (is-fault (ast:core->term (ast-v1:fvar 123)))
       (and (== (ast:core->term (ast-v1:bvar -1)) (ast:oracle-core->term (ast-v1:bvar -1)))
         (and (== (ast:core->term (ast-v1:lit-int 1.5)) (ast:oracle-core->term (ast-v1:lit-int 1.5)))
           (and (== (ast:core->term (ast-v1:apply (ast-v1:label-symbol 123) (ast-v1:terms-nil)))
                    (ast:oracle-core->term (ast-v1:apply (ast-v1:label-symbol 123) (ast-v1:terms-nil))))
             (and (== (ast:core->term (ast-v1:apply (ast-v1:label-symbol "") (ast-v1:terms-nil)))
                      (ast:oracle-core->term (ast-v1:apply (ast-v1:label-symbol "") (ast-v1:terms-nil))))
                  (== (ast:core->term (ast-v1:mlambda -1 (ast-v1:strings-nil) (ast-v1:bvar 0)))
                      (ast:oracle-core->term (ast-v1:mlambda -1 (ast-v1:strings-nil) (ast-v1:bvar 0)))))))))))

!(ast-test:check "arith_bvar_mlam_guards"
   (and (is-fault (ast:shift 0 1 (bvar "bad")))
     (and (== (ast:shift 0 1 (bvar "bad")) (ast:oracle-shift 0 1 (bvar "bad")))
       (and (== (ast:shift 0 1 (mlambda "bad" LNil (bvar 0))) (ast:oracle-shift 0 1 (mlambda "bad" LNil (bvar 0))))
         (and (== (ast:open 0 (fvar "x") (mlambda -2 LNil (bvar 0))) (ast:oracle-open 0 (fvar "x") (mlambda -2 LNil (bvar 0))))
           (and (== (ast:capture-depth "x" 0 (mlambda "bad" LNil (fvar "x"))) (ast:oracle-capture-depth "x" 0 (mlambda "bad" LNil (fvar "x"))))
                (== (ast:capture-depth "x" "bad" (fvar "x")) (ast:oracle-capture-depth "x" "bad" (fvar "x")))))))))

!(ast-test:check-det "oracle_multitype_det" (ast:oracle-validate (apply ast-test:multi LNil)) AST:Valid)
!(ast-test:check "hostbool_literal_parity"
   (and (== (ast:validate (AST:HostBool)) (ast:oracle-validate (AST:HostBool)))
        (== (ast:from-bnf (AST:HostBool)) (ast:oracle-from-bnf (AST:HostBool)))))

!(let $t (ast:list->tuple (LCons + (LCons 1 (LCons 2 LNil))))
   (ast-test:check "tuple2list_active_plus"
     (== (ast:tuple->list $t) (LCons + (LCons 1 (LCons 2 LNil))))))
!(let $t (ast:list->tuple (LCons boom-fn (LCons 1 LNil)))
   (ast-test:check "tuple2list_active_boom"
     (== (ast:tuple->list $t) (LCons boom-fn (LCons 1 LNil)))))
!(let $lv (list:from (1 2))
   (ast-test:check "tuple2list_empty_lv_invalid"
     (and (== (ast:tuple->list ()) LNil)
       (and (== (ast:tuple->list $lv) (LCons 1 (LCons 2 LNil)))
            (is-fault (ast:tuple->list 42))))))
!(bind! &ast-test-se-log (new-space))
(= (ast-test:side-eff $x) (let $_ (add-atom &ast-test-se-log (FIRED $x)) 42))
(= (ast-test:ret-empty $x) (empty))
!(let* (($tp-se (ast:list->tuple (LCons ast-test:side-eff (LCons 1 LNil))))
        ($back-se (ast:tuple->list $tp-se))
        ($fired (collapse (match &ast-test-se-log $a $a)))
        ($tp-emp (ast:list->tuple (LCons ast-test:ret-empty (LCons 1 LNil))))
        ($back-emp (collapse (ast:tuple->list $tp-emp)))
        ($tp-plus1 (ast:list->tuple (LCons + (LCons 1 LNil))))
        ($back-plus1 (ast:tuple->list $tp-plus1))
        ($tp-if1 (ast:list->tuple (LCons if (LCons 1 LNil))))
        ($back-if1 (ast:tuple->list $tp-if1)))
   (ast-test:check "tuple2list_inert_side_effect_empty_partial"
     (and (== $back-se (LCons ast-test:side-eff (LCons 1 LNil)))
       (and (== $fired ())
         (and (== $back-emp ((LCons ast-test:ret-empty (LCons 1 LNil))))
           (and (== $back-plus1 (LCons + (LCons 1 LNil)))
                (== $back-if1 (LCons if (LCons 1 LNil)))))))))
!(let* (($lv-start (ast:list->listval (LCons function (LCons 1 LNil))))
        ($lv-mid (ast:list->listval (LCons 1 (LCons function (LCons 2 LNil)))))
        ($lv-end (ast:list->listval (LCons 1 (LCons 2 (LCons function LNil))))))
   (ast-test:check "decons_function_start_mid_end"
     (and (== (ast:listval->list $lv-start) (LCons function (LCons 1 LNil)))
       (and (== (ast:listval->list $lv-mid) (LCons 1 (LCons function (LCons 2 LNil))))
         (and (== (ast:listval->list $lv-end) (LCons 1 (LCons 2 (LCons function LNil))))
           (and (== (ast:dedup-fast (LCons function (LCons 1 (LCons function LNil))))
                    (LCons function (LCons 1 LNil)))
             (and (== (ast:dedup-fast (LCons 1 (LCons function (LCons 2 (LCons function LNil)))))
                      (LCons 1 (LCons function (LCons 2 LNil))))
               (and (== (ast:dedup-fast (LCons 1 (LCons 2 (LCons function LNil))))
                        (LCons 1 (LCons 2 (LCons function LNil))))
                 (and (== (ast:dedup-fast (LCons function (LCons 1 (LCons 1.0 (LCons function LNil)))))
                          (LCons function (LCons 1 LNil)))
                      (== (ast:dedup-fast (LCons 1.0 (LCons function (LCons 1 (LCons function LNil)))))
                          (LCons 1.0 (LCons function LNil))))))))))))

!(ast-test:check "alpha_eq_int_float_fault"
   (and (is-fault (ast:alpha-eq? (lit-int 1) (lit-int 1.0)))
        (== (ast:alpha-eq? (lit-int 1) (lit-int 1.0)) (ast:oracle-alpha-eq? (lit-int 1) (lit-int 1.0)))))

!(let $o (ast:open-oracle)
   (let* (($p1 (== (ast:canonical? (lambda (some "x") (bogus 1 2)))
                   (ast:oracle-run $o ast-op:canonical? (LCons (lambda (some "x") (bogus 1 2)) LNil))))
          ($p2 (== (ast:canonical? (mlambda 2 (LCons "a" (LCons "b" LNil)) (bogus 1 2)))
                   (ast:oracle-run $o ast-op:canonical? (LCons (mlambda 2 (LCons "a" (LCons "b" LNil)) (bogus 1 2)) LNil))))
          ($p3 (== (ast:canonical? (apply "f" (LCons (lambda (some "x") (bvar 0)) (LCons (bogus 1 2) LNil))))
                   (ast:oracle-run $o ast-op:canonical? (LCons (apply "f" (LCons (lambda (some "x") (bvar 0)) (LCons (bogus 1 2) LNil))) LNil))))
          ($p4 (== (ast:no-subst? (subst (fvar "x") (bogus 1 2)))
                   (ast:oracle-run $o ast-op:no-subst? (LCons (subst (fvar "x") (bogus 1 2)) LNil))))
          ($p5 (== (ast:binder-free? (lambda none (bogus 1 2)))
                   (ast:oracle-run $o ast-op:binder-free? (LCons (lambda none (bogus 1 2)) LNil))))
          ($p6 (== (ast:capture-depth "x" 0 (apply "f" (LCons (fvar "x") (LCons (bogus 1 2) LNil))))
                   (ast:oracle-run $o ast-op:capture-depth (LCons "x" (LCons 0 (LCons (apply "f" (LCons (fvar "x") (LCons (bogus 1 2) LNil))) LNil))))))
          ($o1 (== (ast:names (apply "f" (LCons (bogusA 1) (LCons (bogusB 2) LNil))))
                   (ast:oracle-run $o ast-op:names (LCons (apply "f" (LCons (bogusA 1) (LCons (bogusB 2) LNil))) LNil))))
          ($o2 (== (ast:names (coll bag (LCons (bogusA 1) LNil) bogusRest))
                   (ast:oracle-run $o ast-op:names (LCons (coll bag (LCons (bogusA 1) LNil) bogusRest) LNil))))
          ($o3 (== (ast:shift 0 -1 (apply "f" (LCons (bvar 0) (LCons (bogus 1) LNil))))
                   (ast:oracle-run $o ast-op:shift (LCons 0 (LCons -1 (LCons (apply "f" (LCons (bvar 0) (LCons (bogus 1) LNil))) LNil))))))
          ($raw (== (ast:run-oracle $o (LangDef:DeterministicCall ast-op:validate (fvar "ok"))) AST:Valid))
          ($_ (ast:close-oracle $o)))
     ((ast-test:check "pred_cap_malformed_parity"
        (and $p1 (and $p2 (and $p3 (and $p4 (and $p5 $p6))))))
      (ast-test:check "fault_order_parity" (and $o1 (and $o2 $o3)))
      (ast-test:check "run_oracle_direct" $raw))))

!(ast-test:check "corrupt_strmap_handles"
   (and (is-fault (ast:str-map-get (AstStrMap 0 42) "a"))
     (and (is-fault (ast:str-map-get (AstStrMap 8 42) "a"))
       (and (is-fault (ast:str-map-buckets (AstStrMap 8 42)))
         (and (is-fault (ast:str-map-groups (AstStrMap 8 42)))
              (is-fault (ast:subst-many (AstStrMap 0 42) (fvar "x"))))))))

!(let* (($m-badvs (AstStrMap 1 (list:from ((LCons ("a" 42) LNil)))))
        ($m-badbkt (AstStrMap 1 (list:from (42))))
        ($m-badtail (AstStrMap 1 (list:from ((LCons ("a" (LCons 1 42)) LNil))))))
   (ast-test:check "corrupt_strmap_bucket_value_lists"
     (and (is-fault (ast:str-map-get-all $m-badvs "a"))
       (and (is-fault (ast:str-map-get $m-badvs "a"))
         (and (is-fault (ast:str-map-has? $m-badvs "a"))
           (and (is-fault (ast:str-map-groups $m-badvs))
             (and (is-fault (ast:str-map-buckets $m-badvs))
               (and (is-fault (ast:str-map-buckets $m-badbkt))
                 (and (is-fault (ast:str-set-has? (AstStrSet $m-badvs) "a"))
                   (and (is-fault (ast:subst-many $m-badvs (fvar "a")))
                     (and (is-fault (ast:str-map-get-all $m-badtail "a"))
                          (is-fault (ast:str-map-groups $m-badtail)))))))))))))

!(let $sp (new-space)
   (ast-test:check "corrupt_mapspace_handles"
     (and (is-fault (ast:map-space-get (AstMapSpace map 42) "a"))
       (and (is-fault (ast:map-space-put! (AstMapSpace map 42) "a" 1))
         (and (is-fault (ast:map-space-put! (AstMapSpace plain 42) "a" 1))
              (is-fault (ast:map-space-get (AstMapSpace bogus $sp) "a")))))))

!(ast-test:check "combinator_shape_guards"
   (and (is-fault (ast:cata count-nodes-alg (coll bogus LNil none)))
     (and (is-fault (ast:cata count-nodes-alg (lambda bogus (bvar 0))))
       (and (is-fault (ast:cata count-nodes-alg (spanned (fvar "x") bogus)))
         (and (is-fault (ast:fold-scoped max-depth-alg ast:depth-push 0 (coll bogus LNil none)))
           (and (is-fault (ast:fold-scoped max-depth-alg ast:depth-push 0 (mlambda 1 bogus (bvar 0))))
             (and (is-fault (ast:fold-acc acc-events-step ast:depth-push 0 LNil (coll bogus LNil none)))
                  (is-fault (ast:fold-acc acc-events-step ast:depth-push 0 LNil (lambda bogus (bvar 0)))))))))))

!(ast-test:check "combinator_mlambda_arity_guards"
   (and (is-fault (ast:cata count-nodes-alg (mlambda -2 LNil (bvar 0))))
     (and (is-fault (ast:fold-scoped max-depth-alg ast:depth-push 0 (mlambda "bad" LNil (bvar 0))))
       (and (is-fault (ast:fold-scoped max-depth-alg ast:depth-push 0 (mlambda -2 LNil (bvar 0))))
         (and (is-fault (ast:fold-acc acc-events-step ast:depth-push 0 LNil (mlambda "bad" LNil (fvar "x"))))
              (is-fault (ast:map-scoped prefix-fvar-leaf ast:depth-push 0 (mlambda "bad" LNil (bvar 0)))))))))

!(ast-test:check "fold_acc_fault_priority"
   (== (ast:fold-acc acc-events-step ast:depth-push 0 LNil (apply "f" (LCons (bogus 1) 42)))
       (AST:Fault "fold-acc-malformed" (bogus 1))))

!(ast-test:check "list_and_push_helpers"
   (and (== (ast:list-reverse (LCons 1 (LCons 2 LNil))) (LCons 2 (LCons 1 LNil)))
     (and (== (ast:list-reverse-acc (LCons 1 LNil) (LCons 9 LNil)) (LCons 1 (LCons 9 LNil)))
       (and (== (ast:list-length-acc (LCons 1 (LCons 2 LNil)) 3) 5)
            (== (ast:const-push "env" single none) "env")))))

!(ast-test:check "symbol_literal_special_form"
   (== (ast:to-bnf (lit-symbol "function")) function))
!(ast-test:check "label_symbol_special_form"
   (== (ast:core->term (ast-v1:apply (ast-v1:label-symbol "function") (ast-v1:terms-nil)))
       (apply function LNil)))
!(let $t (ast:list->tuple (LCons function (LCons 1 LNil)))
   (ast-test:check "tuple_special_form" (== (ast:tuple->list $t) (LCons function (LCons 1 LNil)))))
!(ast-test:check "binder_hints_and_remainder"
   (== (ast:all-names (lambda (some "a") (mlambda 2 (LCons "n" (LCons "n" LNil))
         (coll vec (LCons (fvar "x") LNil) (some "r")))))
       (LCons "a" (LCons "n" (LCons "n" (LCons "x" (LCons "r" LNil)))))))
!(ast-test:check "improper_hints_rejected"
   (is-fault (ast:all-names (mlambda 2 (LCons "a" "bad") (fvar "x")))))
!(ast-test:check "labels_repeat_in_order"
   (== (ast:labels (apply "F" (LCons (coll vec (LCons (apply "G" LNil) LNil) (some "r"))
                (LCons (apply "F" LNil) LNil))))
       (LCons "F" (LCons "G" (LCons "F" LNil)))))
!(ast-test:check "composed_under_binders"
   (let* (($body (lambda (some "z") (subst (fvar "x") (fvar "z"))))
          ($x (apply "K" (LCons (fvar "z") LNil)))
          ($u (bvar 0))
          ($left (ast:subst "z" $u (ast:subst "x" $x $body)))
          ($right (ast:subst "x" (ast:subst "z" $u $x) (ast:subst "z" $u $body))))
      (and (== $left $right)
           (== $right (lambda (some "z") (subst (apply "K" (LCons (bvar 2) LNil)) (bvar 1)))))))

!(ast-test:check "oracle_wrappers_complete"
   (and (== (ast:oracle-term->core (fvar "x")) (ast-v1:fvar "x"))
     (and (ast:oracle-no-subst? (t-lam))
       (and (ast:oracle-binder-free? (t-coll-all))
         (and (== (ast:oracle-fvars (t-coll-all)) (ast:fvars (t-coll-all)))
           (and (== (ast:oracle-names (t-coll-all)) (ast:names (t-coll-all)))
             (and (== (ast:oracle-rests (t-coll-all)) (ast:rests (t-coll-all)))
               (and (== (ast:oracle-vector-rests (t-coll-all)) (ast:vector-rests (t-coll-all)))
                 (and (== (ast:oracle-bag-rests (t-coll-all)) (ast:bag-rests (t-coll-all)))
                   (and (== (ast:oracle-kinded-rests (t-coll-all)) (ast:kinded-rests (t-coll-all)))
                     (== (ast:oracle-reduce-subst (t-subst-nested)) (ast:reduce-subst (t-subst-nested)))))))))))))
'''


def extract_expected_case_ids(suite_body: str) -> list[str]:
    ids = EXPECTED_ID_RE.findall(suite_body)
    counts = Counter(ids)
    dups = [k for k, v in counts.items() if v > 1]
    if dups:
        raise RuntimeError(f"Duplicate expected case IDs in SUITE_BODY: {dups}")
    return ids


def run_functional_suite(cetta: Path) -> bool:
    expected_ids = extract_expected_case_ids(SUITE_BODY)
    expected_set = set(expected_ids)
    lane_observed: dict[str, set[str]] = {}
    all_ok = True

    for lane_name, lane_args in LANES:
        code = lane_imports(lane_name, ["lib_ast", "lib_bnf", "tcalc"]) + "\n" + SUITE_BODY
        raw_out, raw_err, lines, dt = run_metta(cetta, lane_args, code)
        errors: list[str] = []

        if "(Error " in raw_out or "(Error " in raw_err or "error:" in raw_err.lower():
            errors.append(f"raw Error output detected (stderr={raw_err[:200]!r})")

        checks: list[tuple[str, str]] = []
        unexpected_lines: list[str] = []
        for line in lines:
            found = CHECK_RE.findall(line)
            checks.extend(found)
            rem = CHECK_RE.sub("", line)
            rem = re.sub(r"[\s()]+", "", rem)
            if rem:
                unexpected_lines.append(line[:200])

        if unexpected_lines:
            errors.append(f"unexpected stdout lines ({len(unexpected_lines)}): {unexpected_lines[:3]}")

        obs_ids = [name for name, _ in checks]
        obs_counts = Counter(obs_ids)
        dups = sorted(k for k, v in obs_counts.items() if v > 1)
        if dups:
            errors.append(f"duplicate case IDs ({len(dups)}): {dups[:5]}")

        failed = [(n, v) for n, v in checks if v != "PASS"]
        if failed:
            errors.append(f"failed cases ({len(failed)}): {failed[:10]}")

        obs_set = set(obs_ids)
        missing = sorted(expected_set - obs_set)
        extra = sorted(obs_set - expected_set)
        if missing:
            errors.append(f"missing cases ({len(missing)}): {missing[:10]}")
        if extra:
            errors.append(f"extra cases ({len(extra)}): {extra[:10]}")

        lane_observed[lane_name] = obs_set
        passed = sum(1 for _, v in checks if v == "PASS")
        status = "PASS" if not errors else "FAIL"
        print(f"[{lane_name:14s}] {passed}/{len(expected_ids)} {status} ({dt:.2f}s)")
        if errors:
            all_ok = False
            for err in errors:
                print(f"  ERROR: {err}")

    ref_lane = LANES[0][0]
    ref_set = lane_observed[ref_lane]
    for lane_name, _ in LANES[1:]:
        if lane_observed[lane_name] != ref_set:
            all_ok = False
            print(
                f"  CROSS-LANE MISMATCH: {lane_name} ({len(lane_observed[lane_name])}) "
                f"!= {ref_lane} ({len(ref_set)})"
            )

    return all_ok


BENCH_DEDUP = r'''
(= (mk-dup-list $i $n)
   (if (>= $i $n) LNil
       (LCons (format-args "k{}" ((% $i 50))) (mk-dup-list (+ $i 1) $n))))
(= (old-member $x LNil) False)
(= (old-member $x (LCons $h $t)) (if (== $x $h) True (old-member $x $t)))
(= (old-dedup-acc LNil $seen) LNil)
(= (old-dedup-acc (LCons $x $xs) $seen)
   (if (old-member $x $seen)
       (old-dedup-acc $xs $seen)
       (LCons $x (old-dedup-acc $xs (LCons $x $seen)))))
(= (old-dedup $xs) (old-dedup-acc $xs LNil))
'''

BENCH_TRAVERSAL = r'''
(= (mk-wide-args $i $n)
   (if (>= $i $n) LNil
       (LCons (lambda (some "x") (apply "F" (LCons (bvar 0) (LCons (fvar (format-args "v{}" ($i))) LNil))))
              (mk-wide-args (+ $i 1) $n))))
(= (old-append LNil $ys) $ys)
(= (old-append (LCons $h $t) $ys) (LCons $h (old-append $t $ys)))
(= (old-names $p)
   (case $p
     (((fvar $n) (LCons $n LNil))
      ((bvar $i) LNil)
      ((apply $l $args) (old-names-list $args))
      ((coll $k $elems none) (old-names-list $elems))
      ((coll $k $elems (some $r)) (old-append (old-names-list $elems) (LCons $r LNil)))
      ((lambda $o $b) (old-names $b))
      ((mlambda $k $ns $b) (old-names $b))
      ((subst $b $v) (old-append (old-names $b) (old-names $v))))))
(= (old-names-list LNil) LNil)
(= (old-names-list (LCons $p $ps)) (old-append (old-names $p) (old-names-list $ps)))
(= (mk-left-chain $i $n $acc)
   (if (>= $i $n) $acc
       (mk-left-chain (+ $i 1) $n (subst $acc (fvar (format-args "v{}" ($i)))))))
'''

BENCH_LOOKUP = r'''
(= (mk-pairs $i $n)
   (if (>= $i $n) LNil
       (LCons ((format-args "key_{}" ($i)) $i) (mk-pairs (+ $i 1) $n))))
(= (old-lookup LNil $k) none)
(= (old-lookup (LCons ($k0 $v) $rest) $k)
   (if (== $k $k0) (some $v) (old-lookup $rest $k)))
(= (run-old-lookups $alist $i $n $acc)
   (if (>= $i $n) $acc
       (let (some $v) (old-lookup $alist (format-args "key_{}" ((% $i 200))))
         (run-old-lookups $alist (+ $i 1) $n (+ $acc $v)))))
(= (run-new-lookups $map $i $n $acc)
   (if (>= $i $n) $acc
       (let (some $v) (ast:str-map-get $map (format-args "key_{}" ((% $i 200))))
         (run-new-lookups $map (+ $i 1) $n (+ $acc $v)))))
'''


def run_benchmarks(cetta: Path) -> None:
    print("\n=== Performance Benchmarks (--lang petta, in-process repeated loops) ===")
    imp = lane_imports("petta-base", ["lib_ast"])

    for n, reps in ((50, 50), (200, 20), (500, 10)):
        gen = f'''
(= (mk-uniq-dups $i $n)
   (if (>= $i $n) LNil
       (LCons (format-args "item_{{}}" ((% $i {n // 2}))) (mk-uniq-dups (+ $i 1) $n))))
(= (loop-old $xs $k $acc) (if (<= $k 0) $acc (loop-old $xs (- $k 1) (ast:list-length (old-dedup $xs)))))
(= (loop-new $xs $k $acc) (if (<= $k 0) $acc (loop-new $xs (- $k 1) (ast:list-length (ast:dedup-fast $xs)))))
'''
        code_old = imp + BENCH_DEDUP + gen + f"\n!(let $xs (mk-uniq-dups 0 {n}) (loop-old $xs {reps} 0))\n"
        code_new = imp + BENCH_DEDUP + gen + f"\n!(let $xs (mk-uniq-dups 0 {n}) (loop-new $xs {reps} 0))\n"
        _, _, out_old, t_old = run_metta(cetta, ["--lang", "petta"], code_old)
        _, _, out_new, t_new = run_metta(cetta, ["--lang", "petta"], code_new)
        assert out_old == out_new, (out_old, out_new)
        ratio = t_old / t_new if t_new > 0 else 0.0
        print(f"  dedup n={n:3d} x{reps:2d} (uniq={out_new[-1]}): old O(n^2)={t_old*1000:7.1f}ms  ast:dedup-fast={t_new*1000:7.1f}ms  speedup={ratio:.2f}x")

    for n, reps in ((200, 20), (500, 10)):
        loop = '''
(= (loop-old-t $t $k $acc) (if (<= $k 0) $acc (loop-old-t $t (- $k 1) (ast:list-length (old-names $t)))))
(= (loop-new-t $t $k $acc) (if (<= $k 0) $acc (loop-new-t $t (- $k 1) (ast:list-length (ast:names $t)))))
'''
        code_old = imp + BENCH_TRAVERSAL + loop + f'\n!(let $t (apply "Root" (mk-wide-args 0 {n})) (loop-old-t $t {reps} 0))\n'
        code_new = imp + BENCH_TRAVERSAL + loop + f'\n!(let $t (apply "Root" (mk-wide-args 0 {n})) (loop-new-t $t {reps} 0))\n'
        _, _, out_old, t_old = run_metta(cetta, ["--lang", "petta"], code_old)
        _, _, out_new, t_new = run_metta(cetta, ["--lang", "petta"], code_new)
        assert out_old == out_new, (out_old, out_new)
        ratio = t_old / t_new if t_new > 0 else 0.0
        print(f"  ast:names wide n={n:3d} x{reps:2d}: old append={t_old*1000:7.1f}ms  ast:names(diff-list)={t_new*1000:7.1f}ms  speedup={ratio:.2f}x")

    loop = '''
(= (loop-old-t $t $k $acc) (if (<= $k 0) $acc (loop-old-t $t (- $k 1) (ast:list-length (old-names $t)))))
(= (loop-new-t $t $k $acc) (if (<= $k 0) $acc (loop-new-t $t (- $k 1) (ast:list-length (ast:names $t)))))
'''
    code_old = imp + BENCH_TRAVERSAL + loop + '\n!(let $t (mk-left-chain 0 250 (fvar "base")) (loop-old-t $t 10 0))\n'
    code_new = imp + BENCH_TRAVERSAL + loop + '\n!(let $t (mk-left-chain 0 250 (fvar "base")) (loop-new-t $t 10 0))\n'
    _, _, out_old, t_old = run_metta(cetta, ["--lang", "petta"], code_old)
    _, _, out_new, t_new = run_metta(cetta, ["--lang", "petta"], code_new)
    assert out_old == out_new, (out_old, out_new)
    ratio = t_old / t_new if t_new > 0 else 0.0
    print(f"  ast:names left-chain n=250 x10: old O(n^2) append={t_old*1000:7.1f}ms  ast:names O(n)={t_new*1000:7.1f}ms  speedup={ratio:.2f}x")

    code_old = imp + BENCH_LOOKUP + "\n!(let $p (mk-pairs 0 200) (run-old-lookups $p 0 2000 0))\n"
    code_new = imp + BENCH_LOOKUP + "\n!(let $p (mk-pairs 0 200) (let $m (ast:str-map-build-unique $p) (run-new-lookups $m 0 2000 0)))\n"
    _, _, out_old, t_old = run_metta(cetta, ["--lang", "petta"], code_old)
    _, _, out_new, t_new = run_metta(cetta, ["--lang", "petta"], code_new)
    assert out_old == out_new, (out_old, out_new)
    ratio = t_old / t_new if t_new > 0 else 0.0
    print(f"  str-map 2000x lookup (200 keys, sum={out_new[-1]}): linear={t_old*1000:7.1f}ms  ast:str-map={t_new*1000:7.1f}ms  speedup={ratio:.2f}x")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cetta", type=Path, default=DEFAULT_CETTA)
    ap.add_argument("--skip-bench", action="store_true")
    args = ap.parse_args()
    cetta = args.cetta.resolve()
    ok = run_functional_suite(cetta)
    if not args.skip_bench:
        run_benchmarks(cetta)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
