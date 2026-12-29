#!/bin/sh
# Verification suite for Parametric Valuation (V) & Resolver (R) over Focus (F)
# engines and transactional commitment (lib/tcalc_gslt_resolve.metta).
#   sh tests/tcalc/modules/resolve/run.sh CETTA [WORK]
set -eu

bin="${1:-./cetta}"
root=$(pwd)

is_he=0
case "$(basename "$bin")" in
    he_engine.py|metta-repl*) is_he=1 ;;
esac
if [ "${TCALC_SCRIPT_LANGUAGE:-}" = "he" ]; then
    is_he=1
fi
if [ "$is_he" -eq 1 ]; then
    resolve_lib="$root/lib/tcalc_gslt_profile_pure.metta"
else
    resolve_lib="$root/lib/tcalc_gslt_resolve.metta"
fi

ctrl="$root/tests/tcalc/modules/control"
cek="$root/tests/tcalc/modules/cek"
logic="$root/tests/tcalc/modules/logic"
scoped="$ctrl/ScopedImplication.module"
multi="$cek/MultiSortLet.module"
rel="$logic/RelationalLogic.module"

cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-resolve.XXXXXX")
    cleanup=1
fi
trap '[ "$cleanup" -eq 1 ] && rm -rf "$work"' EXIT

PASS=0
FAIL=0

strip_preamble() {
    raw_in=$1
    body_in=$2
    out=$(printf '%s\n' "$raw_in" | sed '1{/^true$/d;}')
    if [ "$is_he" -eq 1 ]; then
        binds=$(printf '%s\n' "$body_in" | grep -c '^!(bind! ' || true)
        while [ "$binds" -gt 0 ]; do
            out=$(printf '%s\n' "$out" | sed '1{/^()$/d;}')
            binds=$((binds - 1))
        done
    fi
    printf '%s\n' "$out"
}

run_prog() {
    name=$1
    expected=$2
    body=$3
    f="$work/$name.metta"
    printf '%s\n' "$body" > "$f"
    raw=$("$bin" "$f" 2>&1) || {
        echo "FAIL [$name]: nonzero exit: $raw"
        FAIL=$((FAIL + 1))
        return
    }
    got=$(strip_preamble "$raw" "$body")
    lines=$(printf '%s\n' "$got" | wc -l)
    if [ "$lines" -ne 1 ]; then
        echo "FAIL [$name]: expected 1 deterministic result, got $lines lines:"
        printf '%s\n' "$got"
        FAIL=$((FAIL + 1))
        return
    fi
    if [ "$got" = "$expected" ]; then
        PASS=$((PASS + 1))
    else
        echo "FAIL [$name]:"
        echo "  expected: $expected"
        echo "  got:      $got"
        FAIL=$((FAIL + 1))
    fi
}

run_prefix() {
    name=$1
    prefix=$2
    body=$3
    f="$work/$name.metta"
    printf '%s\n' "$body" > "$f"
    raw=$("$bin" "$f" 2>&1) || {
        echo "FAIL [$name]: nonzero exit: $raw"
        FAIL=$((FAIL + 1))
        return
    }
    got=$(strip_preamble "$raw" "$body")
    case "$got" in
        "$prefix"*)
            PASS=$((PASS + 1))
            ;;
        *)
            echo "FAIL [$name]:"
            echo "  expected prefix: $prefix"
            echo "  got:             $got"
            FAIL=$((FAIL + 1))
            ;;
    esac
}

LDECL='(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (mode "Good" (in)) (universal "Forall") (fuel 200))'
MS='(evaluation (values "True" "False" "Zero" "One" "Lam") (strict "And" 0) (strict "If" 0) (strict "Let" 0))'

# ==============================================================================
# 1. Static Attainability Boundaries (ResolverAttainment theorems in CeTTa!)
# ==============================================================================

# 1a. Powerset is idempotent yet NOT totally ordered -> argmax MUST be checked!
run_prefix "invalid_powerset_argmax" \
  "(tcalc:resolve-invalid \"point selection requires a totally ordered valuation\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve-check (profile (valuation powerset) (resolver argmax)))"

# 1b. Stochastic weighted sum is NOT point-selectable -> bare argmax MUST be checked!
run_prefix "invalid_stochastic_argmax" \
  "(tcalc:resolve-invalid \"weighted sum on stochastic measure is not point-selectable; use distribution, (sample SEED), or explicit map-mode\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve-check (profile (valuation stochastic) (resolver argmax)))"

# 1c. Raw 2D PLN STV is partially ordered -> bare argmax MUST be checked!
run_prefix "invalid_raw_pln_argmax" \
  "(tcalc:resolve-invalid \"point selection on raw PLN truth values requires a scalarizing valuation (pln-scalar expected-utility)\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve-check (profile (valuation pln) (resolver argmax)))"

# 1d. Tropical-min with argmax checked (wrong polarity)
run_prefix "invalid_tropical_min_argmax" \
  "(tcalc:resolve-invalid \"tropical-min optimizes minimum cost; use argmin or tropical-max\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve-check (profile (valuation tropical-min) (resolver argmax)))"

# 1e. Floor on non-stochastic valuation checked
run_prefix "invalid_floor_on_boolean" \
  "(tcalc:resolve-invalid \"floor is only valid on stochastic valuation\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve-check (profile (valuation boolean) (resolver argmax) (floor 0.1)))"

# 1f. Non-empty effect plan checked under lifted aggregator (distribution) and pure effects
run_prefix "invalid_effect_plan_under_lifted_dist" \
  "(tcalc:resolve-invalid \"non-empty effect plan conflicts with a pure or lifted-aggregator resolver\"" \
"!(import! &self \"$resolve_lib\")
!(bind! &s (new-space))
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution))
   ((cand a (verdict (observed yes)) (Weight 1.0) ((make &s (x))) a)))"

run_prefix "invalid_negative_stochastic_weight" \
  "(tcalc:resolve-invalid \"stochastic weight must be non-negative\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution))
   ((cand a (verdict (observed yes)) (Weight -0.5) () a)))"

run_prefix "invalid_out_of_range_pln_stv" \
  "(tcalc:resolve-invalid \"PLN STV strength and confidence must lie in [0, 1]\"" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation pln) (resolver collapse-evidence))
   ((cand a (verdict (observed yes)) (STV 1.5 0.5) () a)))"

# ==============================================================================
# 2. Totally Ordered Point Selectors: Boolean, Tropical-Min, Tropical-Max, PLN-Scalar
# ==============================================================================

# 2a. Boolean argmax picks True over False (and preserves first-maximum on ties!)
run_prog "boolean_argmax_picks_true" "(resolved b okB true ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation boolean) (resolver argmax) (effects pure))
   ((cand a (verdict (observed yes)) False () okA)
    (cand b (verdict (observed yes)) True () okB)
    (cand c (verdict (observed yes)) True () okC)))"

# 2b. Tropical-min argmin with CostOffset: preserves BOTH adjusted cost AND raw payoff!
#     a: raw 1 + offset 10 = 11; b: raw 4 + offset 2 = 6 (wins!); c: raw 3 + offset 3 = 6 (tie, b stays first!)
run_prog "tropical_min_adjusted_vs_raw_and_tie_order" \
  "(resolved b okB (Adjusted 6 raw 4 offset 2) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation tropical-min) (resolver argmin) (effects pure))
   ((cand a (verdict (observed yes)) (CostOffset 1 10) () okA)
    (cand b (verdict (observed yes)) (CostOffset 4 2) () okB)
    (cand c (verdict (observed yes)) (CostOffset 3 3) () okC)))"

# 2c. Singleton tropical-min offset distinguishes adjusted score from raw payoff (w8 ResolverAttainment check!)
run_prog "tropical_min_singleton_preserves_offset" \
  "(resolved only ans (Adjusted 7 raw 2 offset 5) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation tropical-min) (resolver argmin) (effects pure))
   ((cand only (verdict (observed yes)) (CostOffset 2 5) () ans)))"

# 2d-2e. Live transactional tropical-max commits & rollback (PeTTa)
if [ "$is_he" -eq 0 ]; then
# 2d. Tropical-max argmax with real transactional space commit (highest utility commits!)
run_prog "tropical_max_commits_best_plan" \
  "(result (resolved hi win (Adjusted 15 raw 10 offset 5) ()) () ((chosen hi)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &req (new-space))
!(bind! &out (new-space))
!(let* ((\$_a (add-atom &req (t)))
        (\$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit))
               ((cand lo (verdict (observed yes)) (Score 8) ((take &req (t)) (make &out (chosen lo))) lose)
                (cand hi (verdict (observed yes)) (ScoreOffset 10 5) ((take &req (t)) (make &out (chosen hi))) win)))))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))"

# 2e. Ranked point selector with on-commit-fail retry-next vs stop (and speculative rollback!)
run_prog "tropical_max_retry_next_rolls_back_failed_top" \
  "(result (resolved mid okMid (Adjusted 7 raw 7 offset 0) ()) ((ok mid)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &log (new-space))
!(let \$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
            ((cand lo (verdict (observed yes)) (Score 3) ((make &log (ok lo))) okLo)
             (cand top (verdict (observed yes)) (Score 10) ((make &log (tentative top)) (fail)) okTop)
             (cand mid (verdict (observed yes)) (Score 7) ((make &log (ok mid))) okMid)))
   (result \$r (collapse (get-atoms &log))))"

run_prog "tropical_max_stop_does_not_retry_and_rolls_back" \
  "(result (resolve-commit-failed top) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &log (new-space))
!(let \$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail stop))
            ((cand top (verdict (observed yes)) (Score 10) ((make &log (tentative top)) (fail)) okTop)
             (cand mid (verdict (observed yes)) (Score 7) ((make &log (ok mid))) okMid)))
   (result \$r (collapse (get-atoms &log))))"
fi

# 2f. PLN scalarized expected-utility: (STV 0.9 0.2) -> 0.18 vs (STV 0.7 0.9) -> 0.63 (high confidence wins!)
run_prog "pln_scalar_expected_utility_argmax" \
  "(resolved solid ansB (Utility 0.63 from (STV 0.7 0.9)) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation (pln-scalar expected-utility)) (resolver argmax) (effects pure))
   ((cand speculative (verdict (observed yes)) (STV 0.9 0.2) () ansA)
    (cand solid       (verdict (observed yes)) (STV 0.7 0.9) () ansB)))"

# 2g. PLN scalarized expected-utility from raw (Ev P N) counts: Ev(3,0)->STV(1.0,0.75)->0.75 beats Ev(1,0)->STV(1.0,0.5)->0.5
run_prog "pln_scalar_from_evidence_counts" \
  "(resolved strong ansS (Utility 0.75 from (STV 1.0 0.75)) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation (pln-scalar expected-utility)) (resolver argmax) (effects pure))
   ((cand single (verdict (observed yes)) (Ev 1.0 0.0) () ans1)
    (cand strong (verdict (observed yes)) (Ev 3.0 0.0) () ansS)))"

# ==============================================================================
# 3. Lifted Aggregators & Samplers: Powerset Union, Stochastic Dist/Sample/Floor, PLN Revision
# ==============================================================================

# 3a. Powerset collect-join computes exact set union (admitted where argmax was checked!)
run_prog "powerset_collect_join_union" \
  "(resolved-join (Set (a b c)) (arm1 arm2))" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation powerset) (resolver collect-join) (effects pure))
   ((cand arm1 (verdict (observed yes)) (Set (a b)) () a1)
    (cand off  (verdict (observed no))  (Set (z))   () off)
    (cand arm2 (verdict (observed yes)) (Set (b c)) () a2)))"

# 3b. Stochastic distribution normalizes weights cleanly
run_prog "stochastic_distribution_normalized" \
  "(resolved-dist ((fast 0.75) (slow 0.25)) 4.0)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution) (effects pure))
   ((cand fast (verdict (observed yes)) (Weight 3.0) () f)
    (cand dead (verdict (observed no))  (Weight 9.0) () d)
    (cand slow (verdict (observed yes)) (Weight 1.0) () s)))"

# 3c. Zero-weight starvation prevented by (floor 0.5) vs zero probability with default (floor 0.0)
run_prog "stochastic_floor_prevents_zero_starvation" \
  "(resolved-dist ((starved 0.25) (heavy 0.75)) 2.0)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution) (floor 0.5) (effects pure))
   ((cand starved (verdict (observed yes)) (Weight 0.0) () s)
    (cand heavy   (verdict (observed yes)) (Weight 1.0) () h)))"

run_prog "stochastic_all_zero_no_floor_exhausts" "(resolve-exhausted zero-weight)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution) (effects pure))
   ((cand z1 (verdict (observed yes)) (Weight 0.0) () a)
    (cand z2 (verdict (observed yes)) (Weight 0.0) () b)))"

# 3d. Deterministic inverse-CDF Gillespie sampling selects distinct arms across seeds + commits space! (PeTTa)
if [ "$is_he" -eq 0 ]; then
run_prog "stochastic_sample_deterministic_seeds" \
  "(result (resolved-sample low ansL (Prob 0.25) ()) (resolved-sample high ansH (Prob 0.75) ()) ((hit low) (hit high)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &hits (new-space))
!(let* ((\$r1 (tcalc:resolve (profile (valuation stochastic) (resolver (sample 2)) (effects speculative-commit))
               ((cand low  (verdict (observed yes)) (Weight 1.0) ((make &hits (hit low)))  ansL)
                (cand high (verdict (observed yes)) (Weight 3.0) ((make &hits (hit high))) ansH))))
        (\$r2 (tcalc:resolve (profile (valuation stochastic) (resolver (sample 1)) (effects speculative-commit))
               ((cand low  (verdict (observed yes)) (Weight 1.0) ((make &hits (hit low)))  ansL)
                (cand high (verdict (observed yes)) (Weight 3.0) ((make &hits (hit high))) ansH)))))
   (result \$r1 \$r2 (collapse (get-atoms &hits))))"
fi

# 3d-2. Floor enables sampling an otherwise zero-weight candidate; without floor same seed never picks it
run_prog "stochastic_sample_floor_vs_starved" \
  "(result (resolved-sample starved ansS (Prob 0.25) ()) (resolved-sample heavy ansH (Prob 1.0) ()))" \
"!(import! &self \"$resolve_lib\")
!(let* ((\$withFloor (tcalc:resolve (profile (valuation stochastic) (resolver (sample 2)) (floor 0.5) (effects pure))
                      ((cand starved (verdict (observed yes)) (Weight 0.0) () ansS)
                       (cand heavy   (verdict (observed yes)) (Weight 1.0) () ansH))))
        (\$noFloor   (tcalc:resolve (profile (valuation stochastic) (resolver (sample 2)) (effects pure))
                      ((cand starved (verdict (observed yes)) (Weight 0.0) () ansS)
                       (cand heavy   (verdict (observed yes)) (Weight 1.0) () ansH)))))
   (result \$withFloor \$noFloor))"

# 3e. Explicit map-mode on stochastic selects highest rate cleanly
run_prog "stochastic_explicit_map_mode" "(resolved fast f (Weight 3.0) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver map-mode) (effects pure))
   ((cand slow (verdict (observed yes)) (Weight 1.0) () s)
    (cand fast (verdict (observed yes)) (Weight 3.0) () f)))"

# 3f. PLN lifted collapse-evidence pools positive/negative evidence counts & handles n0=0 safely
run_prog "pln_collapse_evidence_revision" \
  "(resolved-evidence (Ev 3.0 1.0) (STV 0.75 0.8) (src1 src2))" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation pln) (resolver collapse-evidence) (effects pure))
   ((cand src1 (verdict (observed yes)) (Ev 2.0 0.0) () s1)
    (cand src2 (verdict (observed yes)) (Ev 1.0 1.0) () s2)))"

run_prog "pln_collapse_zero_evidence_safe" \
  "(resolved-evidence (Ev 0.0 0.0) (STV 0.5 0.0) (emptySrc))" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation pln) (resolver collapse-evidence) (effects pure))
   ((cand emptySrc (verdict (observed yes)) (Ev 0.0 0.0) () e)))"

# ==============================================================================
# 4. LEST Resource Budget & Pending Guard Honesty (Global vs Ordered!)
# ==============================================================================

# 4a. Global argmax hits LEST budget=1 with 2 candidates -> honest (resolve-unknown budget (a))!
run_prog "lest_budget_stops_global_argmax_honestly" "(resolve-unknown budget (a))" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects pure) (budget 1))
   ((cand a (verdict (observed yes)) (Score 5) () okA)
    (cand b (verdict (observed yes)) (Score 9) () okB)))"

# 4b. Ordered first-commit with budget=1 commits candidate 1 WITHOUT spending budget on candidate 2!
run_prog "lest_budget_first_commit_short_circuits" "(resolved a okA (Adjusted 5 raw 5 offset 0) ())" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation tropical-max) (resolver first-commit) (effects pure) (budget 1))
   ((cand a (verdict (observed yes)) (Score 5) () okA)
    (cand b (verdict (observed yes)) (Score 9) () okB)))"

# 4c. Pending guard inside global argmax MUST NOT be silently dropped -> (resolve-pending unc unknown)!
run_prog "global_argmax_preserves_pending_guard" "(resolve-pending unc unknown)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects pure))
   ((cand ok  (verdict (observed yes))     (Score 5)  () okAns)
    (cand unc (verdict (observed unknown)) (Score 99) () uncAns)))"

# ==============================================================================
# 5. End-to-End Cross-Layer Integration: All Focus (F) Engines Feeding (V, R)!
# ==============================================================================

# 5a. Agenda (control) + Flat CEK + Moded Logic guards competing in ONE tropical-max argmax profile! (PeTTa)
if [ "$is_he" -eq 0 ]; then
run_prog "cross_focus_agenda_cek_logic_in_one_resolver" \
  "(result (resolved logicPath winLogic (Adjusted 10 raw 10 offset 0) ((\"x\" \"\\\"C\\\"\"))) ((won logic)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &out (new-space))
!(let \$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit))
            ((cand agendaArm
                (obs-control (observe) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
                (Score 4) ((make &out (won agenda))) winAgenda)
             (cand cekArm
                (obs-cek (observe (target (value \"\\\"Zero\\\"\")) (fuel 4000)) \"$multi\" \"\" LNil $MS \"Exp\" \"\\\"Let\\\"(\\\"If\\\"(\\\"And\\\"(\\\"True\\\", \\\"False\\\"), \\\"Stuck\\\", \\\"Zero\\\"), ^. #0)\")
                (Score 7) ((make &out (won cek))) winCek)
             (cand logicPath
                (obs-logic \"$rel\" \"\" LNil $LDECL (\"\\\"Good\\\"(x)\" \"\\\"Path\\\"(\\\"A\\\", x)\"))
                (Score 10) ((make &out (won logic))) winLogic)))
   (result \$r (collapse (get-atoms &out))))"
fi

# 5b. Floundered logic guard inside global stochastic distribution keeps resolver pending!
run_prog "cross_focus_floundered_logic_suspends_distribution" "(resolve-pending flound floundered)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation stochastic) (resolver distribution) (effects pure))
   ((cand proved (obs-logic \"$rel\" \"\" LNil $LDECL (\"\\\"GoodScope\\\"\")) (Weight 2.0) () p)
    (cand flound (obs-logic \"$rel\" \"\" LNil $LDECL (\"\\\"Good\\\"(x)\"))   (Weight 3.0) () f)))"

# 5c. Fuel-unknown agenda guard suspends ordered first-commit without firing later arm!
run_prog "cross_focus_fuel_unknown_agenda_suspends_first_commit" "(resolve-pending a1 unknown)" \
"!(import! &self \"$resolve_lib\")
!(tcalc:resolve (profile (valuation boolean) (resolver first-commit) (effects pure))
   ((cand a1
      (obs-control (observe (fuel 1)) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
      True () ans1)
    (cand a2 (verdict (observed yes)) True () ans2)))"

# 5d. Rollback vs immediate-once discriminator inside first-commit (PeTTa)
if [ "$is_he" -eq 0 ]; then
run_prog "resolve_first_commit_rollback_vs_immediate_once" \
  "(result (resolved b okB true ()) ((b)) (resolved b okB true ()) ((tried a) (b)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &l1 (new-space))
!(bind! &l2 (new-space))
!(let* ((\$r1 (tcalc:resolve (profile (valuation boolean) (resolver first-commit) (effects speculative-commit))
               ((cand a (verdict (observed yes)) True ((make &l1 (tried a)) (fail)) okA)
                (cand b (verdict (observed yes)) True ((make &l1 (b))) okB))))
        (\$r2 (tcalc:resolve (profile (valuation boolean) (resolver first-commit) (effects immediate-once))
               ((cand a (verdict (observed yes)) True ((make &l2 (tried a)) (fail)) okA)
                (cand b (verdict (observed yes)) True ((make &l2 (b))) okB)))))
   (result \$r1 (collapse (get-atoms &l1)) \$r2 (collapse (get-atoms &l2))))"
fi

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: parametric valuation and resolver suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: parametric valuation and resolver suite ($PASS passed, 0 failed)"
