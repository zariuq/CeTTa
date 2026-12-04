#!/bin/sh
# Differential & standalone verification suite for CEK refocusing lowering
# (lib/tcalc_gslt_cek.metta).
#   sh tests/tcalc/modules/cek/run.sh CETTA [WORK]
set -eu

bin="${1:-./cetta}"
root=$(pwd)
ctrl="$root/tests/tcalc/modules/control"
cek="$root/tests/tcalc/modules/cek"
cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-cek.XXXXXX")
    cleanup=1
fi
trap '[ "$cleanup" -eq 1 ] && rm -rf "$work"' EXIT

PASS=0
FAIL=0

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
    got=$(printf '%s\n' "$raw" | sed '1{/^true$/d;}')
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
    got=$(printf '%s\n' "$raw" | sed '1{/^true$/d;}')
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

# Differential helper: compare congruence lowering (tcalc_gslt_control) and
# flat CEK refocusing (tcalc_gslt_cek) on identical module, declaration, start, target.
check_diff() {
    name=$1
    expected=$2
    mod=$3
    decl=$4
    sort=$5
    start=$6
    target=$7
    fuel=$8
    run_prog "${name}_congruence" "$expected" \
"!(import! &self \"$root/lib/tcalc_gslt_control.metta\")
!(tcalc:control-observe (observe (target (term $target)) (fuel $fuel)) \"$mod\" \"\" LNil $decl \"$sort\" $start)"
    run_prog "${name}_cek" "$expected" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value $target)) (fuel $fuel)) \"$mod\" \"\" LNil $decl \"$sort\" $start)"
}

CBV='(evaluation (values "Lam" "Ok") (strict "App" 0 1))'
CBN='(evaluation (values "Lam" "Ok") (strict "App" 0))'
RL='(evaluation (values "Lam" "Ok") (strict "App" 1 0))'
SC='(evaluation (values "True" "False" "Boom") (strict "And" 0))'
MS='(evaluation (values "True" "False" "Zero" "One" "Lam") (strict "And" 0) (strict "If" 0) (strict "Let" 0))'

# 1. Differential CBV / CBN / Right-to-Left CBV on CallByValue.module
check_diff "cbv_beta_value_arg" "(observed yes)" \
    "$ctrl/CallByValue.module" "$CBV" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Lam\"(^. #0), \"Ok\"))"' \
    '"\"Ok\""' 4000

check_diff "cbv_stuck_arg_blocks" "(observed no)" \
    "$ctrl/CallByValue.module" "$CBV" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' \
    '"\"Ok\""' 4000

check_diff "cbn_stuck_arg_ignored" "(observed yes)" \
    "$ctrl/CallByValue.module" "$CBN" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' \
    '"\"Ok\""' 4000

check_diff "rl_cbv_value_arg" "(observed yes)" \
    "$ctrl/CallByValue.module" "$RL" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Lam\"(^. #0), \"Ok\"))"' \
    '"\"Ok\""' 4000

check_diff "rl_cbv_stuck_right_blocks" "(observed no)" \
    "$ctrl/CallByValue.module" "$RL" "Term" \
    '"\"App\"(\"App\"(\"Lam\"(^. \"Lam\"(^. \"Ok\")), \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' \
    '"\"Ok\""' 4000

# 2. Differential ShortCircuit.module
check_diff "short_circuit_false_skips_loop" "(observed yes)" \
    "$ctrl/ShortCircuit.module" "$SC" "Exp" \
    '"\"And\"(\"False\", \"Loop\")"' '"\"False\""' 4000

check_diff "short_circuit_false_never_boom" "(observed no)" \
    "$ctrl/ShortCircuit.module" "$SC" "Exp" \
    '"\"And\"(\"False\", \"Loop\")"' '"\"Boom\""' 4000

check_diff "short_circuit_true_evaluates_loop" "(observed yes)" \
    "$ctrl/ShortCircuit.module" "$SC" "Exp" \
    '"\"And\"(\"True\", \"Loop\")"' '"\"Boom\""' 4000

check_diff "short_circuit_nested" "(observed yes)" \
    "$ctrl/ShortCircuit.module" "$SC" "Exp" \
    '"\"And\"(\"And\"(\"False\", \"Loop\"), \"Loop\")"' '"\"False\""' 4000

# 3. Multi-sorted cross-sort frames (Bool inside Exp) + binder-carrying frames (Let)
run_prog "multisort_let_if_and_reduces" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Zero\\\"\")) (fuel 4000))
  \"$cek/MultiSortLet.module\" \"\" LNil $MS \"Exp\"
  \"\\\"Let\\\"(\\\"If\\\"(\\\"And\\\"(\\\"True\\\", \\\"False\\\"), \\\"Stuck\\\", \\\"Zero\\\"), ^. #0)\")"

run_prog "multisort_let_strict_rhs_stuck" "(observed no)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Zero\\\"\")) (fuel 4000))
  \"$cek/MultiSortLet.module\" \"\" LNil $MS \"Exp\"
  \"\\\"Let\\\"(\\\"Stuck\\\", ^. \\\"Zero\\\")\")"

run_prog "multisort_if_lazy_else_branch" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"One\\\"\")) (fuel 4000))
  \"$cek/MultiSortLet.module\" \"\" LNil $MS \"Exp\"
  \"\\\"If\\\"(\\\"True\\\", \\\"One\\\", \\\"Stuck\\\")\")"

run_prog "multisort_bool_start_sort" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"False\\\"\")) (fuel 4000))
  \"$cek/MultiSortLet.module\" \"\" LNil $MS \"Bool\"
  \"\\\"And\\\"(\\\"True\\\", \\\"False\\\")\")"

# 4. Direct CekState observation & L-to-R vs R-to-L frame-order witness
run_prog "raw_cek_state_target" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (term \"\\\"CekReduce_Exp\\\"(\\\"And\\\"(\\\"False\\\", \\\"Loop\\\"), \\\"CekHalt_Exp\\\")\")) (fuel 4000))
  \"$ctrl/ShortCircuit.module\" \"\" LNil $SC \"Exp\"
  \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")"

# Non-strict contraction rule (Thunk is neither value nor strict: lifts CekEval -> CekEval)
run_prog "nonstrict_thunk_lifts_eval_to_eval" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"One\\\"\")) (fuel 4000))
  \"$cek/MultiSortLet.module\" \"\" LNil $MS \"Exp\"
  \"\\\"Let\\\"(\\\"Thunk\\\"(\\\"If\\\"(\\\"True\\\", \\\"One\\\", \\\"Stuck\\\")), ^. #0)\")"

# L-to-R vs R-to-L order witness: App(App(Ok,Ok), App(Lam(x.x), Ok))
# Under L-to-R, left arg App(Ok,Ok) gets stuck BEFORE right arg App(Lam(x.x), Ok) is ever reduced.
# Under R-to-L, right arg App(Lam(x.x), Ok) IS reduced into CekReduce_Term first!
run_prog "order_lr_never_reduces_right_arg" "(observed no)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (term \"\\\"CekReduce_Term\\\"(\\\"App\\\"(\\\"Lam\\\"(^. #0), \\\"Ok\\\"), \\\"CekFrame_App_0\\\"(\\\"App\\\"(\\\"Ok\\\", \\\"Ok\\\"), \\\"CekHalt_Term\\\"))\")) (fuel 4000))
  \"$ctrl/CallByValue.module\" \"\" LNil $CBV \"Term\"
  \"\\\"App\\\"(\\\"App\\\"(\\\"Ok\\\", \\\"Ok\\\"), \\\"App\\\"(\\\"Lam\\\"(^. #0), \\\"Ok\\\"))\")"

run_prog "order_rl_reduces_right_arg_first" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (term \"\\\"CekReduce_Term\\\"(\\\"App\\\"(\\\"Lam\\\"(^. #0), \\\"Ok\\\"), \\\"CekFrame_App_0\\\"(\\\"App\\\"(\\\"Ok\\\", \\\"Ok\\\"), \\\"CekHalt_Term\\\"))\")) (fuel 4000))
  \"$ctrl/CallByValue.module\" \"\" LNil $RL \"Term\"
  \"\\\"App\\\"(\\\"App\\\"(\\\"Ok\\\", \\\"Ok\\\"), \\\"App\\\"(\\\"Lam\\\"(^. #0), \\\"Ok\\\"))\")"

# 5. Capture hygiene: original rule variable named cekK must not collide with fresh continuation var
run_prog "capture_hygiene_cekK" "(observed yes)" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Val\\\"\")) (fuel 4000))
  \"$cek/CekCapture.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)) \"Exp\"
  \"\\\"Wrap\\\"(\\\"Wrap\\\"(\\\"Val\\\"))\")"

# 6. Flatness check: zero step premises in generated CEK language
run_prog "cek_flat_no_step_premises" "true" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(case (tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil $MS)
   (((tcalc:cek-generated (language \$n \$s \$g \$e \$rules) \$ctrl \$names \$cnt)
     (case (cek:no-step-premises \$rules) (((Ok ok) True) (\$bad False))))
    (\$other False)))"

# 7. Refusal controls
run_prefix "refused_nonvalue_strict" "(tcalc:cek-refused \"a strict operand whose pattern head is not a declared value\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_nonvalue_strict.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))"

run_prefix "refused_bare_var_rule" "(tcalc:cek-refused \"a bare-variable rule bypasses strict evaluation\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_bare_var.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))"

run_prefix "refused_step_premise" "(tcalc:cek-refused \"a module rule with a step premise beside an evaluation declaration\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_has_step.module\" \"\" LNil (evaluation (values \"Ok\") (strict \"App\" 0)))"

run_prefix "refused_value_equation" "(tcalc:cek-refused \"an equation rewrites a declared value constructor\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_value_equation.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))"

run_prefix "refused_value_rule" "(tcalc:cek-refused \"a value constructor has a root rewrite rule\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_reducible_value.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))"

run_prefix "refused_sort_collision" "(tcalc:cek-refused \"a generated CEK sort the module already declares\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/CekCollide.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)))"

run_prefix "refused_binder_strict_pos" "(tcalc:cek-refused \"a strict position holding a binder\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil (evaluation (values \"Zero\") (strict \"Let\" 1)))"

run_prefix "refused_no_value_for_strict_sort" "(tcalc:cek-refused \"no value constructor declared for a strict position's sort\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil (evaluation (values \"Zero\") (strict \"If\" 0)))"

run_prefix "refused_start_sort_outside" "(tcalc:cek-refused \"a start sort outside the CEK evaluation declaration\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Val\\\"\")) (fuel 100))
  \"$cek/CekCapture.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)) \"Bogus\" \"\\\"Val\\\"\")"

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: CEK refocusing suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: CEK refocusing suite ($PASS passed, 0 failed)"
