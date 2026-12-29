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

# 7. Diagnostic controls
run_prefix "invalid_nonvalue_strict" "(tcalc:cek-invalid \"a strict operand whose pattern head is not a declared value\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_nonvalue_strict.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))"

run_prefix "invalid_bare_var_rule" "(tcalc:cek-invalid \"a bare-variable rule bypasses strict evaluation\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_bare_var.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))"

run_prefix "descending_step_premise" "(tcalc:cek-generated" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_has_step.module\" \"\" LNil (evaluation (values \"Ok\") (strict \"App\" 0)))"

run_prog "held_nondescending_request" "(tcalc:cek-generate \"$cek/NonDescendingRequest.module\" \"\" LNil (evaluation (values \"Ok\")))" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/NonDescendingRequest.module\" \"\" LNil (evaluation (values \"Ok\")))"

run_prefix "invalid_value_equation" "(tcalc:cek-invalid \"an equation rewrites a declared value constructor\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_value_equation.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))"

run_prefix "invalid_value_rule" "(tcalc:cek-invalid \"a value constructor has a root rewrite rule\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$ctrl/refused_eval_reducible_value.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))"

run_prog "held_sort_collision" "(tcalc:cek-generate \"$cek/CekCollide.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)))" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/CekCollide.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)))"

run_prefix "invalid_binder_strict_pos" "(tcalc:cek-invalid \"a strict position holding a binder\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil (evaluation (values \"Zero\") (strict \"Let\" 1)))"

check_diff unreturning_literal_pattern '(observed no)' "$cek/MultiSortLet.module" \
    '(evaluation (values "Zero") (strict "If" 0))' Exp \
    '"\"If\"(\"True\",\"Zero\",\"Zero\")"' '"\"Zero\""' 4000

run_prefix repeated_empty_demand '(tcalc:cek-invalid "a strict constructor declared twice"' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil (evaluation (values \"Zero\") (strict \"If\") (strict \"If\" 0)))"
run_prefix unknown_empty_demand '(tcalc:cek-invalid "a strict constructor the module does not declare"' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-generate \"$cek/MultiSortLet.module\" \"\" LNil (evaluation (values \"Zero\") (strict \"Missing\")))"

run_prefix "invalid_start_sort_outside" "(tcalc:cek-invalid \"a start sort outside the CEK evaluation declaration\"" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Val\\\"\")) (fuel 100))
  \"$cek/CekCapture.module\" \"\" LNil (evaluation (values \"Val\") (strict \"Wrap\" 0)) \"Bogus\" \"\\\"Val\\\"\")"

# Address a GSLT object exactly as emitted by the ordinary reader/encoder.
# The same packed input and edit occur in the native store address suite.
port_query() {
    name=$1
    expected=$2
    module=$3
    input=$4
    path=$5
    run_prog "$name" "$expected" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(let (gslt:language \$l) (gslt:read-module-in \"$module\" \"\" LNil)
   (gslt:operand-at (gslt:encode (gslt:read-term (gslt:pattern-reader) \$l \"$input\")) $path))"
}
packed='\"And\"(\"False\",\"And\"(\"True\",\"Boom\"))'
port_query packed_right '(some (at-port (LCons 1 (LCons 1 (LCons 0 LNil))) (ap "And" (cell (ap "True" nil) (cell (ap "Boom" nil) nil)))))' \
    "$ctrl/ShortCircuit.module" "$packed" '(LCons 1 LNil)'
port_query packed_deep '(some (at-port (LCons 1 (LCons 1 (LCons 0 (LCons 1 (LCons 1 (LCons 0 LNil)))))) (ap "Boom" nil)))' \
    "$ctrl/ShortCircuit.module" "$packed" '(LCons 1 (LCons 1 LNil))'
port_query packed_outside 'none' "$ctrl/ShortCircuit.module" "$packed" '(LCons 2 LNil)'
port_query packed_fraction 'none' "$ctrl/ShortCircuit.module" "$packed" '(LCons 0.5 LNil)'
port_query packed_non_number 'none' "$ctrl/ShortCircuit.module" "$packed" '(LCons "second" LNil)'
port_query packed_negative 'none' "$ctrl/ShortCircuit.module" "$packed" '(LCons -1 LNil)'
port_query packed_bad_tail 'none' "$ctrl/ShortCircuit.module" "$packed" '(LCons 0 invalid)'
port_query packed_binding_body 'none' "$ctrl/CallByValue.module" '\"Lam\"(^.\"Ok\")' '(LCons 0 (LCons 0 LNil))'

# Observe the first contraction. A stuck operand prevents the second visit.
# The CEK frame records the untouched sibling; the contextual evaluator
# exposes the same contraction in the enclosing source term.
order_trial() {
    head=$1
    lhs=$2
    rhs=$3
    expected=$4
    declaration='(evaluation (values "Done") (strict "LeftFirst" 0 1) (strict "RightFirst" 1 0))'
    start="\\\"$head\\\"(\\\"$lhs\\\",\\\"$rhs\\\")"
    if [ "$lhs" = Work ]; then next_lhs=Done; next_rhs=$rhs
    else next_lhs=$lhs; next_rhs=Done; fi
    target="\\\"$head\\\"(\\\"$next_lhs\\\",\\\"$next_rhs\\\")"
    frame="\\\"CekEval_Term\\\"(\\\"Done\\\",\\\"CekFrame_${head}_0\\\"(\\\"Stuck\\\",\\\"CekHalt_Term\\\"))"
    run_prog "order_${head}_${lhs}_context" "$expected" \
"!(import! &self \"$root/lib/tcalc_gslt_control.metta\")
!(tcalc:control-observe (observe (target (term \"$target\")) (fuel 4000)) \"$cek/PortOrders.module\" \"\" LNil $declaration \"Term\" \"$start\")"
    run_prog "order_${head}_${lhs}_frame" "$expected" \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (term \"$frame\")) (fuel 4000)) \"$cek/PortOrders.module\" \"\" LNil $declaration \"Term\" \"$start\")"
}
order_trial LeftFirst Work Stuck '(observed yes)'
order_trial LeftFirst Stuck Work '(observed no)'
order_trial RightFirst Work Stuck '(observed no)'
order_trial RightFirst Stuck Work '(observed yes)'

# Key, the binder body's Expr, and the constructed Object are three distinct sorts.
# The strict key evaluates while its binder sibling is suspended. Wait also
# matches a Box as a value pattern before returning it.
body_sorts='(evaluation (values "K" "Box") (strict "Keep" 0) (strict "Wait" 0))'
open_box='"\"Wait\"(\"Keep\"(\"Later\",^.\"From\"(#0)))"'
check_diff binder_sibling_kept '(observed yes)' "$cek/BindingBodySorts.module" "$body_sorts" Object \
    "$open_box" '"\"Box\"(^.\"From\"(#0))"' 8000
check_diff binder_sibling_changed '(observed no)' "$cek/BindingBodySorts.module" "$body_sorts" Object \
    "$open_box" '"\"Box\"(^.\"Blank\")"' 8000

run_prog certified_boxes_entry '(observed yes)' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Box\\\"(^.\\\"From\\\"(#0))\")) (fuel 4000))
  \"$cek/BindingBodySorts.module\" \"Boxes\" LNil (evaluation (values \"K\" \"Box\") (strict \"Wait\" 0)) \"Object\"
  \"\\\"Wait\\\"(\\\"Box\\\"(^.\\\"From\\\"(#0)))\")"

exchange="$root/tests/tcalc/modules/gslt/PermutingRule.module"
value_nu='(evaluation (values "Result" "Nu"))'
unswapped='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"'
check_diff binder_exchange_order '(observed yes)' "$exchange" "$value_nu" Proc "$unswapped" \
    '"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#0))))"' 5000
check_diff binder_exchange_capture '(observed no)' "$exchange" "$value_nu" Proc "$unswapped" \
    '"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"' 5000
run_prog strict_heterogeneous_binder '(tcalc:cek-invalid "a strict position holding a binder" (Pt "Nu" 0))' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(tcalc:cek-observe (observe (target (value \"\\\"Result\\\"\"))) \"$exchange\" \"\" LNil (evaluation (values \"Result\") (strict \"Nu\" 0)) \"Proc\" $unswapped)"
run_prog client_slot_names '(Pair (some (Arg (lambda none (fvar "e")) (tbase "T"))) (some (Arg (fvar "y") (tbase "T"))))' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
(= (body) Marker)
(= (operand) Chosen)
!(Pair (gslt:eval-argument (pabs none \"e\" (tbase \"T\")) \"e\")
       (gslt:eval-argument (psimple \"y\" (tbase \"T\")) \"y\"))"
run_prog curried_binder_slot 'none' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(gslt:eval-slot (pabs none \"body\" (tarrow (tbase \"A\") (tarrow (tbase \"B\") (tbase \"C\")))))"
run_prog multiple_binder_slot 'none' \
"!(import! &self \"$root/lib/tcalc_gslt_cek.metta\")
!(gslt:eval-slot (pmulti LNil \"body\" (tbase \"S\")))"

# Textual object application and the structured occurrence declaration are
# tested independently with both orders of the captured Out operands.
constructed="$cek/ConstructedUse.module"
operands="$cek/CompoundOperands.module"
original='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"'
opposite='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#0))))"'
joined='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(\"Join\"(#0,#1),#0))))"'
joined_other='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,\"Join\"(#0,#1)))))"'
identity='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"'
swapped='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#0))))"'
shared='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#1))))"'
inner='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1)))))"'
protected='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,\"Join\"(#1,#2))))))"'
captured='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,\"Join\"(#0,#1))))))"'
check_diff authored_compound '(observed yes)' "$constructed" "$value_nu" Proc "$original" "$joined" 8000
check_diff authored_compound_opposite '(observed yes)' "$constructed" "$value_nu" Proc "$opposite" "$joined_other" 8000
check_diff authored_compound_wrong '(observed no)' "$constructed" "$value_nu" Proc "$opposite" "$joined" 8000
check_diff authored_compound_inner '(observed yes)' "$constructed" "$value_nu" Proc "$inner" "$protected" 8000
check_diff authored_compound_inner_capture '(observed no)' "$constructed" "$value_nu" Proc "$inner" "$captured" 8000
check_diff ordinary_compound_beta '(observed yes)' "$operands" "$value_nu" Proc '"\"Beta\""' "$joined" 8000

# Combine two already quoted module terms into a quoted binary application.
query_node() {
    left="${2#\"}"; left="${left%\"}"
    right="${3#\"}"; right="${right%\"}"
    printf '"\\"%s\\"(%s,%s)"' "$1" "$left" "$right"
}
pairs="$cek/ConstructedPairs.module"
lr='(evaluation (values "Nu" "Result") (strict "Pair" 0 1))'
rl='(evaluation (values "Nu" "Result") (strict "Pair" 1 0))'
both_start=$(query_node Pair "$original" "$original")
mixed_start=$(query_node Pair "$original" "$opposite")
first_left=$(query_node Pair "$joined" "$original")
first_right=$(query_node Pair "$original" "$joined")
frame_original=$(query_node CekFrame_Pair_0 "$original" '"\"CekHalt_Proc\""')
frame_opposite=$(query_node CekFrame_Pair_0 "$opposite" '"\"CekHalt_Proc\""')
common_cek=$(query_node CekEval_Proc "$joined" "$frame_original")
left_cek=$(query_node CekEval_Proc "$joined" "$frame_opposite")
right_cek=$(query_node CekEval_Proc "$joined_other" "$frame_original")
order_query() {
    tag=$1 reading=$2 wanted=$3 strategy=$4 source_term=$5 endpoint=$6
    run_prog "compound_pair_${tag}_${reading}" "$wanted" \
"!(import! &self \"$root/lib/tcalc_gslt_${reading}.metta\")
!(tcalc:${reading}-observe (observe (target (term $endpoint)) (fuel 8000)) \"$pairs\" \"\" LNil $strategy \"Proc\" $source_term)"
}
order_query left control '(observed yes)' "$lr" "$both_start" "$first_left"
order_query exclude_right control '(observed no)' "$lr" "$both_start" "$first_right"
order_query right control '(observed yes)' "$rl" "$both_start" "$first_right"
order_query exclude_left control '(observed no)' "$rl" "$both_start" "$first_left"
# With identical siblings the stage-zero CEK payload is the same in both runs.
order_query same_lr cek '(observed yes)' "$lr" "$both_start" "$common_cek"
order_query same_rl cek '(observed yes)' "$rl" "$both_start" "$common_cek"
order_query left cek '(observed yes)' "$lr" "$mixed_start" "$left_cek"
order_query exclude_right cek '(observed no)' "$lr" "$mixed_start" "$right_cek"
order_query right cek '(observed yes)' "$rl" "$mixed_start" "$right_cek"
order_query exclude_left cek '(observed no)' "$rl" "$mixed_start" "$left_cek"

compound='(cu:images (cu:join) (bvar 0))'
reverse='(cu:images (bvar 1) (bvar 0))'
twice='(cu:images (bvar 1) (bvar 1))'
bad_sort='(cu:images (apply "Out" (cu:bind)) (bvar 0))'
outside='(cu:images (bvar 2) (bvar 0))'
free='(cu:images (fvar "escaped") (bvar 0))'
run_rule_use() {
    label=$1 reading=$2 wanted=$3 rule=$4 spec=$5 input=$6 output=$7
    run_prog "declared_${label}_${reading}" "$wanted" \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ask $reading (cu:source-rule \"$operands\" \"$rule\" $spec) $input $output)"
}
run_use() {
    run_rule_use "$1" "$2" "$3" Use "(cu:spec $4 $5)" "$6" "$7"
}
for reading in raw cek; do
    run_use computed "$reading" '(observed yes)' '(cu:bind)' "$compound" "$original" "$joined"
    run_use other_body "$reading" '(observed yes)' '(cu:bind)' "$compound" "$opposite" "$joined_other"
    run_use wrong_order "$reading" '(observed no)' '(cu:bind)' "$compound" "$opposite" "$joined"
    run_use identity "$reading" '(observed yes)' '(cu:bind)' '(cu:bind)' "$original" "$identity"
    run_use reverse "$reading" '(observed yes)' '(cu:bind)' "$reverse" "$original" "$swapped"
    run_use duplicate "$reading" '(observed yes)' '(cu:bind)' "$twice" "$original" "$shared"
    run_use reverse_capture "$reading" '(observed yes)' "$reverse" "$compound" "$original" "$joined_other"
    run_use protected "$reading" '(observed yes)' '(cu:bind)' "$compound" "$inner" "$protected"
    run_use excludes_capture "$reading" '(observed no)' '(cu:bind)' "$compound" "$inner" "$captured"
    twice_start='"\"Two\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"'
    first_then_second='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Both\"(\"Out\"(\"Join\"(#0,#1),#0),\"Out\"(#1,\"Join\"(#0,#1))))))"'
    shared_twice='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Both\"(\"Out\"(\"Join\"(#0,#1),#0),\"Out\"(\"Join\"(#0,#1),#0)))))"'
    two_uses='(cu:two-uses (cu:bind) (cu:images (cu:join) (bvar 0)) (cu:images (bvar 1) (cu:join)))'
    run_prog "declared_distinct_uses_$reading" '(observed yes)' \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ask $reading (cu:source-rule \"$operands\" \"UseTwice\" $two_uses) $twice_start $first_then_second)"
    run_prog "declared_no_shared_image_$reading" '(observed no)' \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ask $reading (cu:source-rule \"$operands\" \"UseTwice\" $two_uses) $twice_start $shared_twice)"
    case "$reading" in
      raw) diagnostic='(tcalc:gslt-invalid "a binding declaration the clauses do not read" (reading declaredBinding "Use"))' ;;
      cek) diagnostic='(tcalc:cek-invalid "an invalid source binding declaration" "Use")' ;;
    esac
    run_use wrong_sort "$reading" "$diagnostic" '(cu:bind)' "$bad_sort" "$original" "$identity"
    run_use outside "$reading" "$diagnostic" '(cu:bind)' "$outside" "$original" "$identity"
    run_use free "$reading" "$diagnostic" '(cu:bind)' "$free" "$original" "$identity"
done

ambient_source='"\"Deep\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#2,#0))))"'
ambient_move() {
    label=$1 target=$2 expected=$3
    run_prog "compound_ambient_$label" "$expected" \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ambient-move (cu:source-rule \"$operands\" \"Deeper\" (cu:deep-spec)) $ambient_source $target)"
}
ambient_move index_shifted '"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#3,\"Join\"(#0,#1))))))"' '(ambient true true true)'
ambient_move wrong_capture '"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#2,\"Join\"(#0,#1))))))"' '(ambient true true false)'

# Restrictive declarations check the support of the input before any
# output is built. An unused variable must still satisfy its declaration.
inside0='(LCons (bvar 0) LNil)'
inside1='(LCons (bvar 1) LNil)'
name_join='(LCons (cu:join) LNil)'
local_start='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0)))))"'
local_result='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0)))))"'
uses_0='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0))))"'
uses_1='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#1))))"'
zero_result='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0))))"'
double_join='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(\"Join\"(#0,#1),\"Join\"(#0,#1)))))"'
nested_image='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#2)))))"'
nested_forbidden='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#2)))))"'
unused_safe='"\"Ignore\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0)))))"'
unused_escape='"\"Ignore\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0))))"'
unused_result='"\"Result\"(\"Nu\"(^.\"Out\"(#0,#0)))"'
triple='(cu:selected (cu:deeper-path) (cu:images (bvar 2) (bvar 0)) (cu:deeper-path) (cu:images (bvar 0) (cu:join)))'
triple_start='"\"Three\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#2)))))"'
triple_answer='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(\"Join\"(#0,#1),#0)))))"'
repeat0='"\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#0)))"'
repeat1='"\"Nu\"(^.\"Nu\"(^.\"Out\"(#1,#1)))"'
repeat_local='"\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#0,#1))))"'
for reading in raw cek; do
    run_use empty_local "$reading" '(observed yes)' LNil LNil "$local_start" "$local_result"
    run_use empty_escape "$reading" '(observed no)' LNil LNil "$uses_0" "$zero_result"
    run_use inner_only "$reading" '(observed yes)' "$inside0" "$inside1" "$uses_0" "$shared"
    run_use hidden_outer "$reading" '(observed no)' "$inside0" "$inside1" "$original" "$shared"
    run_use outer_only "$reading" '(observed yes)' "$inside1" "$name_join" "$uses_1" "$double_join"
    run_use hidden_inner "$reading" '(observed no)' "$inside1" "$name_join" "$original" "$double_join"
    run_use retain_under_lambda "$reading" '(observed yes)' "$inside0" "$inside1" "$inner" "$nested_image"
    run_use escape_under_lambda "$reading" '(observed no)' "$inside0" "$inside1" "$nested_forbidden" "$nested_image"
    run_rule_use dropped_safe "$reading" '(observed yes)' Drop '(cu:drop LNil)' "$unused_safe" "$unused_result"
    run_rule_use dropped_escape "$reading" '(observed no)' Drop '(cu:drop LNil)' "$unused_escape" "$unused_result"
    run_rule_use reordered_subset "$reading" '(observed yes)' TripleCapture "$triple" "$triple_start" "$triple_answer"
    run_rule_use equal_inputs "$reading" '(observed yes)' RepeatedInput "(cu:repeated $inside0 $inside0)" \
        "$(query_node Check "$repeat0" "$repeat0")" "$unused_result"
    run_rule_use unequal_inputs "$reading" '(observed no)' RepeatedInput "(cu:repeated $inside0 $inside0)" \
        "$(query_node Check "$repeat0" "$repeat_local")" "$unused_result"
    run_rule_use equal_escaping_inputs "$reading" '(observed no)' RepeatedInput "(cu:repeated $inside0 $inside0)" \
        "$(query_node Check "$repeat1" "$repeat1")" "$unused_result"
done
test_decl() {
    label=$1 expected=$2 query=$3
    run_prog "restrictive_$label" "$expected" \
"!(import! &self \"$cek/compound_uses.metta\")
!$query"
}
test_decl full_shape '(LCons rename LNil)' "(cu:goals (cu:source \"$operands\" (cu:spec (cu:bind) $reverse)) \"Use\")"
test_decl one_shape '(LCons lower (LCons rename LNil))' "(cu:goals (cu:source \"$operands\" (cu:spec $inside0 $inside1)) \"Use\")"
test_decl empty_shape '(LCons lower (LCons lower (LCons rename LNil)))' "(cu:goals (cu:source \"$operands\" (cu:spec LNil LNil)) \"Use\")"
dropped="(cu:source-rule \"$operands\" \"Drop\" (cu:drop LNil))"
test_decl dropped_shape '(LCons lower (LCons lower LNil))' "(cu:goals $dropped \"Drop\")"
test_decl safe_degree '(successors true 1)' "(cu:degree $dropped LNil $unused_safe)"
test_decl no_escaping_successor '(successors true 0)' "(cu:degree $dropped LNil $unused_escape)"
empty_deep="(cu:source-rule \"$operands\" \"Deeper\" (cu:selected (cu:body-path) LNil (cu:deeper-path) LNil))"
outer_two='"\"Deep\"(\"Nu\"(^.\"Nu\"(^.\"Out\"(#2,#2))))"'
three_result='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#3,#3)))))"'
wrong_result='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Nu\"(^.\"Out\"(#2,#2)))))"'
test_decl ambient_preserved '(ambient true true true)' "(cu:ambient-move $empty_deep $outer_two $three_result)"
test_decl ambient_not_captured '(ambient true true false)' "(cu:ambient-move $empty_deep $outer_two $wrong_result)"

vector_case() {
    label=$1 reading=$2 wanted=$3 binding=$4 images=$5 from=$6
    target='"\"Result\"(\"Nu\"(^.\"Nu\"(^.\"Packed\"([#1]))))"'
    run_prog "restrictive_vec_${label}_${reading}" "$wanted" \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ask $reading (cu:source-rule \"$cek/RestrictedVector.module\" \"Vector\" (cu:vector-spec $binding $images)) $from $target)"
}
vector0='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Packed\"([#0]))))"'
vector1='"\"Start\"(\"Nu\"(^.\"Nu\"(^.\"Packed\"([#1]))))"'
for reading in raw cek; do
    vector_case safe "$reading" '(observed yes)' "$inside0" "$inside1" "$vector0"
    vector_case escaping "$reading" '(observed no)' "$inside0" "$inside1" "$vector1"
    vector_case full_swap "$reading" '(observed yes)' '(cu:bind)' "$reverse" "$vector0"
    case "$reading" in
      raw) diagnostic='(tcalc:gslt-invalid "a binding declaration the clauses do not read" (reading declaredBinding "Use"))' ;;
      cek) diagnostic='(tcalc:cek-invalid "an invalid source binding declaration" "Use")' ;;
    esac
    bad_vector=$(printf '%s' "$diagnostic" | sed 's/"Use"/"Vector"/')
    run_prog "restrictive_vec_wrong_address_${reading}" "$bad_vector" \
"!(import! &self \"$cek/compound_uses.metta\")
!(cu:ask $reading (cu:source-rule \"$cek/RestrictedVector.module\" \"Vector\" (cu:vector-at (cu:vector-field) $inside0 $inside1)) $vector0 $target)"
    run_use duplicate_capture "$reading" "$diagnostic" '(cu:images (bvar 0) (bvar 0))' "$compound" "$original" "$identity"
    run_use outside_capture "$reading" "$diagnostic" '(LCons (bvar 2) LNil)' "$inside1" "$original" "$identity"
done

for fixture in named_strategies focus_strategies local_strategies question_strategies recursive_values publication_order relocated_fields capture_replay local_words value_root_patterns nonlinear_roots premise_value_roots; do
    if "$bin" "$cek/$fixture.metta" > "$work/$fixture.out" &&
       diff -u "$cek/$fixture.expected" "$work/$fixture.out"; then
        PASS=$((PASS + 1))
    else
        echo "FAIL [$fixture]"
        FAIL=$((FAIL + 1))
    fi
done

if python3 "$cek/check_local_word_machines.py" "$bin" "$work"; then
    PASS=$((PASS + 1))
else
    echo "FAIL [local strategy machines]"
    FAIL=$((FAIL + 1))
fi

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: CEK refocusing suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: CEK refocusing suite ($PASS passed, 0 failed)"
