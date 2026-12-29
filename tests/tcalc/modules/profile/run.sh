#!/bin/sh
# Verification suite for linear Value-judgment congruence lowering and unified
# inert-theory + SER-style (Focus, Valuation, Resolver) execution profiles
# (lib/tcalc_gslt_profile.metta).
#   sh tests/tcalc/modules/profile/run.sh CETTA [WORK]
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
    profile_lib="$root/lib/tcalc_gslt_profile_pure.metta"
else
    profile_lib="$root/lib/tcalc_gslt_profile.metta"
fi

ctrl="$root/tests/tcalc/modules/control"
cek="$root/tests/tcalc/modules/cek"
disp="$root/tests/tcalc/modules/dispatch"
logic="$root/tests/tcalc/modules/logic"
prof="$root/tests/tcalc/modules/profile"

cbv_mod="$ctrl/CallByValue.module"
sc_mod="$ctrl/ShortCircuit.module"
scoped_mod="$ctrl/ScopedImplication.module"
multi_mod="$cek/MultiSortLet.module"
erl_mod="$disp/ErlangMatch.module"
rel_mod="$logic/RelationalLogic.module"
pair_mod="$prof/ArithPair.module"

cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-profile.XXXXXX")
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

CBV='(evaluation (values "Lam" "Ok") (strict "App" 0 1))'
CBN='(evaluation (values "Lam" "Ok") (strict "App" 0))'
RL='(evaluation (values "Lam" "Ok") (strict "App" 1 0))'
SC='(evaluation (values "True" "False" "Boom") (strict "And" 0))'
MS='(evaluation (values "True" "False" "Zero" "One" "Lam") (strict "And" 0) (strict "If" 0) (strict "Let" 0))'
PAIR='(evaluation (values "Zero" "One" "Two" "Three") (strict "Combine" 0 1))'
LDECL='(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (mode "Good" (in)) (universal "Forall") (fuel 200))'
DDECL='(dispatch (head "Match") (mode first-match) (order "CaseA" "CaseB") (otherwise "Default") (exhaustive true))'

# ==============================================================================
# 1. Four values give 16 guarded roots, two context rules and four value rules.
# ==============================================================================
run_prog "proportionality_linear_7_vs_cartesian_22_vs_cek_9" "(counts 22 7 9 true)" \
"!(import! &self \"$profile_lib\")
!(let* ((\$cCart (case (tcalc:control-generate \"$pair_mod\" \"\" LNil $PAIR)
                   (((tcalc:control-generated \$l1 \$k1 \$ns1 \$n1) (cek:length \$ns1)))))
        (\$cLin  (case (tcalc:eval-linear-generate \"$pair_mod\" \"\" LNil $PAIR)
                   (((tcalc:eval-linear-generated \$l2 \$ns2 \$n2) (cek:length \$ns2)))))
        (\$cCek  (case (tcalc:cek-generate \"$pair_mod\" \"\" LNil $PAIR)
                   (((tcalc:cek-generated \$l3 \$k3 \$ns3 \$n3) (cek:length \$ns3))))))
   (counts \$cCart \$cLin \$cCek (< \$cLin \$cCart)))"

# ==============================================================================
# 2. 3-Way Differential Parity: Cartesian == Linear Value-Judgment == Flat CEK
# ==============================================================================
check_3way() {
    name=$1; expected=$2; mod=$3; decl=$4; sort=$5; start=$6; target=$7
    cek_target=${8:-"(value $target)"}
    run_prog "${name}_3way" "(triple $expected $expected $expected)" \
"!(import! &self \"$profile_lib\")
!(let* ((\$rCart (tcalc:control-observe (observe (target (term $target)) (fuel 4000)) \"$mod\" \"\" LNil $decl \"$sort\" $start))
        (\$rLin  (tcalc:eval-linear-observe (observe (target (term $target)) (fuel 4000)) \"$mod\" \"\" LNil $decl \"$sort\" $start))
        (\$rCek  (tcalc:cek-observe (observe (target $cek_target) (fuel 4000)) \"$mod\" \"\" LNil $decl \"$sort\" $start)))
   (triple \$rCart \$rLin \$rCek))"
}

unreturning="$root/tests/tcalc/modules/cek/UnreturningOperand.module"
pair_start='"\"Pair\"(\"Tick\",\"Work\")"'
left_first='(evaluation (values "Done" "Ok") (strict "Pair" 0 1))'
right_first='(evaluation (values "Done" "Ok") (strict "Pair" 1 0))'
check_3way left_still_steps '(observed yes)' "$unreturning" "$left_first" Result "$pair_start" \
    '"\"Pair\"(\"Still\",\"Work\")"' '(term "\"CekEval_Left\"(\"Still\",\"CekFrame_Pair_0\"(\"Work\",\"CekHalt_Result\"))")'
check_3way later_operand_blocked '(observed no)' "$unreturning" "$left_first" Result "$pair_start" \
    '"\"Pair\"(\"Still\",\"Done\")"' '(term "\"CekEval_Right\"(\"Done\",\"CekFrame_Pair_1\"(\"Still\",\"CekHalt_Result\"))")'
check_3way right_can_step_first '(observed yes)' "$unreturning" "$right_first" Result "$pair_start" \
    '"\"Pair\"(\"Tick\",\"Done\")"' '(term "\"CekEval_Right\"(\"Done\",\"CekFrame_Pair_0\"(\"Tick\",\"CekHalt_Result\"))")'
check_3way unreturning_root_blocked '(observed no)' "$unreturning" "$right_first" Result "$pair_start" '"\"Ok\""'
check_3way both_sorts_return '(observed yes)' "$unreturning" \
    '(evaluation (values "Done" "Still" "Ok") (strict "Pair" 0 1))' Result "$pair_start" '"\"Ok\""'
check_3way no_operands_demanded '(observed yes)' "$unreturning" \
    '(evaluation (values "Ok") (strict "Pair"))' Result "$pair_start" '"\"Ok\""'

for slot in bogus 0.5 1.0 -1; do
    expected="\"a strict position must be a nonnegative integer\" (Pt \"Pair\" $slot)"
    run_prog "invalid_slot_$slot" "(three (tcalc:control-invalid $expected) (tcalc:cek-invalid $expected) (tcalc:cek-invalid $expected))" \
"!(import! &self \"$profile_lib\")
!(let \$decl (evaluation (values \"Ok\") (strict \"Pair\" $slot))
   (three (tcalc:control-generate \"$unreturning\" \"\" LNil \$decl)
          (tcalc:eval-linear-generate \"$unreturning\" \"\" LNil \$decl)
          (tcalc:cek-generate \"$unreturning\" \"\" LNil \$decl)))"
done

raw_bad='(tcalc:gslt-invalid "a binding declaration the clauses do not read" (reading declaredBinding "Use"))'
cek_bad='(tcalc:cek-invalid "an invalid source binding declaration" "Use")'
run_prog invalid_binding_at_dead_root "(three $raw_bad $raw_bad $cek_bad)" \
"!(import! &self \"$cek/compound_uses.metta\")
!(let \$loaded (import! &self \"$profile_lib\")
   (let* ((\$wrong (cu:spec (cu:bind) (cu:images (apply \"Out\" (cu:bind)) (bvar 0))))
          (\$lang (cu:source \"$cek/CompoundOperands.module\" \$wrong))
          (\$decl (evaluation (values) (strict \"Start\" 0))))
     (three (control:generate \$lang \$decl) (evlin:generate \$lang \$decl) (cek:generate \$lang \$decl))))"

check_3way "cbv_beta_value_arg" "(observed yes)" "$cbv_mod" "$CBV" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Lam\"(^. #0), \"Ok\"))"' '"\"Ok\""'

check_3way "cbv_stuck_arg_blocks" "(observed no)" "$cbv_mod" "$CBV" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' '"\"Ok\""'

check_3way "cbn_stuck_arg_ignored" "(observed yes)" "$cbv_mod" "$CBN" "Term" \
    '"\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' '"\"Ok\""'

check_3way "rl_cbv_stuck_right_blocks" "(observed no)" "$cbv_mod" "$RL" "Term" \
    '"\"App\"(\"App\"(\"Lam\"(^. \"Lam\"(^. \"Ok\")), \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"' '"\"Ok\""'

check_3way "short_circuit_false_skips_loop" "(observed yes)" "$sc_mod" "$SC" "Exp" \
    '"\"And\"(\"False\", \"Loop\")"' '"\"False\""'

check_3way "short_circuit_false_never_boom" "(observed no)" "$sc_mod" "$SC" "Exp" \
    '"\"And\"(\"False\", \"Loop\")"' '"\"Boom\""'

check_3way "arith_pair_nested_reduces" "(observed yes)" "$pair_mod" "$PAIR" "Exp" \
    '"\"Combine\"(\"Combine\"(\"One\", \"Two\"), \"Combine\"(\"Three\", \"Zero\"))"' '"\"Zero\""'

check_3way "arith_pair_stuck_second_blocks" "(observed no)" "$pair_mod" "$PAIR" "Exp" \
    '"\"Combine\"(\"One\", \"Stuck\")"' '"\"Zero\""'

check_3way "multisort_let_if_and_reduces" "(observed yes)" "$multi_mod" "$MS" "Exp" \
    '"\"Let\"(\"If\"(\"And\"(\"True\", \"False\"), \"Stuck\", \"Zero\"), ^. #0)"' '"\"Zero\""'

check_3way "multisort_let_strict_rhs_stuck" "(observed no)" "$multi_mod" "$MS" "Exp" \
    '"\"Let\"(\"Stuck\", ^. \"Zero\")"' '"\"Zero\""'

# ==============================================================================
# 3. Bare Inert Theory Honesty (Never Silently Executes Without a Profile!)
# ==============================================================================
# The pure library can inspect a live policy, but it does not execute
# a transaction. The untouched request can be interpreted elsewhere.
pure_lib="$root/lib/tcalc_gslt_profile_pure.metta"
run_prog held_executor \
  "(tcalc:resolve (profile (valuation tropical-max) (resolver first-commit) (effects speculative-commit)) ((cand A (verdict (observed yes)) (Score 2) () ok)))" \
"!(import! &self \"$pure_lib\")
!(tcalc:resolve (profile (valuation tropical-max) (resolver first-commit) (effects speculative-commit)) ((cand A (verdict (observed yes)) (Score 2) () ok)))"

# A held argument list is data. In particular its head cannot run as
# an operation and a candidate answer cannot perform an effect.
run_prog held_arguments "(kept tcalc:resolve () (probe first a b))" \
"!(import! &self \"$pure_lib\")
!(let* ((\$cell (new-space))
        (\$r (tcalc:resolve (profile (valuation other) (resolver first-commit))
              ((cand A (verdict (observed yes)) (Score 2) () (add-atom \$cell forced)))))
        (\$head (car-atom \$r)) (\$after (collapse (match \$cell forced observed)))
        (\$call (gslt:reply-or-hold (gslt:no-reading policy) probe (first a b))))
   (kept \$head \$after \$call))"

run_prog invalid_seed '(tcalc:resolve-invalid "sample seed must be non-negative" -1)' \
"!(import! &self \"$pure_lib\")
!(tcalc:resolve-check (profile (valuation stochastic) (resolver (sample -1))))"

run_prefix "inert_theory_holds_observe" \
  "(tcalc:profile-observe (tcalc:inert-theory " \
"!(import! &self \"$profile_lib\")
!(let \$th (tcalc:theory-def \"$sc_mod\" \"\" LNil)
   (tcalc:profile-observe \$th (query-obs (observe (target (term \"\\\"False\\\"\"))) \"Exp\" \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")))"

run_prefix "inert_theory_holds_resolve_governor" \
  "(tcalc:profile-resolve (tcalc:inert-theory " \
"!(import! &self \"$profile_lib\")
!(let \$th (tcalc:theory-def \"$sc_mod\" \"\" LNil)
   (tcalc:profile-resolve \$th ()))"

run_prefix "inert_theory_holds_candidate_guard" \
  "(tcalc:profile-resolve (profile " \
"!(import! &self \"$profile_lib\")
!(let \$th (tcalc:theory-def \"$sc_mod\" \"\" LNil)
   (tcalc:profile-resolve (profile (valuation boolean) (resolver first-commit) (effects pure))
     ((pcand bad \$th (query-obs (observe (target (term \"\\\"False\\\"\"))) \"Exp\" \"\\\"False\\\"\") True () ok))))"

# ==============================================================================
# 4. Unified Profile Def & Observe Across All 5 Focus Modes + Normalized Envelope
# ==============================================================================
run_prog "profile_observe_all_5_focus_modes" \
  "(all5 (profile-verdict yes ()) (profile-verdict yes ()) (profile-verdict yes ()) (profile-verdict yes ()) (profile-verdict yes ((\"x\" \"\\\"C\\\"\"))))" \
"!(import! &self \"$profile_lib\")
!(let* ((\$pAg  (tcalc:profile-def (tcalc:theory-def \"$scoped_mod\" \"\" LNil)
                  (exec-profile (focus (agenda (judgment \"Proves\") (holds \"Yes\"))))))
        (\$pLin (tcalc:profile-def (tcalc:theory-def \"$pair_mod\" \"\" LNil)
                  (exec-profile (focus (evaluation-linear (values \"Zero\" \"One\" \"Two\" \"Three\") (strict \"Combine\" 0 1))))))
        (\$pCek (tcalc:profile-def (tcalc:theory-def \"$multi_mod\" \"\" LNil)
                  (exec-profile (focus (cek (values \"True\" \"False\" \"Zero\" \"One\" \"Lam\") (strict \"And\" 0) (strict \"If\" 0) (strict \"Let\" 0))))))
        (\$pDis (tcalc:profile-def (tcalc:theory-def \"$erl_mod\" \"\" LNil)
                  (exec-profile (focus $DDECL))))
        (\$pLog (tcalc:profile-def (tcalc:theory-def \"$rel_mod\" \"\" LNil)
                  (exec-profile (focus $LDECL)))))
   (all5
     (tcalc:profile-observe \$pAg  (query-obs (observe) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\"))
     (tcalc:profile-observe \$pLin (query-obs (observe (target (term \"\\\"Zero\\\"\")) (fuel 4000)) \"Exp\" \"\\\"Combine\\\"(\\\"One\\\", \\\"Two\\\")\"))
     (tcalc:profile-observe \$pCek (query-obs (observe (target (value \"\\\"One\\\"\")) (fuel 4000)) \"Exp\" \"\\\"Let\\\"(\\\"Thunk\\\"(\\\"If\\\"(\\\"True\\\", \\\"One\\\", \\\"Stuck\\\")), ^. #0)\"))
     (tcalc:profile-observe \$pDis (query-obs (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (fuel 4000)) \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\"))
     (tcalc:profile-observe \$pLog (query-logic (\"\\\"Good\\\"(x)\" \"\\\"Path\\\"(\\\"A\\\", x)\")))))"

# ==============================================================================
# 5. End-to-End 5-Focus Graded Transactional Resolution via tcalc:profile-resolve
# ==============================================================================
if [ "$is_he" -eq 0 ]; then
run_prog "profile_resolve_5_focus_tropical_max_commit" \
  "(result (resolved logArm winLog (Adjusted 12 raw 10 offset 2) ((\"x\" \"\\\"C\\\"\"))) () ((committed logArm)))" \
"!(import! &self \"$root/lib/tcalc_gslt_profile.metta\")
!(bind! &tok (new-space))
!(bind! &out (new-space))
!(let* ((\$_t  (add-atom &tok (t)))
        (\$pAg  (tcalc:profile-def (tcalc:theory-def \"$scoped_mod\" \"\" LNil)
                  (exec-profile (focus (agenda (judgment \"Proves\") (holds \"Yes\"))))))
        (\$pLin (tcalc:profile-def (tcalc:theory-def \"$pair_mod\" \"\" LNil)
                  (exec-profile (focus (evaluation-linear (values \"Zero\" \"One\" \"Two\" \"Three\") (strict \"Combine\" 0 1))))))
        (\$pCek (tcalc:profile-def (tcalc:theory-def \"$multi_mod\" \"\" LNil)
                  (exec-profile (focus (cek (values \"True\" \"False\" \"Zero\" \"One\" \"Lam\") (strict \"And\" 0) (strict \"If\" 0) (strict \"Let\" 0))))))
        (\$pDis (tcalc:profile-def (tcalc:theory-def \"$erl_mod\" \"\" LNil)
                  (exec-profile (focus $DDECL))))
        (\$pLog (tcalc:profile-def (tcalc:theory-def \"$rel_mod\" \"\" LNil)
                  (exec-profile (focus $LDECL) (valuation tropical-max) (resolver argmax) (effects speculative-commit))))
        (\$r (tcalc:profile-resolve \$pLog
               ((pcand agArm  \$pAg  (query-obs (observe) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
                       (Score 3) ((take &tok (t)) (make &out (committed agArm))) winAg)
                (pcand linArm \$pLin (query-obs (observe (target (term \"\\\"Zero\\\"\")) (fuel 4000)) \"Exp\" \"\\\"Combine\\\"(\\\"One\\\", \\\"Two\\\")\")
                       (Score 5) ((take &tok (t)) (make &out (committed linArm))) winLin)
                (pcand cekArm \$pCek (query-obs (observe (target (value \"\\\"Zero\\\"\")) (fuel 4000)) \"Exp\" \"\\\"If\\\"(\\\"True\\\", \\\"Zero\\\", \\\"Stuck\\\")\")
                       (Score 7) ((take &tok (t)) (make &out (committed cekArm))) winCek)
                (pcand disArm \$pDis (query-obs (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (fuel 4000)) \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")
                       (Score 9) ((take &tok (t)) (make &out (committed disArm))) winDis)
                (pcand logArm \$pLog (query-logic (\"\\\"Good\\\"(x)\" \"\\\"Path\\\"(\\\"A\\\", x)\"))
                       (ScoreOffset 10 2) ((take &tok (t)) (make &out (committed logArm))) winLog)))))
   (result \$r (collapse (get-atoms &tok)) (collapse (get-atoms &out))))"
fi

# Lazy evaluation check: budget 1 in first-commit commits arm1 WITHOUT evaluating arm2's malformed/expensive guard!
run_prog "profile_resolve_lazy_first_commit_budget_1" \
  "(resolved linArm okLin true ())" \
"!(import! &self \"$profile_lib\")
!(let* ((\$pLin (tcalc:profile-def (tcalc:theory-def \"$pair_mod\" \"\" LNil)
                  (exec-profile (focus (evaluation-linear (values \"Zero\" \"One\" \"Two\" \"Three\") (strict \"Combine\" 0 1)))
                                (valuation boolean) (resolver first-commit) (effects pure) (budget 1))))
        (\$pLog (tcalc:profile-def (tcalc:theory-def \"$rel_mod\" \"\" LNil)
                  (exec-profile (focus $LDECL)))))
   (tcalc:profile-resolve \$pLin
     ((pcand linArm \$pLin (query-obs (observe (target (term \"\\\"Zero\\\"\")) (fuel 4000)) \"Exp\" \"\\\"Combine\\\"(\\\"One\\\", \\\"Two\\\")\") True () okLin)
      (pcand flArm  \$pLog (query-logic (\"\\\"Good\\\"(x)\")) True () never))))"

# ==============================================================================
# 6. Static Profile Diagnostics (Unknown Focus, Attainability Violation, Non-Value Strict)
# ==============================================================================
run_prefix "held_unknown_focus_schema" \
  "(tcalc:profile-def (tcalc:inert-theory " \
"!(import! &self \"$profile_lib\")
!(tcalc:profile-def (tcalc:theory-def \"$sc_mod\" \"\" LNil) (exec-profile (focus (bogus-mode))))"

run_prefix "invalid_profile_powerset_argmax" \
  "(tcalc:resolve-invalid \"point selection requires a totally ordered valuation\"" \
"!(import! &self \"$profile_lib\")
!(tcalc:profile-def (tcalc:theory-def \"$sc_mod\" \"\" LNil)
   (exec-profile (focus (evaluation-linear (values \"True\" \"False\" \"Boom\") (strict \"And\" 0)))
                 (valuation powerset) (resolver argmax)))"

run_prefix "invalid_evlin_nonvalue_strict" \
  "(tcalc:eval-linear-invalid \"a strict operand whose pattern head is not a declared value\"" \
"!(import! &self \"$profile_lib\")
!(tcalc:eval-linear-generate \"$ctrl/refused_eval_nonvalue_strict.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))"

run_prefix "invalid_evlin_reducible_value" \
  "(tcalc:eval-linear-invalid \"a value constructor has a root rewrite rule\"" \
"!(import! &self \"$profile_lib\")
!(tcalc:eval-linear-generate \"$ctrl/refused_eval_reducible_value.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))"

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: unified execution profile and linear evaluation suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: unified execution profile and linear evaluation suite ($PASS passed, 0 failed)"
