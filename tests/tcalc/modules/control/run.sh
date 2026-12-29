#!/bin/sh
# Checked generation and execution of authored control declarations (lib/tcalc_gslt_control.metta).
#   sh tests/tcalc/modules/control/run.sh CETTA [WORK]
#
# Tests three genuinely different declarative source modules whose control is generated rather than
# hand-authored:
#   1. ScopedImplication.module — natural-deduction clauses with premise-local context extension,
#      lowered by (agenda (judgment "Proves") (holds "Yes")) into a 5-rule agenda machine.
#   2. CallByValue.module — single-rule beta-only lambda calculus with binders and substitution,
#      lowered by (evaluation ...) into L-to-R CBV, CBN, and R-to-L CBV.
#   3. ShortCircuit.module — boolean conjunction beside a visible effect, lowered into short-circuit
#      vs eager evaluation.
# Plus negative installation cases (every declaration diagnostic and reader pass-through), negative
# execution cases, may-vs-must branching on Hyp/Weaken, and standalone .tcalc generation.
set -eu

bin=$1
root=$(pwd)
here="$root/tests/tcalc/modules/control"
cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-control.XXXXXX")
    cleanup=1
fi
trap '[ "$cleanup" -eq 1 ] && rm -rf "$work"' EXIT

pass=0
fail=0

run_expr() {
    name=$1
    expr=$2
    expected=$3
    f="$work/$name.metta"
    printf '!(import! &self "%s/lib/tcalc_gslt_control.metta")\n!%s\n' "$root" "$expr" > "$f"
    raw=$("$bin" "$f" 2>&1) || {
        echo "FAIL [$name]: nonzero exit: $raw"
        fail=$((fail + 1))
        return
    }
    # Drop the leading "true" from !(import! ...)
    got=$(printf '%s\n' "$raw" | sed '1{/^true$/d;}')
    lines=$(printf '%s\n' "$got" | wc -l)
    if [ "$lines" -ne 1 ]; then
        echo "FAIL [$name]: expected 1 deterministic result, got $lines lines:"
        printf '%s\n' "$got"
        fail=$((fail + 1))
        return
    fi
    case "$got" in
        $expected)
            pass=$((pass + 1))
            ;;
        *)
            echo "FAIL [$name]:"
            echo "  expected: $expected"
            echo "  got:      $got"
            fail=$((fail + 1))
            ;;
    esac
}

scoped="$here/ScopedImplication.module"
lambda="$here/CallByValue.module"
shortc="$here/ShortCircuit.module"

# ---- 1. Scoped natural deduction lowered to an agenda machine ----
decl_agenda='(agenda (judgment "Proves") (holds "Yes"))'

run_expr agenda_generate \
    "(case (tcalc:control-generate \"$scoped\" \"\" LNil $decl_agenda) (((tcalc:control-generated \$l \$c \$r \$n) (generated \$c \$r (> \$n 0))) (\$o \$o)))" \
    '(generated (control agenda "Judgment" "ProvesState" "ProvesRun" "ProvesAgenda" "ProvesEnd" "ProvesDone") (LCons "Hyp" (LCons "Weaken" (LCons "ImpIntro" (LCons "AndIntro" (LCons "ProvesFinish" LNil))))) true)'

# Positive: weakening empty |- p => (q => p)
run_expr agenda_pos_weakening \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"Imp\\\"(\\\"Q\\\", \\\"P\\\")))\")" \
    '(observed yes)'

# Positive: shared assumption empty |- p => (p & p)
run_expr agenda_pos_shared \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"And\\\"(\\\"P\\\", \\\"P\\\")))\")" \
    '(observed yes)'

# Positive: nonempty context q, p |- p & q
run_expr agenda_pos_context \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Assume\\\"(\\\"Q\\\", \\\"Assume\\\"(\\\"P\\\", \\\"Empty\\\")), \\\"And\\\"(\\\"P\\\", \\\"Q\\\"))\")" \
    '(observed yes)'

# Negative: scope escape empty |- (p => p) & p
run_expr agenda_neg_escape \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"And\\\"(\\\"Imp\\\"(\\\"P\\\", \\\"P\\\"), \\\"P\\\"))\")" \
    '(observed no)'

# Negative: unprovable atom empty |- p
run_expr agenda_neg_atom \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"P\\\")\")" \
    '(observed no)'

# Negative: Weaken drops assumptions, never invents them: q |- p
run_expr agenda_neg_other_atom \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Assume\\\"(\\\"Q\\\", \\\"Empty\\\"), \\\"P\\\")\")" \
    '(observed no)'

# Branching control distinction on p |- p: Hyp reaches Done (may=yes), Weaken sticks (must=no)
run_expr agenda_branch_may \
    "(tcalc:control-observe (observe (modality may)) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Assume\\\"(\\\"P\\\", \\\"Empty\\\"), \\\"P\\\")\")" \
    '(observed yes)'

run_expr agenda_branch_must \
    "(tcalc:control-observe (observe (modality must)) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Assume\\\"(\\\"P\\\", \\\"Empty\\\"), \\\"P\\\")\")" \
    '(observed no)'

# Standalone .tcalc write and direct execution under --lang tcalc
tcalc_out="$work/scoped_weakening.tcalc"
run_expr agenda_write_tcalc \
    "(tcalc:control-observe-write (observe) \"$scoped\" \"\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"Imp\\\"(\\\"Q\\\", \\\"P\\\")))\" \"$tcalc_out\")" \
    "(tcalc:gslt-written \"$tcalc_out\")"

if "$bin" --lang tcalc "$tcalc_out" 2>&1 | grep -q '(hitAny)'; then
    pass=$((pass + 1))
else
    echo "FAIL [agenda_run_tcalc]: standalone tcalc run did not produce (hitAny)"
    fail=$((fail + 1))
fi

# ---- 2. Beta-only Lambda lowered to CBV, CBN, and R-to-L CBV ----
decl_cbv='(evaluation (values "Lam" "Ok") (strict "App" 0 1))'
decl_cbn='(evaluation (values "Lam" "Ok") (strict "App" 0))'
decl_r2l='(evaluation (values "Lam" "Ok") (strict "App" 1 0))'

run_expr eval_generate_cbv \
    "(case (tcalc:control-generate \"$lambda\" \"\" LNil $decl_cbv) (((tcalc:control-generated \$l \$c \$r \$n) (generated \$c \$r (> \$n 0))) (\$o \$o)))" \
    '(generated (control evaluation) (LCons "Beta/Lam" (LCons "Beta/Ok" (LCons "App/eval0" (LCons "App/eval1" (LCons "Value/Lam" (LCons "Value/Ok" LNil)))))) true)'

run_expr eval_generate_cbn \
    "(case (tcalc:control-generate \"$lambda\" \"\" LNil $decl_cbn) (((tcalc:control-generated \$l \$c \$r \$n) (generated \$c \$r (> \$n 0))) (\$o \$o)))" \
    '(generated (control evaluation) (LCons "Beta" (LCons "App/eval0" LNil)) true)'

# Positive CBV: (\x. x) ((\y. y) ok) must reach ok
run_expr eval_cbv_pos_nested \
    "(tcalc:control-observe (observe (target (term \"\\\"Ok\\\"\")) (modality must)) \"$lambda\" \"\" LNil $decl_cbv \"Term\" \"\\\"App\\\"(\\\"Lam\\\"(^.#0), \\\"App\\\"(\\\"Lam\\\"(^.#0), \\\"Ok\\\"))\")" \
    '(observed yes)'

# Discriminating K Omega = (\x. ok) ((\y. y y) (\y. y y)): CBN reaches ok (must), CBV cycles (no)
k_omega='\"App\"(\"Lam\"(^.\"Ok\"), \"App\"(\"Lam\"(^.\"App\"(#0, #0)), \"Lam\"(^.\"App\"(#0, #0))))'
run_expr eval_cbn_k_omega \
    "(tcalc:control-observe (observe (target (term \"\\\"Ok\\\"\")) (modality must)) \"$lambda\" \"\" LNil $decl_cbn \"Term\" \"$k_omega\")" \
    '(observed yes)'

run_expr eval_cbv_k_omega_no \
    "(tcalc:control-observe (observe (target (term \"\\\"Ok\\\"\"))) \"$lambda\" \"\" LNil $decl_cbv \"Term\" \"$k_omega\")" \
    '(observed no)'

# Discriminating L-to-R vs R-to-L CBV on ((\x. x) ok) Omega: L-to-R reaches (ok Omega), R-to-L does not
lr_term='\"App\"(\"App\"(\"Lam\"(^.#0), \"Ok\"), \"App\"(\"Lam\"(^.\"App\"(#0, #0)), \"Lam\"(^.\"App\"(#0, #0))))'
lr_mid='\"App\"(\"Ok\", \"App\"(\"Lam\"(^.\"App\"(#0, #0)), \"Lam\"(^.\"App\"(#0, #0))))'
run_expr eval_l2r_reaches_mid \
    "(tcalc:control-observe (observe (target (term \"$lr_mid\"))) \"$lambda\" \"\" LNil $decl_cbv \"Term\" \"$lr_term\")" \
    '(observed yes)'

run_expr eval_r2l_skips_mid \
    "(tcalc:control-observe (observe (target (term \"$lr_mid\"))) \"$lambda\" \"\" LNil $decl_r2l \"Term\" \"$lr_term\")" \
    '(observed no)'

# Negative CBV: stuck application (ok ok) never reaches ok
run_expr eval_cbv_neg_stuck \
    "(tcalc:control-observe (observe (target (term \"\\\"Ok\\\"\"))) \"$lambda\" \"\" LNil $decl_cbv \"Term\" \"\\\"App\\\"(\\\"Ok\\\", \\\"Ok\\\")\")" \
    '(observed no)'

# ---- 3. Short-circuit vs eager evaluation beside a visible effect ----
decl_sc='(evaluation (values "True" "False" "Boom") (strict "And" 0))'
decl_eager='(evaluation (values "True" "False" "Boom") (strict "And" 0 1))'

# Short-circuit: false && loop reaches false (must) without firing Loop ~> Boom
run_expr sc_reaches_false \
    "(tcalc:control-observe (observe (target (term \"\\\"False\\\"\")) (modality must)) \"$shortc\" \"\" LNil $decl_sc \"Exp\" \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")" \
    '(observed yes)'

run_expr sc_no_effect \
    "(tcalc:control-observe (observe (target (term \"\\\"And\\\"(\\\"False\\\", \\\"Boom\\\")\"))) \"$shortc\" \"\" LNil $decl_sc \"Exp\" \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")" \
    '(observed no)'

# Eager: false && loop DOES fire Loop ~> Boom before reducing to false
run_expr eager_fires_effect \
    "(tcalc:control-observe (observe (target (term \"\\\"And\\\"(\\\"False\\\", \\\"Boom\\\")\"))) \"$shortc\" \"\" LNil $decl_eager \"Exp\" \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")" \
    '(observed yes)'

run_expr eager_still_false \
    "(tcalc:control-observe (observe (target (term \"\\\"False\\\"\")) (modality must)) \"$shortc\" \"\" LNil $decl_eager \"Exp\" \"\\\"And\\\"(\\\"False\\\", \\\"Loop\\\")\")" \
    '(observed yes)'

# ---- 4. Negative installation cases ----
run_expr ref_agenda_unbound \
    "(tcalc:control-generate \"$here/refused_agenda_unbound.module\" \"\" LNil $decl_agenda)" \
    "(tcalc:control-generate \"$here/refused_agenda_unbound.module\" \"\" LNil $decl_agenda)"

run_expr ref_agenda_bad_rhs \
    "(tcalc:control-generate \"$here/refused_agenda_bad_rhs.module\" \"\" LNil $decl_agenda)" \
    '(tcalc:control-invalid "a clause whose right side is not the verdict" *)'

run_expr ref_agenda_bad_premise \
    "(tcalc:control-generate \"$here/refused_agenda_bad_premise.module\" \"\" LNil $decl_agenda)" \
    "(tcalc:control-generate \"$here/refused_agenda_bad_premise.module\" \"\" LNil $decl_agenda)"

run_expr ref_eval_has_step \
    "(tcalc:control-generate \"$here/refused_eval_has_step.module\" \"\" LNil (evaluation (values \"Ok\") (strict \"App\" 0)))" \
    "(tcalc:control-generate \"$here/refused_eval_has_step.module\" \"\" LNil (evaluation (values \"Ok\") (strict \"App\" 0)))"

run_expr ref_reader_passthrough \
    "(tcalc:control-generate \"$here/refused_sort_mismatch.module\" \"\" LNil (evaluation (values \"P\") (strict \"F\" 0)))" \
    '(tcalc:gslt-invalid *)'

run_expr ref_undeclared_judgment \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"NoSuch\") (holds \"Yes\")))" \
    '(tcalc:control-invalid "an agenda'\''s judgment the module does not declare" *)'

run_expr ref_non_nullary_verdict \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Proves\")))" \
    '(tcalc:control-invalid "the judgment and verdict are the same constructor" *)'

run_expr ref_verdict_wrong_sort \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"P\")))" \
    '(tcalc:control-invalid "the verdict has the judgment'\''s sort" *)'

run_expr ref_no_clauses \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Imp\") (holds \"P\")))" \
    '(tcalc:control-invalid "an agenda'\''s judgment has no inference clauses" *)'

run_expr ref_unknown_decl \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (bogus 1))" \
    '(tcalc:control-invalid "a declaration that is neither (agenda ...) nor (evaluation ...)" *)'

run_expr ref_strict_oob \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Lam\" \"Ok\") (strict \"App\" 2)))" \
    '(tcalc:control-invalid "a strict position out of range" *)'

run_expr ref_strict_binder \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Ok\") (strict \"Lam\" 0)))" \
    '(tcalc:control-invalid "a strict position holding a binder" *)'

run_expr ref_value_and_strict \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Lam\" \"App\") (strict \"App\" 0)))" \
    '(tcalc:control-invalid "a constructor declared both value and strict" *)'

run_expr ref_dup_strict_pos \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Lam\" \"Ok\") (strict \"App\" 0 0)))" \
    '(tcalc:control-invalid "a strict declaration repeats a position" *)'

run_expr ref_wrong_start_sort \
    "(tcalc:control-observe (observe) \"$scoped\" \"\" LNil $decl_agenda \"Prop\" \"\\\"P\\\"\")" \
    '(tcalc:control-invalid "an agenda'\''s start is a goal of the judgment'\''s sort" *)'

# ---- 5. Strict-operand boundary, hygiene, rule collisions, unknown/duplicate keys ----
hygiene="$here/CaptureHygiene.module"

# Non-value strict operand in outer redex checked: F(Redex(x)) ~> Done must not bypass strict F
run_expr ref_nonvalue_strict_operand \
    "(tcalc:control-generate \"$here/refused_eval_nonvalue_strict.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))" \
    '(tcalc:control-invalid "a strict operand whose pattern head is not a declared value" *)'

# Bare-variable LHS rule checked under evaluation declaration
run_expr ref_bare_var_lhs \
    "(tcalc:control-generate \"$here/refused_eval_bare_var.module\" \"\" LNil (evaluation (values \"Done\") (strict \"F\" 0)))" \
    '(tcalc:control-invalid "a bare-variable rule bypasses strict evaluation" *)'

# Rule-name collision with generated congruence rule checked
run_expr ref_eval_rule_collision \
    "(tcalc:control-generate \"$here/refused_eval_rule_collision.module\" \"\" LNil $decl_cbn)" \
    "(tcalc:control-generate \"$here/refused_eval_rule_collision.module\" \"\" LNil $decl_cbn)"

# Unknown or duplicate declaration keys checked (cannot silently alter strategy)
run_expr ref_agenda_unknown_key \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\") (mode fast)))" \
    '(tcalc:control-invalid "an unknown or malformed agenda declaration entry" *)'

run_expr ref_agenda_dup_judgment \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (judgment \"Proves\") (holds \"Yes\")))" \
    '(tcalc:control-invalid "an agenda declaration repeats (judgment ...)" *)'

run_expr ref_agenda_dup_holds \
    "(tcalc:control-generate \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\") (holds \"Yes\")))" \
    '(tcalc:control-invalid "an agenda declaration repeats (holds ...)" *)'

run_expr ref_eval_unknown_key \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Lam\" \"Ok\") (strict \"App\" 0) (order rtl)))" \
    '(tcalc:control-invalid "an unknown or malformed evaluation declaration entry" *)'

run_expr ref_eval_dup_values \
    "(tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values \"Lam\") (values \"Ok\") (strict \"App\" 0)))" \
    '(tcalc:control-invalid "an evaluation declaration repeats (values ...)" *)'

# Without a Term value the function can still step, but the strict beta rule cannot fire.
run_expr unreturning_function_keeps_context \
    "(let (tcalc:control-generated \$l \$c \$rs \$n) (tcalc:control-generate \"$lambda\" \"\" LNil (evaluation (values) (strict \"App\" 0))) \$rs)" \
    '(LCons "App/eval0" LNil)'

guards="$here/ValueGuards.module"
three='(evaluation (values "A" "B") (strict "Three" 0 1 2))'
run_expr linear_value_guards \
    "(case (tcalc:control-generate \"$guards\" \"\" LNil $three) (((tcalc:control-generated \$l \$c \$r \$n) (labels \$r)) (\$o \$o)))" \
    '(labels (LCons "Pulse" (LCons "Three/eval0" (LCons "Three/eval1" (LCons "Three/eval2" (LCons "Value/A" (LCons "Value/B" LNil)))))))'
run_expr guard_all_previous_values "(tcalc:control-observe (observe (target (term \"\\\"Three\\\"(\\\"B\\\", \\\"A\\\", \\\"A\\\")\"))) \"$guards\" \"\" LNil $three \"Exp\" \"\\\"Three\\\"(\\\"B\\\", \\\"A\\\", \\\"Tick\\\")\")" '(observed yes)'
run_expr guard_second_still_pending "(tcalc:control-observe (observe (target (term \"\\\"Three\\\"(\\\"B\\\", \\\"Tick\\\", \\\"A\\\")\"))) \"$guards\" \"\" LNil $three \"Exp\" \"\\\"Three\\\"(\\\"B\\\", \\\"Tick\\\", \\\"Tick\\\")\")" '(observed no)'
run_expr empty_value_and_strict_tables "(tcalc:control-observe (observe (target (term \"\\\"A\\\"\"))) \"$guards\" \"\" LNil (evaluation (values)) \"Exp\" \"\\\"Tick\\\"\")" '(observed yes)'

# Positive capture-hygiene control (evaluation): authored body variable literally named argumentAt1V0
# (\x. ok) (\y. y) MUST reduce to ok; if captured nonlinearly it would fail!
run_expr hygiene_eval_no_capture \
    "(tcalc:control-observe (observe (target (term \"\\\"Ok\\\"\")) (modality must)) \"$hygiene\" \"LambdaClash\" LNil $decl_cbv \"Term\" \"\\\"App\\\"(\\\"Lam\\\"(^.\\\"Ok\\\"), \\\"Lam\\\"(^.#0))\")" \
    '(observed yes)'

# Positive capture-hygiene control (agenda): authored context variable literally named agendaRest
run_expr hygiene_agenda_no_capture_pos \
    "(tcalc:control-observe (observe) \"$hygiene\" \"AgendaClash\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Assume\\\"(\\\"P\\\", \\\"Empty\\\"), \\\"P\\\")\")" \
    '(observed yes)'

run_expr hygiene_agenda_no_capture_neg \
    "(tcalc:control-observe (observe) \"$hygiene\" \"AgendaClash\" LNil $decl_agenda \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"P\\\")\")" \
    '(observed no)'

# ---- 6. Value irreducibility and agenda state isolation ----
run_expr ref_eval_reducible_value \
    "(tcalc:control-generate \"$here/refused_eval_reducible_value.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0 1)))" \
    '(tcalc:control-invalid "a value constructor has a root rewrite rule" *)'

run_expr ref_eval_value_equation \
    "(tcalc:control-generate \"$here/refused_eval_value_equation.module\" \"\" LNil (evaluation (values \"V\" \"W\") (strict \"F\" 0)))" \
    '(tcalc:control-invalid "an equation rewrites a declared value constructor" *)'

run_expr ref_agenda_bare_var \
    "(tcalc:control-generate \"$here/refused_agenda_bare_var.module\" \"\" LNil $decl_agenda)" \
    '(tcalc:control-invalid "a bare-variable rule could rewrite the agenda'\''s states" *)'

run_expr ref_agenda_bare_eq \
    "(tcalc:control-generate \"$here/refused_agenda_bare_eq.module\" \"\" LNil $decl_agenda)" \
    '(tcalc:control-invalid "a bare-variable equation could equate the agenda'\''s states" *)'

if [ "$fail" -ne 0 ]; then
    echo "FAIL: control schema generation ($pass passed, $fail failed)"
    exit 1
fi
echo "PASS: control schema generation ($pass passed, 0 failed)"
