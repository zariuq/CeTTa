#!/bin/sh
# Declared dispatch (Maranget sorted pattern-complement lowering) and guarded ordered-otherwise
# resolution with pending-earlier-branch and speculative-commit vs immediate-once discriminators.
#   sh tests/tcalc/modules/dispatch/run.sh CETTA [WORK]
set -eu

bin=$1
root=$(pwd)
here="$root/tests/tcalc/modules/dispatch"
ctrl="$root/tests/tcalc/modules/control"

is_he=0
case "$(basename "$bin")" in
    he_engine.py|metta-repl*) is_he=1 ;;
esac
if [ "${TCALC_SCRIPT_LANGUAGE:-}" = "he" ]; then
    is_he=1
fi
if [ "$is_he" -eq 1 ]; then
    cases_lib="$root/lib/tcalc_gslt_cases.metta"
else
    cases_lib="$root/lib/tcalc_gslt_dispatch.metta"
fi

cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-dispatch.XXXXXX")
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
    printf '!(import! &self "%s")\n!%s\n' "$cases_lib" "$expr" > "$f"
    raw=$("$bin" "$f" 2>&1) || {
        echo "FAIL [$name]: nonzero exit: $raw"
        fail=$((fail + 1))
        return
    }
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

run_script() {
    name=$1
    body=$2
    expected=$3
    f="$work/$name.metta"
    printf '!(import! &self "%s/lib/tcalc_gslt_dispatch.metta")\n%s\n' "$root" "$body" > "$f"
    raw=$("$bin" "$f" 2>&1) || {
        echo "FAIL [$name]: nonzero exit: $raw"
        fail=$((fail + 1))
        return
    }
    got=$(printf '%s\n' "$raw" | tail -1)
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

em="$here/ErlangMatch.module"
scoped="$ctrl/ScopedImplication.module"

# ---- Part 1: Structural dispatch lowering to pure positive TER rules ----
decl_ab='(dispatch (head "Match") (mode first-match) (order "CaseA" "CaseB") (otherwise "Default"))'
decl_ba='(dispatch (head "Match") (mode first-match) (order "CaseB" "CaseA") (otherwise "Default"))'
decl_all='(dispatch (head "Match") (mode all))'
decl_excl='(dispatch (head "Match") (mode exclusive) (exhaustive true))'

# Generate CaseA -> CaseB -> Default: 3 pairwise-disjoint positive TER rules
run_expr disp_gen_ab \
    "(case (tcalc:dispatch-generate \"$em\" \"\" LNil $decl_ab) (((tcalc:dispatch-generated \$l \$c \$r \$n) (generated \$c \$r (> \$n 0))) (\$o \$o)))" \
    '(generated (dispatch-control "Match" first-match) (LCons "CaseA" (LCons "CaseB" (LCons "Default" LNil))) true)'

# Overlap point Pair(TagA, TagB) under CaseA-first: MUST hit ResA(TagB), NEVER ResB or ResDef
run_expr disp_ab_overlap_hits_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (modality must)) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

run_expr disp_ab_overlap_no_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"TagA\\\")\"))) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

run_expr disp_ab_overlap_no_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\"))) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

# Second arm Pair(TagB, TagB): MUST hit ResB(TagB), NEVER ResDef
run_expr disp_ab_second_hits_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"TagB\\\")\")) (modality must)) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

run_expr disp_ab_second_no_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagB\\\"))\"))) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

# Fallback Pair(TagB, TagA): MUST hit ResDef(Pair(TagB, TagA)) (generated complement with binding!)
run_expr disp_ab_fallback_hits_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")) (modality must)) \"$em\" \"\" LNil $decl_ab \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")" \
    '(observed yes)'

# Swapped order CaseB-first on SAME source module: Pair(TagA, TagB) MUST hit ResB(TagA), NEVER ResA(TagB)
run_expr disp_ba_overlap_hits_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"TagA\\\")\")) (modality must)) \"$em\" \"\" LNil $decl_ba \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

run_expr disp_ba_overlap_no_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\"))) \"$em\" \"\" LNil $decl_ba \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

# Mode all on SAME source module: Pair(TagA, TagB) reaches ALL THREE targets
run_expr disp_all_reaches_all_three \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (target (term \"\\\"ResB\\\"(\\\"TagA\\\")\")) (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")) (combine all)) \"$em\" \"\" LNil $decl_all \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

# Mode exclusive on disjoint ExclusiveOk theory: ACCEPTED & runs
run_expr disp_excl_ok \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (modality must)) \"$em\" \"ExclusiveOk\" LNil $decl_excl \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

# ---- Negative structural dispatch controls ----
# Erlang condition #1: delete fallback arm -> checked with exact uncovered witness Pair(TagB, TagA)
run_expr ref_missing_arm \
    "(tcalc:dispatch-generate \"$em\" \"MissingArm\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\")))" \
    '(tcalc:dispatch-invalid "a non-exhaustive dispatch group (uncovered pattern)" (apply "Match" (LCons (apply "Pair" (LCons (apply "TagB" LNil) (LCons (apply "TagA" LNil) LNil))) LNil)))'

# Explicit exhaustive false accepts MissingArm
run_expr disp_partial_optin \
    "(case (tcalc:dispatch-generate \"$em\" \"MissingArm\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (exhaustive false))) (((tcalc:dispatch-generated \$l \$c \$r \$n) (ok \$r)) (\$o \$o)))" \
    '(ok (LCons "CaseA" (LCons "CaseB" LNil)))'

# Shadowed (unreachable) arm checked: Default placed before CaseA
run_expr ref_shadowed_arm \
    "(tcalc:dispatch-generate \"$em\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"Default\" \"CaseA\" \"CaseB\")))" \
    '(tcalc:dispatch-invalid "an unreachable (shadowed) rule in first-match dispatch" "CaseA")'

# Exclusive mode rejects overlapping CaseA / CaseB
run_expr ref_exclusive_overlap \
    "(tcalc:dispatch-generate \"$em\" \"\" LNil $decl_excl)" \
    '(tcalc:dispatch-invalid "overlapping rules in an exclusive dispatch group" *)'

# Omitted rule from order checked
run_expr ref_omitted_rule \
    "(tcalc:dispatch-generate \"$em\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\")))" \
    '(tcalc:dispatch-invalid "a rule for the dispatch head is omitted from (order ...)" "Default")'

# Non-linear LHS checked
run_expr ref_nonlinear \
    "(tcalc:dispatch-generate \"$em\" \"NonLinear\" LNil (dispatch (head \"Match\") (mode first-match) (order \"EqArm\") (otherwise \"Default\")))" \
    "(tcalc:dispatch-generate \"$em\" \"NonLinear\" LNil (dispatch (head \"Match\") (mode first-match) (order \"EqArm\") (otherwise \"Default\")))"

# Premised arm before a later arm checked in pure structural mode
run_expr ref_premised_early \
    "(tcalc:dispatch-generate \"$em\" \"PremisedEarly\" LNil (dispatch (head \"Match\") (mode first-match) (order \"Guarded\") (otherwise \"Default\")))" \
    "(tcalc:dispatch-generate \"$em\" \"PremisedEarly\" LNil (dispatch (head \"Match\") (mode first-match) (order \"Guarded\") (otherwise \"Default\")))"

# Equations beside structural pattern-complement checked
run_expr ref_equations \
    "(tcalc:dispatch-generate \"$em\" \"WithEq\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\") (otherwise \"Default\")))" \
    "(tcalc:dispatch-generate \"$em\" \"WithEq\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\") (otherwise \"Default\")))"

# Declaration hygiene diagnostics
run_expr ref_unknown_key \
    "(tcalc:dispatch-generate \"$em\" \"\" LNil (dispatch (head \"Match\") (mode all) (bogus 1)))" \
    '(tcalc:dispatch-invalid "an unknown or malformed dispatch entry" *)'

run_expr ref_order_on_all \
    "(tcalc:dispatch-generate \"$em\" \"\" LNil (dispatch (head \"Match\") (mode all) (order \"CaseA\")))" \
    '(tcalc:dispatch-invalid "mode all does not accept (order ...)" *)'

run_expr ref_otherwise_on_exclusive \
    "(tcalc:dispatch-generate \"$em\" \"ExclusiveOk\" LNil (dispatch (head \"Match\") (mode exclusive) (otherwise \"CaseA\")))" \
    '(tcalc:dispatch-invalid "mode exclusive does not accept (otherwise ...)" *)'

# ---- Part 2: Guarded ordered otherwise with pending earlier branch + rollback vs immediate-once (PeTTa) ----
if [ "$is_he" -eq 0 ]; then
# A. Pending earlier branch (fuel 1 -> observed unknown): MUST stay pending, NEVER fire otherwise, keep ticket & empty out
run_script res_pending_no_fallthrough "
!(bind! &req (new-space))
!(bind! &out (new-space))
!(add-atom &req (ticket))
!(let \$r (tcalc:dispatch-resolve speculative-commit
     ((guarded arm1
        (obs-control (observe (fuel 1)) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
        ((take &req (ticket)) (make &out (primary)))
        primary)
      (otherwise fallback
        ((take &req (ticket)) (make &out (fallback)))
        fallback)))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))
" '(result (dispatch-pending arm1 unknown) ((ticket)) ())'

# B. Definite no earlier branch (empty |- p -> observed no): otherwise DOES fire, consumes ticket, publishes fallback
run_script res_definite_no_falls_through "
!(bind! &req (new-space))
!(bind! &out (new-space))
!(add-atom &req (ticket))
!(let \$r (tcalc:dispatch-resolve speculative-commit
     ((guarded arm1
        (obs-control (observe) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"P\\\")\")
        ((take &req (ticket)) (make &out (primary)))
        primary)
      (otherwise fallback
        ((take &req (ticket)) (make &out (fallback)))
        fallback)))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))
" '(result (dispatched fallback fallback) () ((fallback)))'

# C. Yes earlier branch (empty |- p => p -> observed yes): arm1 commits, otherwise NEVER runs
run_script res_yes_commits_arm1 "
!(bind! &req (new-space))
!(bind! &out (new-space))
!(add-atom &req (ticket))
!(let \$r (tcalc:dispatch-resolve speculative-commit
     ((guarded arm1
        (obs-control (observe) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
        ((take &req (ticket)) (make &out (primary)))
        primary)
      (otherwise fallback
        ((take &req (ticket)) (make &out (fallback)))
        fallback)))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))
" '(result (dispatched arm1 primary) () ((primary)))'

# D1. Rollback vs HE/PeTTa immediate-once: speculative-commit rolls back failed tentative write before otherwise
run_script res_speculative_rollback "
!(bind! &log (new-space))
!(let \$r (tcalc:dispatch-resolve speculative-commit
     ((guarded arm1 (verdict (observed yes)) ((make &log (tried arm1)) (fail)) arm1)
      (otherwise fallback ((make &log (fallback))) ok)))
   (result \$r (collapse (get-atoms &log))))
" '(result (dispatched fallback ok) ((fallback)))'

# D2. Same arms under immediate-once: earlier answerless branch keeps (tried arm1) write (no rollback!)
run_script res_immediate_keeps_write "
!(bind! &log (new-space))
!(let \$r (tcalc:dispatch-resolve immediate-once
     ((guarded arm1 (verdict (observed yes)) ((make &log (tried arm1)) (fail)) arm1)
      (otherwise fallback ((make &log (fallback))) ok)))
   (result \$r (collapse (get-atoms &log))))
" '(result (dispatched fallback ok) ((tried arm1) (fallback)))'

# E1. Combined discriminator (speculative-commit): arm1 takes ticket + writes log then fails; arm2 hits fuel-unknown;
#     ticket stays intact, log stays empty, otherwise NEVER fires!
run_script res_combined_speculative_pending "
!(bind! &req (new-space))
!(bind! &log (new-space))
!(add-atom &req (ticket))
!(let \$r (tcalc:dispatch-resolve speculative-commit
     ((guarded arm1 (verdict (observed yes)) ((take &req (ticket)) (make &log (tried arm1)) (fail)) arm1)
      (guarded arm2
        (obs-control (observe (fuel 1)) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
        ((take &req (ticket)) (make &log (arm2)))
        arm2)
      (otherwise fallback ((take &req (ticket)) (make &log (fallback))) fallback)))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &log))))
" '(result (dispatch-pending arm2 unknown) ((ticket)) ())'

# E2. Same combined discriminator under immediate-once: arm1's take & write leak before arm2 hits pending unknown!
run_script res_combined_immediate_pending "
!(bind! &req (new-space))
!(bind! &log (new-space))
!(add-atom &req (ticket))
!(let \$r (tcalc:dispatch-resolve immediate-once
     ((guarded arm1 (verdict (observed yes)) ((take &req (ticket)) (make &log (tried arm1)) (fail)) arm1)
      (guarded arm2
        (obs-control (observe (fuel 1)) \"$scoped\" \"\" LNil (agenda (judgment \"Proves\") (holds \"Yes\")) \"Judgment\" \"\\\"Proves\\\"(\\\"Empty\\\", \\\"Imp\\\"(\\\"P\\\", \\\"P\\\"))\")
        ((take &req (ticket)) (make &log (arm2)))
        arm2)
      (otherwise fallback ((take &req (ticket)) (make &log (fallback))) fallback)))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &log))))
" '(result (dispatch-pending arm2 unknown) () ((tried arm1)))'

# F. Resolver declaration diagnostics: otherwise not last, unknown policy
run_expr ref_res_otherwise_not_last \
    "(tcalc:dispatch-resolve speculative-commit ((otherwise a () ok) (guarded b (verdict (observed yes)) () ok)))" \
    '(tcalc:dispatch-invalid "malformed dispatch arms (expected guarded arms and optional final otherwise)" *)'

run_expr ref_res_bad_policy \
    "(tcalc:dispatch-resolve bogus ())" \
    '(tcalc:dispatch-invalid "dispatch policy must be speculative-commit or immediate-once" bogus)'

# G. Occurrence-identity discriminator: two distinct arms commit the exact same bare atom (no marker)
#    and the exact same answer; space state is indistinguishable while the returned arm label differs.
run_script res_same_atom_different_arm "
!(bind! &out1 (new-space))
!(bind! &out2 (new-space))
!(let* ((\$r1 (tcalc:dispatch-resolve speculative-commit
               ((guarded arm1 (verdict (observed yes)) ((make &out1 (out same))) same)
                (guarded arm2 (verdict (observed yes)) ((make &out1 (out same))) same))))
        (\$r2 (tcalc:dispatch-resolve speculative-commit
               ((guarded arm1 (verdict (observed no))  ((make &out2 (out same))) same)
                (guarded arm2 (verdict (observed yes)) ((make &out2 (out same))) same))))
        (\$s1 (collapse (get-atoms &out1)))
        (\$s2 (collapse (get-atoms &out2))))
   (result \$r1 \$r2 \$s1 \$s2 (== \$s1 \$s2) (not (== \$r1 \$r2))))
" '(result (dispatched arm1 same) (dispatched arm2 same) ((out same)) ((out same)) true true)'

# G2. Same bare atom & answer when arm1 fails and rolls back under speculative-commit, falling through to otherwise arm2
run_script res_same_atom_rollback_to_otherwise "
!(bind! &out1 (new-space))
!(bind! &out2 (new-space))
!(let* ((\$r1 (tcalc:dispatch-resolve speculative-commit
               ((guarded arm1 (verdict (observed yes)) ((make &out1 (out same))) same)
                (otherwise arm2 ((make &out1 (out same))) same))))
        (\$r2 (tcalc:dispatch-resolve speculative-commit
               ((guarded arm1 (verdict (observed yes)) ((make &out2 (out same)) (fail)) same)
                (otherwise arm2 ((make &out2 (out same))) same))))
        (\$s1 (collapse (get-atoms &out1)))
        (\$s2 (collapse (get-atoms &out2))))
   (result \$r1 \$r2 \$s1 \$s2 (== \$s1 \$s2) (not (== \$r1 \$r2))))
" '(result (dispatched arm1 same) (dispatched arm2 same) ((out same)) ((out same)) true true)'
fi

# ---- Part 3: Value-domain dispatch complement (positive, negative, and hygiene controls) ----
vd="$here/ValueDispatch.module"
decl_vd_full='(dispatch (head "Match") (mode first-match) (order "CaseA" "CaseB") (otherwise "Default"))'
decl_vd_vals='(dispatch (head "Match") (mode first-match) (order "CaseA" "CaseB") (otherwise "Default") (values "TagA" "TagB" "Pair"))'

# A/B contrast on EvalMatch: without (values ...) Default fires on unevaluated Tick; with (values ...) it does NOT
run_expr val_unrestricted_fires_default_on_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Tick\\\")\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_full \"Ans\" \"\\\"Match\\\"(\\\"Tick\\\")\")" \
    '(observed yes)'

run_expr val_unrestricted_run_tick_leaks_default \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Tick\\\")\"))) \"$vd\" \"\" LNil $decl_vd_full \"Ans\" \"\\\"Run\\\"(\\\"Tick\\\")\")" \
    '(observed yes)'

run_expr val_restricted_blocks_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Tick\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Tick\\\")\")" \
    '(observed no)'

run_expr val_restricted_blocks_step \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Step\\\"(\\\"TagA\\\"))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Step\\\"(\\\"TagA\\\"))\")" \
    '(observed no)'

# Unevaluated nested operands blocked under CaseA, CaseB, and Default (both shallow and deeply nested)
run_expr val_restricted_blocks_pair_left_tick_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"Tick\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"Tick\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

run_expr val_restricted_blocks_pair_left_tick_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"Tick\\\", \\\"TagB\\\"))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"Tick\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

run_expr val_restricted_blocks_pair_right_tick_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"Tick\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"Tick\\\"))\")" \
    '(observed no)'

run_expr val_restricted_blocks_pair_right_tick_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\")" \
    '(observed no)'

run_expr val_restricted_blocks_deep_tick_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\")))\")" \
    '(observed no)'

run_expr val_restricted_blocks_deep_tick_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Pair\\\"(\\\"TagA\\\", \\\"Tick\\\")))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Pair\\\"(\\\"TagA\\\", \\\"Tick\\\")))\")" \
    '(observed no)'

# Positive value-domain execution: overlap, second arm, fallback, and deeply nested pure values
run_expr val_restricted_overlap_hits_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

run_expr val_restricted_overlap_no_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"TagA\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

run_expr val_restricted_second_hits_b \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResB\\\"(\\\"TagB\\\")\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagB\\\"))\")" \
    '(observed yes)'

run_expr val_restricted_fallback_hits_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")" \
    '(observed yes)'

run_expr val_restricted_deep_value_hits_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\")))\")" \
    '(observed yes)'

run_expr val_restricted_deep_value_hits_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\")))\")) (modality must)) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\")))\")" \
    '(observed yes)'

# Premature-entry Run(e) discriminators: Default never fires before e evaluates to a value
run_expr val_restricted_run_tick_no_premature_default \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Tick\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Run\\\"(\\\"Tick\\\")\")" \
    '(observed no)'

run_expr val_restricted_run_tick_reaches_eval_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"TagA\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Run\\\"(\\\"Tick\\\")\")" \
    '(observed yes)'

run_expr val_restricted_run_step_pair_no_premature_def \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Step\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\")))\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Run\\\"(\\\"Step\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\")))\")" \
    '(observed no)'

run_expr val_restricted_run_step_pair_reaches_a \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"(\\\"TagB\\\")\"))) \"$vd\" \"\" LNil $decl_vd_vals \"Ans\" \"\\\"Run\\\"(\\\"Step\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"TagB\\\")))\")" \
    '(observed yes)'

# Column-order independence on SingleCase: both Pair(Tick, TagB) and Pair(TagB, Tick) are blocked
decl_vd_single='(dispatch (head "Match") (mode first-match) (order "CaseA") (otherwise "Default") (values "TagA" "TagB" "Pair"))'
run_expr val_single_blocks_left_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"Tick\\\", \\\"TagB\\\"))\"))) \"$vd\" \"SingleCase\" LNil $decl_vd_single \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"Tick\\\", \\\"TagB\\\"))\")" \
    '(observed no)'

run_expr val_single_blocks_right_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\"))) \"$vd\" \"SingleCase\" LNil $decl_vd_single \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\")" \
    '(observed no)'

run_expr val_single_accepts_pair_value \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")) (modality must)) \"$vd\" \"SingleCase\" LNil $decl_vd_single \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")" \
    '(observed yes)'

# Single catch-all arm (OnlyDefault) still blocks unevaluated root and nested operands
decl_vd_only_def='(dispatch (head "Match") (mode first-match) (order "Default") (values "TagA" "Pair"))'
run_expr val_only_def_blocks_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Tick\\\")\"))) \"$vd\" \"OnlyDefault\" LNil $decl_vd_only_def \"Ans\" \"\\\"Match\\\"(\\\"Tick\\\")\")" \
    '(observed no)'

run_expr val_only_def_blocks_nested_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"Tick\\\"))\"))) \"$vd\" \"OnlyDefault\" LNil $decl_vd_only_def \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagA\\\", \\\"Tick\\\"))\")" \
    '(observed no)'

run_expr val_only_def_accepts_value \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"TagA\\\")\")) (modality must)) \"$vd\" \"OnlyDefault\" LNil $decl_vd_only_def \"Ans\" \"\\\"Match\\\"(\\\"TagA\\\")\")" \
    '(observed yes)'

# Exhaustiveness over value domain (ValuesOnlyComplete): full signature fails on Tick, value domain succeeds with zero extra Value/* rules
run_expr val_complete_unrestricted_invalid \
    "(tcalc:dispatch-generate \"$vd\" \"ValuesOnlyComplete\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\")))" \
    '(tcalc:dispatch-invalid "a non-exhaustive dispatch group (uncovered pattern)" (apply "Match" (LCons (apply "Tick" LNil) LNil)))'

run_expr val_complete_first_match_ok \
    "(case (tcalc:dispatch-generate \"$vd\" \"ValuesOnlyComplete\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (values \"TagA\" \"TagB\"))) (((tcalc:dispatch-generated \$l \$c \$r \$n) (ok \$c \$r (> \$n 0))) (\$o \$o)))" \
    '(ok (dispatch-control "Match" first-match) (LCons "CaseA" (LCons "CaseB" (LCons "DoTick" LNil))) true)'

run_expr val_complete_exclusive_ok \
    "(case (tcalc:dispatch-generate \"$vd\" \"ValuesOnlyComplete\" LNil (dispatch (head \"Match\") (mode exclusive) (exhaustive true) (values \"TagA\" \"TagB\"))) (((tcalc:dispatch-generated \$l \$c \$r \$n) (ok \$c (> \$n 0))) (\$o \$o)))" \
    '(ok (dispatch-control "Match" exclusive) true)'

run_expr val_complete_runs_value \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"\")) (modality must)) \"$vd\" \"ValuesOnlyComplete\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (values \"TagA\" \"TagB\")) \"Ans\" \"\\\"Match\\\"(\\\"TagA\\\")\")" \
    '(observed yes)'

run_expr val_complete_blocks_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResA\\\"\"))) \"$vd\" \"ValuesOnlyComplete\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (values \"TagA\" \"TagB\")) \"Ans\" \"\\\"Match\\\"(\\\"Tick\\\")\")" \
    '(observed no)'

# Shadowed Default over value domain checked even when non-value Tick exists
run_expr val_shadowed_default_invalid \
    "(tcalc:dispatch-generate \"$vd\" \"ValuesShadowedDefault\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"TagA\" \"TagB\")))" \
    '(tcalc:dispatch-invalid "an unreachable (shadowed) rule in first-match dispatch" "Default")'

# Uncovered exhaustiveness witness must be a value constructor (TagB), never non-value Tick
run_expr val_missing_arm_witness_is_value \
    "(tcalc:dispatch-generate \"$vd\" \"MissingValueArm\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\") (values \"TagA\" \"TagB\")))" \
    '(tcalc:dispatch-invalid "a non-exhaustive dispatch group (uncovered pattern)" (apply "Match" (LCons (apply "TagB" LNil) LNil)))'

# Multi-sort hereditary value guards in exclusive mode (Box -> Tag)
decl_vd_excl_multi='(dispatch (head "Match") (mode exclusive) (exhaustive true) (values "Wrap" "TagA" "TagB"))'
run_expr val_excl_multisort_accepts_value \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"Got\\\"(\\\"TagA\\\")\")) (modality must)) \"$vd\" \"ExclusiveGuarded\" LNil $decl_vd_excl_multi \"Ans\" \"\\\"Match\\\"(\\\"Wrap\\\"(\\\"TagA\\\"))\")" \
    '(observed yes)'

run_expr val_excl_multisort_blocks_inner_nonvalue \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"Got\\\"(\\\"TickTag\\\")\"))) \"$vd\" \"ExclusiveGuarded\" LNil $decl_vd_excl_multi \"Ans\" \"\\\"Match\\\"(\\\"Wrap\\\"(\\\"TickTag\\\"))\")" \
    '(observed no)'

run_expr val_excl_multisort_blocks_outer_nonvalue \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"Got\\\"(\\\"TagA\\\")\"))) \"$vd\" \"ExclusiveGuarded\" LNil $decl_vd_excl_multi \"Ans\" \"\\\"Match\\\"(\\\"DelayBox\\\")\")" \
    '(observed no)'

run_expr ref_val_missing_subsort \
    "(tcalc:dispatch-generate \"$vd\" \"ExclusiveGuarded\" LNil (dispatch (head \"Match\") (mode exclusive) (values \"Wrap\")))" \
    '(tcalc:dispatch-invalid "a sort with no declared value constructors in value-domain dispatch" "Tag")'

# Guest name-collision hygiene: guest declares ValueJudgment, ValueHolds, ValueOf_Exp, ValueOf_Exp_, and sorts Exp & Exp_
decl_vd_clash='(dispatch (head "Match") (mode first-match) (order "CaseA") (otherwise "Default") (values "TagA" "TagB" "Pair" "Wrap_" "SubV"))'
run_expr val_clash_hygiene_accepts_pair \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")) (modality must)) \"$vd\" \"ValueClashHygiene\" LNil $decl_vd_clash \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"TagA\\\"))\")" \
    '(observed yes)'

run_expr val_clash_hygiene_blocks_nested_tick \
    "(tcalc:dispatch-observe (observe (target (term \"\\\"ResDef\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\"))) \"$vd\" \"ValueClashHygiene\" LNil $decl_vd_clash \"Ans\" \"\\\"Match\\\"(\\\"Pair\\\"(\\\"TagB\\\", \\\"Tick\\\"))\")" \
    '(observed no)'

# Negative value-domain declaration & validation diagnostics
run_expr ref_val_pattern_nonvalue \
    "(tcalc:dispatch-generate \"$vd\" \"NonValuePattern\" LNil (dispatch (head \"Match\") (mode first-match) (order \"BadArm\") (otherwise \"Default\") (values \"TagA\" \"TagB\")))" \
    '(tcalc:dispatch-invalid "a dispatch pattern constructor outside the declared value domain" (Pt "BadArm" "Tick"))'

run_expr ref_val_reducible_value \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"TagA\" \"TagB\" \"Pair\" \"Tick\")))" \
    '(tcalc:dispatch-invalid "a value constructor has a root rewrite rule" "Tick")'

run_expr ref_val_equals_head \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"Match\" \"TagA\" \"TagB\" \"Pair\")))" \
    '(tcalc:dispatch-invalid "a value constructor cannot be the dispatch head" "Match")'

run_expr ref_val_duplicate \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"TagA\" \"TagA\" \"TagB\" \"Pair\")))" \
    '(tcalc:dispatch-invalid "a value constructor listed twice" "TagA")'

run_expr ref_val_undeclared \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"TagA\" \"NoSuch\" \"Pair\")))" \
    '(tcalc:dispatch-invalid "a value constructor the module does not declare" "NoSuch")'

run_expr ref_val_empty_values \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values)))" \
    '(tcalc:dispatch-invalid "a dispatch pattern constructor outside the declared value domain" (Pt "CaseA" "Pair"))'

run_expr ref_val_empty_values_only_default \
    "(tcalc:dispatch-generate \"$vd\" \"OnlyDefault\" LNil (dispatch (head \"Match\") (mode first-match) (order \"Default\") (values)))" \
    '(tcalc:dispatch-invalid "a sort with no declared value constructors in value-domain dispatch" "Exp")'

run_expr ref_val_on_all \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode all) (values \"TagA\" \"TagB\" \"Pair\")))" \
    '(tcalc:dispatch-invalid "mode all does not accept (values ...)" *)'

run_expr ref_val_repeated_entry \
    "(tcalc:dispatch-generate \"$vd\" \"\" LNil (dispatch (head \"Match\") (mode first-match) (order \"CaseA\" \"CaseB\") (otherwise \"Default\") (values \"TagA\") (values \"TagB\")))" \
    '(tcalc:dispatch-invalid "a dispatch declaration repeats (values ...)" *)'

if [ "$fail" -ne 0 ]; then
    echo "FAIL: dispatch and resolver suite ($pass passed, $fail failed)"
    exit 1
fi
echo "PASS: dispatch and resolver suite ($pass passed, 0 failed)"
