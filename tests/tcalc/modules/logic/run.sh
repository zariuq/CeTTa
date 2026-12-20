#!/bin/sh
# Verification suite for moded shared logic variables, clause freshening, occurs check,
# Miller eigenvariable non-escape (direct + indirect compound level lowering), suspension
# & sibling resumption, honest floundering / fuel unknown, and transactional commit.
#   sh tests/tcalc/modules/logic/run.sh CETTA [WORK]
set -eu

bin="${1:-./cetta}"
root=$(pwd)
logic="$root/tests/tcalc/modules/logic"
rel="$logic/RelationalLogic.module"
req="$logic/RefusedLogicEq.module"
cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-logic.XXXXXX")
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

DECL='(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (mode "Good" (in)) (mode "DeepCheck" (ground)) (universal "Forall") (fuel 200))'
DECL_LOW_FUEL='(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (mode "Good" (in)) (universal "Forall") (fuel 10))'

# 1. Static check
run_prog "logic_check_ok" "(tcalc:logic-checked 25 4)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil $DECL)"

# 2. Existential shared logic variables + recursive clause freshening (3-hop path A->B->C->E)
run_prog "existential_3hop_path" "(logic-proved ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"Path\\\"(\\\"A\\\", \\\"E\\\")\"))"

run_prog "existential_path_all_witnesses" \
  "(logic-all complete (((\"z\" \"\\\"B\\\"\")) ((\"z\" \"\\\"D\\\"\")) ((\"z\" \"\\\"C\\\"\")) ((\"z\" \"\\\"E\\\"\"))))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query-all \"$rel\" \"\" LNil $DECL (\"\\\"Path\\\"(\\\"A\\\", z)\"))"

run_prog "existential_unreachable_no" "(logic-no)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"Path\\\"(\\\"D\\\", \\\"E\\\")\"))"

# 3. Moded suspension & out-of-order sibling resumption (Good(x) suspends until Path(A,x) binds x)
run_prog "suspend_in_mode_resumes_on_sibling" "(logic-proved ((\"x\" \"\\\"C\\\"\")))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"Good\\\"(x)\" \"\\\"Path\\\"(\\\"A\\\", x)\"))"

# 4. Ground mode stays suspended on partial Wrap(?x) until Fill(x) grounds inner var (backtracks past B to C!)
run_prog "suspend_ground_mode_waits_for_inner" "(logic-proved ((\"w\" \"\\\"Wrap\\\"(\\\"C\\\")\") (\"x\" \"\\\"C\\\"\")))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"DeepCheck\\\"(w)\" \"\\\"MakeWrap\\\"(x, w)\" \"\\\"Fill\\\"(x)\"))"

# 5. Honest floundering (never falsely returns yes or no when all remaining goals are suspended!)
run_prog "flounder_in_mode_no_producer" "(logic-floundered (\"\\\"Good\\\"(?0@0)\"))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"Good\\\"(x)\"))"

run_prog "flounder_ground_mode_partial_term" "(logic-floundered (\"\\\"DeepCheck\\\"(\\\"Wrap\\\"(?1@0))\"))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"DeepCheck\\\"(w)\" \"\\\"MakeWrap\\\"(x, w)\"))"

run_prog "flounder_all_honest_status" "(logic-all floundered ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query-all \"$rel\" \"\" LNil $DECL (\"\\\"Good\\\"(x)\"))"

# 6. Occurs check (negative control: x = Wrap(x) MUST fail cleanly!)
run_prog "occurs_check_rejects_cycle" "(logic-no)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"BadOccurs\\\"(z)\"))"

# 7. Miller eigenvariable scope / non-escape (positive + direct/indirect negative + nested levels 0 < 1 < 2)
run_prog "miller_forall_exists_ok" "(logic-proved ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"GoodScope\\\"\"))"

run_prog "miller_exists_forall_direct_blocked" "(logic-no)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"BadScopeDirect\\\"\"))"

run_prog "miller_exists_forall_indirect_compound_blocked" "(logic-no)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"BadScopeIndirect\\\"\"))"

run_prog "miller_const_under_forall_allowed" "(logic-proved ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"ConstUnderForall\\\"\"))"

run_prog "miller_nested_forall_exists_forall_outer_ok" "(logic-proved ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"NestedScopeGood\\\"\"))"

run_prog "miller_nested_forall_exists_forall_inner_blocked" "(logic-no)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL (\"\\\"NestedScopeBad\\\"\"))"

# 8. LEST fuel budget honesty on cyclic graph X <-> Y searching for C
run_prog "fuel_budget_returns_unknown_on_cycle" "(logic-unknown fuel)" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL_LOW_FUEL (\"\\\"Path\\\"(\\\"X\\\", \\\"C\\\")\"))"

# 9. Guarded transactional resolution (tcalc:logic-resolve + tcalc:commit-first vs immediate-once)
run_prog "resolve_proved_commits_with_witness" \
  "(result (dispatched arm1 primary ((\"x\" \"\\\"C\\\"\"))) () ((primary)))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(bind! &req (new-space))
!(bind! &out (new-space))
!(let* ((\$_a (add-atom &req (ticket)))
        (\$r (tcalc:logic-resolve speculative-commit
               ((guarded arm1
                  (obs-logic \"$rel\" \"\" LNil $DECL (\"\\\"Good\\\"(x)\" \"\\\"Path\\\"(\\\"A\\\", x)\"))
                  ((take &req (ticket)) (make &out (primary)))
                  primary)
                (otherwise fallback ((take &req (ticket)) (make &out (fallback))) fallback)))))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))"

run_prog "resolve_definite_no_fires_otherwise" \
  "(result (dispatched fallback fb ()) () ((fallback)))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(bind! &req (new-space))
!(bind! &out (new-space))
!(let* ((\$_a (add-atom &req (ticket)))
        (\$r (tcalc:logic-resolve speculative-commit
               ((guarded arm1
                  (obs-logic \"$rel\" \"\" LNil $DECL (\"\\\"BadScopeIndirect\\\"\"))
                  ((take &req (ticket)) (make &out (primary)))
                  primary)
                (otherwise fallback ((take &req (ticket)) (make &out (fallback))) fb)))))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))"

run_prog "resolve_floundered_stays_pending_no_otherwise" \
  "(result (dispatch-pending arm1 floundered) ((ticket)) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(bind! &req (new-space))
!(bind! &out (new-space))
!(let* ((\$_a (add-atom &req (ticket)))
        (\$r (tcalc:logic-resolve speculative-commit
               ((guarded arm1
                  (obs-logic \"$rel\" \"\" LNil $DECL (\"\\\"Good\\\"(x)\"))
                  ((take &req (ticket)) (make &out (primary)))
                  primary)
                (otherwise fallback ((take &req (ticket)) (make &out (fallback))) fb)))))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))"

run_prog "resolve_fuel_unknown_stays_pending_no_otherwise" \
  "(result (dispatch-pending arm1 unknown) ((ticket)) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(bind! &req (new-space))
!(bind! &out (new-space))
!(let* ((\$_a (add-atom &req (ticket)))
        (\$r (tcalc:logic-resolve speculative-commit
               ((guarded arm1
                  (obs-logic \"$rel\" \"\" LNil $DECL_LOW_FUEL (\"\\\"Path\\\"(\\\"X\\\", \\\"C\\\")\"))
                  ((take &req (ticket)) (make &out (primary)))
                  primary)
                (otherwise fallback ((take &req (ticket)) (make &out (fallback))) fb)))))
   (result \$r (collapse (get-atoms &req)) (collapse (get-atoms &out))))"

run_prog "resolve_speculative_rollback_vs_immediate_once" \
  "(result (dispatched fallback ok ()) ((fallback)) (dispatched fallback ok ()) ((tried arm1) (fallback)))" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(bind! &log1 (new-space))
!(bind! &log2 (new-space))
!(let* ((\$r1 (tcalc:logic-resolve speculative-commit
               ((guarded arm1 (obs-logic \"$rel\" \"\" LNil $DECL (\"\\\"GoodScope\\\"\")) ((make &log1 (tried arm1)) (fail)) arm1)
                (otherwise fallback ((make &log1 (fallback))) ok))))
        (\$r2 (tcalc:logic-resolve immediate-once
               ((guarded arm1 (obs-logic \"$rel\" \"\" LNil $DECL (\"\\\"GoodScope\\\"\")) ((make &log2 (tried arm1)) (fail)) arm1)
                (otherwise fallback ((make &log2 (fallback))) ok)))))
   (result \$r1 (collapse (get-atoms &log1)) \$r2 (collapse (get-atoms &log2))))"

# 10. Static refusal controls
run_prefix "refused_missing_holds" "(tcalc:logic-refused \"a logic declaration requires (holds Y)\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (mode \"Good\" (in))))"

run_prefix "refused_duplicate_mode" "(tcalc:logic-refused \"a logic declaration repeats a mode for predicate\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (holds \"Yes\") (mode \"Good\" (in)) (mode \"Good\" (out))))"

run_prefix "refused_undeclared_mode_pred" "(tcalc:logic-refused \"a mode names an undeclared predicate\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (holds \"Yes\") (mode \"NoSuch\" (in))))"

run_prefix "refused_mode_arity_mismatch" "(tcalc:logic-refused \"a mode arity does not match constructor arity\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (holds \"Yes\") (mode \"Good\" (in out))))"

run_prefix "refused_bad_mode_keyword" "(tcalc:logic-refused \"mode annotations must be in, out, ground, or any\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (holds \"Yes\") (mode \"Good\" (bogus))))"

run_prefix "refused_nonbinder_universal" "(tcalc:logic-refused \"a universal quantifier must take one binder argument\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$rel\" \"\" LNil (logic (holds \"Yes\") (universal \"Good\")))"

run_prefix "refused_equations_beside_logic" "(tcalc:logic-refused \"equations beside pure moded logic search\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-check \"$req\" \"\" LNil (logic (holds \"Yes\")))"

run_prefix "refused_empty_query" "(tcalc:logic-refused \"query must list at least one goal\"" \
"!(import! &self \"$root/lib/tcalc_gslt_logic.metta\")
!(tcalc:logic-query \"$rel\" \"\" LNil $DECL ())"

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: moded logic and suspension suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: moded logic and suspension suite ($PASS passed, 0 failed)"
