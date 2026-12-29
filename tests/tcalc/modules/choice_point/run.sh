#!/bin/sh
# Permanent CeTTa regression suite for consent-gated Choice-Point runtime
# discriminators over two incomparable authorized options competing for one
# visit slot, plus expressly authorized tie policies (rotation, fair lottery,
# urgency-with-consent) and strict diagnostic / rollback negative controls.
#
#   sh tests/tcalc/modules/choice_point/run.sh CETTA [WORK]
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

cleanup=0
if [ $# -ge 2 ]; then
    work=$2
    mkdir -p "$work"
else
    work=$(mktemp -d "$root/runtime/tcalc-choice-point.XXXXXX")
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

# ==============================================================================
# 1. Incomparable Authorized Options & Joint-Ideal Non-Attainability
# ==============================================================================

# 1a. Two willing, consenting people (Ari and Bea) and one afternoon slot:
#     their outcome sets {ari} and {bea} are incomparable under powerset.
#     Bare point selection (argmax) MUST be checked, leaving the slot intact
#     and the visit log empty.
run_prog "cp_incomparable_bare_argmax_invalid_retains_slot" \
  "(result (tcalc:resolve-invalid \"point selection requires a totally ordered valuation\" (Pt powerset argmax)) ((slot afternoon)) ())" \
"!(import! &self \"$resolve_lib\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$r (tcalc:resolve (profile (valuation powerset) (resolver argmax) (effects speculative-commit))
               ((cand visit-ari (verdict (observed yes)) (Set (ari))
                  ((read &consent (consent ari yes)) (take &slot (slot afternoon)) (make &log (visited ari)))
                  ari)
                (cand visit-bea (verdict (observed yes)) (Set (bea))
                  ((read &consent (consent bea yes)) (take &slot (slot afternoon)) (make &log (visited bea)))
                  bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# 1b. Pure powerset collect-join returns both warranted options as the joint
#     ideal {ari, bea} without spending the slot; attaching a live slot-taking
#     plan to collect-join MUST be checked so the unattainable joint ideal
#     cannot silently execute on a single slot.
run_prog "cp_joint_ideal_pure_frontier_and_invalid_effect" \
  "(result (resolved-join (Set (ari bea)) (visit-ari visit-bea)) (tcalc:resolve-invalid \"non-empty effect plan conflicts with a pure or lifted-aggregator resolver\" (Pt visit-ari collect-join speculative-commit)) ((slot afternoon)) ())" \
"!(import! &self \"$resolve_lib\")
!(bind! &slot (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$menu (tcalc:resolve (profile (valuation powerset) (resolver collect-join) (effects pure))
                  ((cand visit-ari (verdict (observed yes)) (Set (ari)) () ari)
                   (cand visit-bea (verdict (observed yes)) (Set (bea)) () bea))))
        (\$bad  (tcalc:resolve (profile (valuation powerset) (resolver collect-join) (effects speculative-commit))
                  ((cand visit-ari (verdict (observed yes)) (Set (ari))
                     ((take &slot (slot afternoon)) (make &log (visited ari))) ari)
                   (cand visit-bea (verdict (observed yes)) (Set (bea))
                     ((take &slot (slot afternoon)) (make &log (visited bea))) bea)))))
   (result \$menu \$bad (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# ==============================================================================
# 2-5. Live Transactional Tie Policies, Rollback, Conservation & ABA (PeTTa)
# ==============================================================================
if [ "$is_he" -eq 0 ]; then

# ==============================================================================
# 2. Expressly Authorized Tie Policy: Agreed Rotation (Symmetric + Negative)
# ==============================================================================

# 2a. Both Ari and Bea consent; an expressly authorized rotation token names
#     Ari next. Ari is visited, the single slot is consumed, and Bea is not.
run_prog "cp_authorized_rotation_ari_next" \
  "(result (resolved visit-ari ari (Adjusted 1 raw 1 offset 0) ()) () ((visited ari (policy agreed-rotation))))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &policy (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$_p (add-atom &policy (tie-policy agreed-rotation (next ari))))
        (\$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
               ((cand visit-ari (verdict (observed yes)) (Score 1)
                  ((read &consent (consent ari yes))
                   (read &policy (tie-policy agreed-rotation (next ari)))
                   (take &slot (slot afternoon))
                   (make &log (visited ari (policy agreed-rotation))))
                  ari)
                (cand visit-bea (verdict (observed yes)) (Score 1)
                  ((read &consent (consent bea yes))
                   (read &policy (tie-policy agreed-rotation (next bea)))
                   (take &slot (slot afternoon))
                   (make &log (visited bea (policy agreed-rotation))))
                  bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# 2b. Exact same candidate order (visit-ari listed FIRST!), but the expressly
#     authorized rotation token now names Bea next. Ari's attempt fails the
#     policy check and rolls back cleanly; Bea is visited and consumes the slot.
run_prog "cp_authorized_rotation_bea_next_beats_list_order" \
  "(result (resolved visit-bea bea (Adjusted 1 raw 1 offset 0) ()) () ((visited bea (policy agreed-rotation))))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &policy (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$_p (add-atom &policy (tie-policy agreed-rotation (next bea))))
        (\$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
               ((cand visit-ari (verdict (observed yes)) (Score 1)
                  ((make &log (tentative ari))
                   (read &consent (consent ari yes))
                   (read &policy (tie-policy agreed-rotation (next ari)))
                   (take &slot (slot afternoon))
                   (make &log (visited ari (policy agreed-rotation))))
                  ari)
                (cand visit-bea (verdict (observed yes)) (Score 1)
                  ((read &consent (consent bea yes))
                   (read &policy (tie-policy agreed-rotation (next bea)))
                   (take &slot (slot afternoon))
                   (make &log (visited bea (policy agreed-rotation))))
                  bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# 2c. Negative control: both Ari and Bea consent, but NO authorized tie-policy
#     token exists in &policy. Both arms roll back cleanly, the slot stays
#     intact, and the log stays empty (never silently collapses to first-listed).
run_prog "cp_missing_tie_policy_blocks_both_retains_slot" \
  "(result (resolve-commit-failed visit-bea) ((slot afternoon)) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &policy (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
               ((cand visit-ari (verdict (observed yes)) (Score 1)
                  ((read &consent (consent ari yes))
                   (read &policy (tie-policy agreed-rotation (next ari)))
                   (take &slot (slot afternoon))
                   (make &log (visited ari (policy agreed-rotation))))
                  ari)
                (cand visit-bea (verdict (observed yes)) (Score 1)
                  ((read &consent (consent bea yes))
                   (read &policy (tie-policy agreed-rotation (next bea)))
                   (take &slot (slot afternoon))
                   (make &log (visited bea (policy agreed-rotation))))
                  bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# ==============================================================================
# 3. Expressly Authorized Tie Policy: Fair 50/50 Lottery (Stochastic Sampling)
# ==============================================================================

# 3a. Bare argmax on equal-weight stochastic options is invalid; an expressly
#     authorized 50/50 lottery via deterministic Gillespie (sample SEED) selects
#     Ari on seed 2 and Bea on seed 1, consuming each afternoon slot once.
run_prog "cp_authorized_fair_lottery_rejects_argmax_and_samples_both" \
  "(result (tcalc:resolve-invalid \"weighted sum on stochastic measure is not point-selectable; use distribution, (sample SEED), or explicit map-mode\" (Pt stochastic argmax)) (resolved-sample visit-ari ari (Prob 0.5) ()) () ((visited ari (policy agreed-lottery))) (resolved-sample visit-bea bea (Prob 0.5) ()) () ((visited bea (policy agreed-lottery))))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot1 (new-space))
!(bind! &slot2 (new-space))
!(bind! &consent (new-space))
!(bind! &policy (new-space))
!(bind! &log1 (new-space))
!(bind! &log2 (new-space))
!(let* ((\$_s1 (add-atom &slot1 (slot afternoon)))
        (\$_s2 (add-atom &slot2 (slot afternoon)))
        (\$_a  (add-atom &consent (consent ari yes)))
        (\$_b  (add-atom &consent (consent bea yes)))
        (\$_p  (add-atom &policy (tie-policy agreed-lottery)))
        (\$ref (tcalc:resolve-check (profile (valuation stochastic) (resolver argmax))))
        (\$r1  (tcalc:resolve (profile (valuation stochastic) (resolver (sample 2)) (effects speculative-commit))
                 ((cand visit-ari (verdict (observed yes)) (Weight 1.0)
                    ((read &consent (consent ari yes))
                     (read &policy (tie-policy agreed-lottery))
                     (take &slot1 (slot afternoon))
                     (make &log1 (visited ari (policy agreed-lottery))))
                    ari)
                  (cand visit-bea (verdict (observed yes)) (Weight 1.0)
                    ((read &consent (consent bea yes))
                     (read &policy (tie-policy agreed-lottery))
                     (take &slot1 (slot afternoon))
                     (make &log1 (visited bea (policy agreed-lottery))))
                    bea))))
        (\$r2  (tcalc:resolve (profile (valuation stochastic) (resolver (sample 1)) (effects speculative-commit))
                 ((cand visit-ari (verdict (observed yes)) (Weight 1.0)
                    ((read &consent (consent ari yes))
                     (read &policy (tie-policy agreed-lottery))
                     (take &slot2 (slot afternoon))
                     (make &log2 (visited ari (policy agreed-lottery))))
                    ari)
                  (cand visit-bea (verdict (observed yes)) (Weight 1.0)
                    ((read &consent (consent bea yes))
                     (read &policy (tie-policy agreed-lottery))
                     (take &slot2 (slot afternoon))
                     (make &log2 (visited bea (policy agreed-lottery))))
                    bea)))))
   (result \$ref \$r1 (collapse (get-atoms &slot1)) (collapse (get-atoms &log1))
                \$r2 (collapse (get-atoms &slot2)) (collapse (get-atoms &log2))))"

# 3b. Negative control: same equal-weight lottery sampler WITHOUT an authorized
#     (tie-policy agreed-lottery) token in &policy MUST roll back and keep the
#     slot intact (unilateral randomization cannot substitute for an agreed rule).
run_prog "cp_unauthorized_lottery_blocked_retains_slot" \
  "(result (resolve-commit-failed visit-ari) ((slot afternoon)) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &policy (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$r  (tcalc:resolve (profile (valuation stochastic) (resolver (sample 2)) (effects speculative-commit))
                ((cand visit-ari (verdict (observed yes)) (Weight 1.0)
                   ((make &log (tentative lottery-ari))
                    (read &consent (consent ari yes))
                    (read &policy (tie-policy agreed-lottery))
                    (take &slot (slot afternoon))
                    (make &log (visited ari (policy agreed-lottery))))
                   ari)
                 (cand visit-bea (verdict (observed yes)) (Weight 1.0)
                   ((make &log (tentative lottery-bea))
                    (read &consent (consent bea yes))
                    (read &policy (tie-policy agreed-lottery))
                    (take &slot (slot afternoon))
                    (make &log (visited bea (policy agreed-lottery))))
                   bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# ==============================================================================
# 4. Present Urgency With Consent vs. Unconsented Urgency Rollback
# ==============================================================================

# 4a. Present urgency (score 10 vs 5) settles the tie in favor of consenting Bea,
#     consuming the single slot and recording urgency as the declared ground.
run_prog "cp_urgency_with_consent_selects_bea" \
  "(result (resolved visit-bea bea (Adjusted 10 raw 10 offset 0) ()) () ((visited bea (reason urgency))))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$r (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
               ((cand visit-ari (verdict (observed yes)) (Score 5)
                  ((read &consent (consent ari yes))
                   (take &slot (slot afternoon))
                   (make &log (visited ari (reason baseline))))
                  ari)
                (cand visit-bea (verdict (observed yes)) (Score 10)
                  ((read &consent (consent bea yes))
                   (take &slot (slot afternoon))
                   (make &log (visited bea (reason urgency))))
                  bea)))))
   (result \$r (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# 4b. Critical negative control: Bea has urgent need (score 10), but Bea
#     DECLINED (consent bea no) and we only have (predicted bea yes).
#     Urgency CANNOT override lack of consent: speculative-commit rolls back
#     Bea's tentative write cleanly and serves consenting Ari instead.
#     Under immediate-once, the unconsented tentative write leaks!
run_prog "cp_unconsented_urgency_rolls_back_speculative_vs_immediate_leak" \
  "(result (resolved visit-ari ari (Adjusted 5 raw 5 offset 0) ()) () ((visited ari (reason baseline))) (resolved visit-ari ari (Adjusted 5 raw 5 offset 0) ()) () ((tentative bea) (visited ari (reason baseline))))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot1 (new-space))
!(bind! &slot2 (new-space))
!(bind! &consent (new-space))
!(bind! &log1 (new-space))
!(bind! &log2 (new-space))
!(let* ((\$_s1 (add-atom &slot1 (slot afternoon)))
        (\$_s2 (add-atom &slot2 (slot afternoon)))
        (\$_a  (add-atom &consent (consent ari yes)))
        (\$_bn (add-atom &consent (consent bea no)))
        (\$_bp (add-atom &consent (predicted bea yes)))
        (\$rSpec (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
                   ((cand visit-ari (verdict (observed yes)) (Score 5)
                      ((read &consent (consent ari yes))
                       (take &slot1 (slot afternoon))
                       (make &log1 (visited ari (reason baseline))))
                      ari)
                    (cand visit-bea (verdict (observed yes)) (Score 10)
                      ((make &log1 (tentative bea))
                       (read &consent (consent bea yes))
                       (take &slot1 (slot afternoon))
                       (make &log1 (visited bea (reason urgency))))
                      bea))))
        (\$rImm  (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects immediate-once) (on-commit-fail retry-next))
                   ((cand visit-ari (verdict (observed yes)) (Score 5)
                      ((read &consent (consent ari yes))
                       (take &slot2 (slot afternoon))
                       (make &log2 (visited ari (reason baseline))))
                      ari)
                    (cand visit-bea (verdict (observed yes)) (Score 10)
                      ((make &log2 (tentative bea))
                       (read &consent (consent bea yes))
                       (take &slot2 (slot afternoon))
                       (make &log2 (visited bea (reason urgency))))
                      bea)))))
   (result \$rSpec (collapse (get-atoms &slot1)) (collapse (get-atoms &log1))
           \$rImm  (collapse (get-atoms &slot2)) (collapse (get-atoms &log2))))"

# ==============================================================================
# 5. Linear Single-Slot Conservation & Consent Five-Case Boundary
# ==============================================================================

# 5a. Linear slot conservation: once Ari's authorized visit consumes
#     (slot afternoon), a subsequent authorized visit to Bea on the SAME slot
#     space MUST fail cleanly without double-spending the slot or modifying &log.
run_prog "cp_linear_slot_cannot_double_spend" \
  "(result (resolved visit-ari ari (Adjusted 1 raw 1 offset 0) ()) (resolve-commit-failed visit-bea) () ((visited ari)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_a (add-atom &consent (consent ari yes)))
        (\$_b (add-atom &consent (consent bea yes)))
        (\$r1 (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit))
                ((cand visit-ari (verdict (observed yes)) (Score 1)
                   ((read &consent (consent ari yes))
                    (take &slot (slot afternoon))
                    (make &log (visited ari)))
                   ari))))
        (\$r2 (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit))
                ((cand visit-bea (verdict (observed yes)) (Score 1)
                   ((read &consent (consent bea yes))
                    (take &slot (slot afternoon))
                    (make &log (visited bea)))
                   bea)))))
   (result \$r1 \$r2 (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

# 5b. Consent-boundary five-case discriminator via tcalc:dispatch-resolve:
#     (1) actual Ari grant consumes slot; (2) Ari decline records acknowledgment
#     and keeps slot; (3) silence stays dispatch-pending unknown with no effects;
#     (4) Bea's grant cannot authorize Ari's visit; (5) predicted Ari grant
#     cannot authorize Ari's visit.
run_prog "cp_five_case_consent_boundary_dispatch" \
  "(result (dispatched visit-ari visited-ari) () ((visited ari)) (dispatched ack-decline-ari acknowledged-ari) ((slot afternoon)) ((acknowledged-decline ari)) (dispatch-pending await-ari unknown) ((slot afternoon)) () (dispatch-exhausted visit-ari) ((slot afternoon)) () (dispatch-exhausted visit-ari) ((slot afternoon)) ())" \
"!(import! &self \"$root/lib/tcalc_gslt_dispatch.metta\")
!(bind! &s1 (new-space)) !(bind! &c1 (new-space)) !(bind! &l1 (new-space))
!(bind! &s2 (new-space)) !(bind! &c2 (new-space)) !(bind! &l2 (new-space))
!(bind! &s3 (new-space)) !(bind! &l3 (new-space))
!(bind! &s4 (new-space)) !(bind! &c4 (new-space)) !(bind! &l4 (new-space))
!(bind! &s5 (new-space)) !(bind! &c5 (new-space)) !(bind! &l5 (new-space))
!(let* ((\$_1s (add-atom &s1 (slot afternoon))) (\$_1c (add-atom &c1 (consent ari yes)))
        (\$_2s (add-atom &s2 (slot afternoon))) (\$_2c (add-atom &c2 (consent ari no)))
        (\$_3s (add-atom &s3 (slot afternoon)))
        (\$_4s (add-atom &s4 (slot afternoon))) (\$_4c (add-atom &c4 (consent bea yes)))
        (\$_5s (add-atom &s5 (slot afternoon))) (\$_5c (add-atom &c5 (predicted ari yes)))
        (\$r1 (tcalc:dispatch-resolve speculative-commit
                ((guarded visit-ari (verdict (observed yes))
                   ((read &c1 (consent ari yes)) (take &s1 (slot afternoon)) (make &l1 (visited ari)))
                   visited-ari))))
        (\$r2 (tcalc:dispatch-resolve speculative-commit
                ((guarded visit-ari (verdict (observed yes))
                   ((read &c2 (consent ari yes)) (take &s2 (slot afternoon)) (make &l2 (visited ari)))
                   visited-ari)
                 (guarded ack-decline-ari (verdict (observed yes))
                   ((read &c2 (consent ari no)) (make &l2 (acknowledged-decline ari)))
                   acknowledged-ari))))
        (\$r3 (tcalc:dispatch-resolve speculative-commit
                ((guarded await-ari (verdict (observed unknown))
                   ((take &s3 (slot afternoon)) (make &l3 (visited ari)))
                   visited-ari)
                 (otherwise fallback ((make &l3 (fallback))) fallback))))
        (\$r4 (tcalc:dispatch-resolve speculative-commit
                ((guarded visit-ari (verdict (observed yes))
                   ((read &c4 (consent ari yes)) (take &s4 (slot afternoon)) (make &l4 (visited ari)))
                   visited-ari))))
        (\$r5 (tcalc:dispatch-resolve speculative-commit
                ((guarded visit-ari (verdict (observed yes))
                   ((read &c5 (consent ari yes)) (take &s5 (slot afternoon)) (make &l5 (visited ari)))
                   visited-ari)))))
   (result \$r1 (collapse (get-atoms &s1)) (collapse (get-atoms &l1))
           \$r2 (collapse (get-atoms &s2)) (collapse (get-atoms &l2))
           \$r3 (collapse (get-atoms &s3)) (collapse (get-atoms &l3))
           \$r4 (collapse (get-atoms &s4)) (collapse (get-atoms &l4))
           \$r5 (collapse (get-atoms &s5)) (collapse (get-atoms &l5))))"

# 5c. Isolation changes the SELECTED ANSWER as well as the world:
#     Arm 1 (Score 10) writes a speculative draft (draft-ok bea) to &cache before
#     failing Ari/Bea consent; Arm 2 (Score 5) triggers on (draft-ok bea) and
#     returns bea-via-leak; Arm 3 (Score 1) checks real (consent ari yes) and
#     returns ari-clean. Under speculative-commit, rollback makes Arm 2 fail so
#     Arm 3 wins (answer ari-clean, clean cache/log); under immediate-once, the
#     leaked draft makes Arm 2 win (answer bea-via-leak, polluted cache/log)!
run_prog "cp_isolation_changes_selected_answer_and_world" \
  "(result (resolved visit-ari ari-clean (Adjusted 1 raw 1 offset 0) ()) () () ((visited ari-clean)) (resolved visit-bea-cached bea-via-leak (Adjusted 5 raw 5 offset 0) ()) () ((draft-ok bea)) ((visited bea-via-leak)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &s1 (new-space)) !(bind! &k1 (new-space)) !(bind! &l1 (new-space))
!(bind! &s2 (new-space)) !(bind! &k2 (new-space)) !(bind! &l2 (new-space))
!(bind! &consent (new-space))
!(let* ((\$_s1 (add-atom &s1 (slot afternoon)))
        (\$_s2 (add-atom &s2 (slot afternoon)))
        (\$_a  (add-atom &consent (consent ari yes)))
        (\$_bn (add-atom &consent (consent bea no)))
        (\$rSpec (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit) (on-commit-fail retry-next))
                   ((cand try-bea-urgent (verdict (observed yes)) (Score 10)
                      ((make &k1 (draft-ok bea))
                       (read &consent (consent bea yes))
                       (take &s1 (slot afternoon))
                       (make &l1 (visited bea-urgent)))
                      bea-urgent)
                    (cand visit-bea-cached (verdict (observed yes)) (Score 5)
                      ((read &k1 (draft-ok bea))
                       (take &s1 (slot afternoon))
                       (make &l1 (visited bea-via-leak)))
                      bea-via-leak)
                    (cand visit-ari (verdict (observed yes)) (Score 1)
                      ((read &consent (consent ari yes))
                       (take &s1 (slot afternoon))
                       (make &l1 (visited ari-clean)))
                      ari-clean))))
        (\$rImm  (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects immediate-once) (on-commit-fail retry-next))
                   ((cand try-bea-urgent (verdict (observed yes)) (Score 10)
                      ((make &k2 (draft-ok bea))
                       (read &consent (consent bea yes))
                       (take &s2 (slot afternoon))
                       (make &l2 (visited bea-urgent)))
                      bea-urgent)
                    (cand visit-bea-cached (verdict (observed yes)) (Score 5)
                      ((read &k2 (draft-ok bea))
                       (take &s2 (slot afternoon))
                       (make &l2 (visited bea-via-leak)))
                      bea-via-leak)
                    (cand visit-ari (verdict (observed yes)) (Score 1)
                      ((read &consent (consent ari yes))
                       (take &s2 (slot afternoon))
                       (make &l2 (visited ari-clean)))
                      ari-clean)))))
   (result \$rSpec (collapse (get-atoms &s1)) (collapse (get-atoms &k1)) (collapse (get-atoms &l1))
           \$rImm  (collapse (get-atoms &s2)) (collapse (get-atoms &k2)) (collapse (get-atoms &l2))))"

# 5d. Old grant -> withdrawal -> new grant (ABA staleness with explicit grant ID):
#     Proposal captured against grant g1 remains stale after g1 is withdrawn and
#     a fresh grant g2 is issued for the same recipient; firing the old g1 proposal
#     rejects and retains the slot, while a fresh proposal on g2 commits.
run_prog "cp_aba_grant_withdrawal_regrant_stale_proposal" \
  "(result () ((slot afternoon)) ((tf:fired ((grant-live g2)))) (resolved visit-ari-g2 (visited-under g2) (Adjusted 1 raw 1 offset 0) ()) () ((visited ari g2)))" \
"!(import! &self \"$root/lib/tcalc_gslt_resolve.metta\")
!(bind! &slot (new-space))
!(bind! &consent (new-space))
!(bind! &log (new-space))
!(let* ((\$_s (add-atom &slot (slot afternoon)))
        (\$_g1 (add-atom &consent (consent ari yes g1)))
        (\$old-cands (tf:propose &consent ((read (consent ari yes \$gid))) (grant-live \$gid)))
        (\$_withdraw (remove-atom &consent (consent ari yes g1)))
        (\$_g2 (add-atom &consent (consent ari yes g2)))
        (\$stale-fire
          (let (tf:cand ((\$u \$w \$atom))) (superpose \$old-cands)
            (collapse (tf:fire &consent ((\$u \$w \$atom)) (grant-live g1)))))
        (\$slot-after-stale (collapse (get-atoms &slot)))
        (\$new-cands (tf:propose &consent ((read (consent ari yes \$gid2))) (grant-live \$gid2)))
        (\$fresh-fire
          (let (tf:cand ((\$u2 \$w2 \$atom2))) (superpose \$new-cands)
            (collapse (tf:fire &consent ((\$u2 \$w2 \$atom2)) (grant-live g2)))))
        (\$commit-g2
          (tcalc:resolve (profile (valuation tropical-max) (resolver argmax) (effects speculative-commit))
            ((cand visit-ari-g2 (verdict (observed yes)) (Score 1)
               ((read &consent (consent ari yes g2))
                (take &slot (slot afternoon))
                (make &log (visited ari g2)))
               (visited-under g2))))))
   (result \$stale-fire \$slot-after-stale \$fresh-fire \$commit-g2
           (collapse (get-atoms &slot)) (collapse (get-atoms &log))))"

fi

if [ "$FAIL" -ne 0 ]; then
    echo "FAIL: choice-point regression suite ($PASS passed, $FAIL failed)"
    exit 1
fi
echo "PASS: choice-point regression suite ($PASS passed, 0 failed)"
