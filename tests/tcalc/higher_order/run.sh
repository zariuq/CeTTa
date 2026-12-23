#!/bin/sh
set -eu
test "$#" -eq 1 || test "$#" -eq 2
cetta=$1
fixtures=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B "$fixtures/check_binder_labels.py" "$cetta"
python3 -B "$fixtures/check_scoped_proofs.py" "$cetta"
python3 -B "$fixtures/check_displayed_values.py" "$cetta"
python3 -B "$fixtures/check_displayed_calls.py" "$cetta"
for source in binders integers undecided growth; do
    case $source in
        binders) outcome='(outcome (Answer (pair Right Left)) (Compare (x. x) (y. Constant)) (Copied (y. y)) (Function double) Identical Normalized)' ;;
        integers) outcome='(outcome (Answer (Pair -9223372036854775809 99999999999999999999) 9223372036854775808) (Scope (x. (Compare x (-2 0)))) (Scope (x. (Pair x (-1 (-2 1))))) (Scope (x. (Same x))))' ;;
        undecided | growth) outcome='' ;;
    esac
    for store in default native; do
        if [ "$store" = native ]; then
            result=$("$cetta" --lang tcalc --space-engine native "$fixtures/$source.tcalc")
        else
            result=$("$cetta" --lang tcalc "$fixtures/$source.tcalc")
        fi
        test "$(printf '%s\n' "$result" | sed -n '/^(outcome /p')" = "$outcome"
        printf '%s\n' "$result" | grep -q '(solver scoped-pattern)'
        if [ -z "$outcome" ]; then
            printf '%s\n' "$result" | grep -q '(finished false)'
        else
            printf '%s\n' "$result" | grep -q '(finished true)'
        fi
    done
done
result=$(timeout 20 "$cetta" --lang tcalc "$fixtures/assumptions.tcalc")
printf '%s\n' "$result" | grep -Fxq '(queried j incomplete)'
status=0
result=$("$cetta" --lang tcalc "$fixtures/oversized-count.tcalc" 2>&1) || status=$?
test "$status" -eq 2
printf '%s\n' "$result" | grep -Fq 'an occurrence count must fit a signed 64-bit integer'
result=$("$cetta" --lang tcalc "$fixtures/integer-replies.tcalc")
expected='(answer expose (arguments -9223372036854775809) (evidence 2))
(evidence 1 literal (parents))
(evidence 2 under (parents 1))
(queried expose answered)
(queried expose refused)
(queried expose refused)'
test "$result" = "$expected"
result=$("$cetta" --lang tcalc "$fixtures/apartness.tcalc")
expected='(queried apart answered)
(queried apart refused)
(queried other undecided)
(queried scoped answered)
(queried other answered)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
printf '%s\n' "$result" | grep -q '(instance 1 ("v" B))'
result=$("$cetta" --lang tcalc "$fixtures/premises.tcalc")
printf '%s\n' "$result" | grep -Fxq '(answer reverse (arguments (x. (y. (Pair y x)))) (evidence 2))'
printf '%s\n' "$result" | grep -Fxq '(evidence 2 scoped (parents 1))'
printf '%s\n' "$result" | grep -Fxq '(evidence 1 assumption (parents))'
printf '%s\n' "$result" | grep -Fxq '(queried leak refused)'
printf '%s\n' "$result" | grep -Fxq '(queried hidden refused)'
printf '%s\n' "$result" | grep -Fxq '(answer opened (arguments (Pair Value Constant)) (evidence 1))'
printf '%s\n' "$result" | grep -Fxq '(answer sibling (arguments (Pair (x. (Pair x Left)) (y. (Pair y Right)))) (evidence 3))'
printf '%s\n' "$result" | grep -Fxq '(queried sibling-leak refused)'
test "$(printf '%s\n' "$result" | grep -c '^(answer ')" -eq 4

result=$("$cetta" --lang tcalc "$fixtures/admission.tcalc")
expected='(fired submit refused)
(queried visible refused)
(fired submit published)
(queried visible answered)
(fired submit refused)'
test "$(printf '%s\n' "$result" | grep -E '^\((fired|queried) ')" = "$expected"
test "$(printf '%s\n' "$result" | grep -Fxc '(published (Result Key (y. y)))')" -eq 1
result=$("$cetta" --lang tcalc "$fixtures/absence.tcalc")
expected='(queried finish answered)
(queried finish refused)
(queried shadowed refused)
(queried cleared answered)
(queried needs-completion incomplete)
(queried circular undecided)
(queried different-fields answered)
(queried excludes answered)
(queried excludes refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
printf '%s\n' "$result" | grep -Fxq '(answer finish (arguments (a. a)) (evidence 1))'
printf '%s\n' "$result" | grep -q '(absent 0 reduce (arguments @0) (context))'
result=$("$cetta" --lang tcalc "$fixtures/returns.tcalc")
expected='(queried compare answered)
(queried compare refused)
(queried compound answered)
(queried compound refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
printf '%s\n' "$result" | grep -Fxq '(answer compound (arguments (x. (y. (Pair y x)))) (evidence 2))'
result=$("$cetta" --lang tcalc "$fixtures/readiness.tcalc")
expected='(queried redex-first answered)
(queried result-first answered)
(queried result-first refused)
(queried nested answered)
(queried clash refused)
(queried pending undecided)
(queried captures refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
result=$("$cetta" --lang tcalc "$fixtures/each.tcalc")
expected='(queried visit answered)
(queried visit refused)
(queried visit-spine answered)
(queried visit-spine refused)
(queried visit-set answered)
(queried visit-context answered)
(queried repeated-read answered)
(queried read-class answered)
(queried read-class answered)
(queried read-class refused)
(queried read-class refused)
(queried read-under answered)
(queried read-unbound undecided)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
printf '%s\n' "$result" | grep -Fxq '(answer visit (arguments Outside) (evidence 3))'
printf '%s\n' "$result" | grep -Fxq '(evidence 3 each-member (parents 1 2 1))'
printf '%s\n' "$result" | grep -Eq '^\(evidence 3 each-set \(parents [12] [12]\)\)$'
test "$(printf '%s\n' "$result" | grep -c '^(evidence [0-9][0-9]* select-repeated ')" -eq 4
printf '%s\n' "$result" | grep -Fxq '(evidence 3 select-repeated (parents) (member-read 0 1 (Many A A) A) (member-read 1 0 (Many A A) A))'
test "$(printf '%s\n' "$result" | grep -c '^(evidence [0-9][0-9]* select-class ')" -eq 2
printf '%s\n' "$result" | grep -Fxq '(answer read-under (arguments (z. (Pair z A))) (evidence 1))'
printf '%s\n' "$result" | grep -Fxq '(answer read-class (arguments (x. x)) (evidence 1))'
# An unresolved operand may have an instance. A derivation can offer one,
# but a negative premise cannot publish on the strength of missing evidence.
expected='(queried possible undecided)
(queried possible answered)
(queried missing undecided)
(fired submit undecided)
(queried seen refused)
(queried missing undecided)
(fired submit undecided)
(queried possible answered)
(queried missing refused)
(fired submit refused)
(queried missing answered)
(published (Result Other))
(fired submit published)
(queried seen answered)'
guard_observations() {
    sed -n '/^(queried /p; /^(fired /p; /^(published /p'
}
result=$("$cetta" --lang tcalc --space-engine native "$fixtures/guard_scope.tcalc")
test "$(printf '%s\n' "$result" | guard_observations)" = "$expected"
if [ "$#" -eq 2 ]; then
    result=$("$2" "$fixtures/guard_scope.tcalc")
    test "$(printf '%s\n' "$result" | guard_observations)" = "$expected"
fi
result=$("$cetta" --lang tcalc --space-engine native "$fixtures/borrowed_read.tcalc")
expected='(queried seeds answered)
(queried missing refused)
(queried missing answered)
(queried stored-members answered)
(queried picked answered)
(queried picked answered)
(queried escape refused)
(queried escape refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p')" = "$expected"
test "$(printf '%s\n' "$result" | grep -c '^(answer seeds ')" -eq 2
test "$(printf '%s\n' "$result" | grep -c '^(evidence [0-9][0-9]* read-seed ')" -eq 3
printf '%s\n' "$result" | grep -Fxq '(evidence 2 read-pool (parents) (member-read 1 1 (Many A A) A))'
answers='(answer picked (arguments (x. (y. x))) (evidence 2))
(answer picked (arguments (x. (y. y))) (evidence 2))'
test "$(printf '%s\n' "$result" | sed -n '/^(answer picked /p')" = "$answers"
if [ "$#" -eq 2 ]; then
    test "$result" = "$("$2" "$fixtures/borrowed_read.tcalc")"
fi
python3 -B "$fixtures/../check_scope_replay.py" "$@"
printf '%s\n' 'Higher-order matching, scoped returns and proof refusal passed.'
