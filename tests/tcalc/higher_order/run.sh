#!/bin/sh
set -eu
test "$#" -eq 1 || test "$#" -eq 2
cetta=$1
fixtures=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B "$fixtures/check_binder_labels.py" "$cetta"
python3 -B "$fixtures/check_scoped_proofs.py" "$cetta"
python3 -B "$fixtures/check_displayed_values.py" "$cetta"
python3 -B "$fixtures/check_displayed_calls.py" "$cetta"
python3 -B "$fixtures/check_deep_nesting.py" "$cetta"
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
result=$("$cetta" --lang tcalc "$fixtures/collection_premises.tcalc")
expected='(queried equal answered)
(queried equal refused)
(queried unequal refused)
(queried unequal answered)
(answer solved (arguments a) (evidence 1))
(queried solved answered)
(queried solved refused)
(queried read-kept answered)
(queried read-kept refused)
(queried not-kept refused)
(queried not-kept answered)
(answer find-nested (arguments a) (evidence 1))
(queried find-nested answered)
(queried applied answered)
(queried applied-otherwise refused)
(queried all-small answered)
(queried all-small answered)
(queried all-small answered)
(queried all-small refused)
(answer member (arguments A) (evidence 1))
(queried member answered)
(queried member refused)
(answer joined (arguments a) (evidence 1))
(queried joined answered)
(queried joined refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p; /^(answer [a-z-]* (/p')" = "$expected"
result=$("$cetta" --lang tcalc "$fixtures/collection_proposals.tcalc")
printf '%s\n' "$result" | grep -Fxq '(queried full answered)'
# The only successor is the same set. Listing it exhausts the choices.
printf '%s\n' "$result" | grep -Fxq '(queried other refused)'
result=$("$cetta" --lang tcalc "$fixtures/collection_steps.tcalc")
expected='(queried full answered)
(queried full refused)
(fired differ refused)
(published (equal c))
(fired agree published)
(published (found a))
(fired find published)
(fired find refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p; /^(fired /p; /^(published /p')" = "$expected"
# An unknown that is found applied can be two forms of one function. The verdict says
# whether the inference tells them apart.
result=$("$cetta" --lang tcalc "$fixtures/function_forms.tcalc")
expected='(queried premise undecided)
(queried premise-applied refused)
(queried premise-long answered)
(queried compared undecided)
(queried compared-applied refused)
(queried kept-apart undecided)
(queried kept-apart-applied refused)
(queried names undecided)
(queried names-applied refused)
(queried stored undecided)
(queried stored-applied refused)
(queried member undecided)
(queried member-applied refused)
(queried every undecided)
(queried every-same undecided)
(queried every-given undecided)
(queried every-applied refused)
(queried assumed undecided)
(queried assumed-applied refused)
(queried assumed-long answered)
(queried opened undecided)
(queried sorted undecided)
(queried sorted-alone answered)
(queried claimed undecided)
(queried claimed-applied refused)
(queried body undecided)
(queried body undecided)
(queried body-applied answered)
(queried body-applied refused)
(queried missing undecided)
(queried missing-applied answered)
(queried not-short answered)
(queried not-long undecided)
(queried found-alone refused)
(published (kept (x. (@apply ("g") x))))
(fired keep published)
(published (kept-long (x. (@apply ("g") x))))
(fired keep-long published)
(fired keep-short refused)
(fired keep-open undecided)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p; /^(fired /p; /^(published /p')" = "$expected"
# A bag counts the copies of an atom, a set has it once. The same program over both.
bag='(queried there answered)
(fired take-e published)
(queried there answered)
(fired take-e published)
(queried there refused)
(fired take-e refused)
(fired put published)
(fired put published)
(fired take-e published)
(queried there answered)
(fired take-e published)
(queried there refused)
(fired put-twice published)
(fired take-e published)
(queried there answered)
(fired take-e published)
(queried there refused)
(fired put published)
(fired renew published)
(queried there answered)
(fired take-e published)
(queried there refused)
(queried there answered)
(proofs listed complete (rank 1) (count 2))
(queried listed answered)
(proofs listed complete (rank 1) (count 1))
(queried listed answered)'
set='(queried there answered)
(fired take-e published)
(queried there refused)
(fired take-e refused)
(queried there refused)
(fired take-e refused)
(fired put published)
(fired put published)
(fired take-e published)
(queried there refused)
(fired take-e refused)
(queried there refused)
(fired put-twice published)
(fired take-e published)
(queried there refused)
(fired take-e refused)
(queried there refused)
(fired put published)
(fired renew published)
(queried there answered)
(fired take-e published)
(queried there refused)
(queried there answered)
(proofs listed complete (rank 1) (count 1))
(queried listed answered)
(proofs listed complete (rank 1) (count 1))
(queried listed answered)'
copies() {
    sed -n '/^(queried /p; /^(fired /p; /^(proofs /p'
}
test "$("$cetta" --lang tcalc --profile space=multiset "$fixtures/copies.tcalc" | copies)" = "$bag"
test "$("$cetta" --lang tcalc --profile space=set "$fixtures/copies.tcalc" | copies)" = "$set"
if [ "$#" -eq 2 ]; then
    test "$("$2" space=multiset "$fixtures/copies.tcalc" | copies)" = "$bag"
    test "$("$2" space=set "$fixtures/copies.tcalc" | copies)" = "$set"
fi
# An unresolved operand may have an instance. A derivation can offer one,
# but a negative premise cannot publish on the strength of missing evidence.
# The equation of a check says what the instance is.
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
commands_say() {
    program=$1 expected=$2
    shift 2
    for engine in "" "--space-engine native"; do
        result=$("$1" --lang tcalc $engine "$fixtures/$program")
        test "$(printf '%s\n' "$result" | guard_observations)" = "$expected"
    done
    if [ "$#" -eq 2 ]; then
        result=$("$2" "$fixtures/$program")
        test "$(printf '%s\n' "$result" | guard_observations)" = "$expected"
    fi
}
expected='(published (found 5 (at 35) (to 55 a)))
(fired first published)
(fired first refused)
(published (found 5 (at 35) (to 55 a)))
(fired second published)
(published (found 5 (at 35) 55))
(fired third published)
(published (found 5 (at 35) (to 55 a)))
(fired both published)
(fired both refused)
(published (found 17 (at 119) (to 187 a)))
(fired named published)
(published (found 5 35 (at 5)))
(fired walk published)
(published (found 5 (at 35) 55))
(fired image published)
(fired image refused)
(published (edge 500 (at 35) (to 55 a)))
(fired move published)
(fired first refused)
(published (found 500 (at 35) (to 55 a)))
(fired first published)
(published (found 500 (at 35) (to 55 a)))
(fired second published)'
commands_say reads_by_argument.tcalc "$expected" "$@"
expected='(published (fact c))
(published (note a))
(fired turn published)
(queried known refused)
(queried known answered)
(queried noted answered)
(queried noted refused)
(fired want refused)
(fired drop refused)
(queried known answered)
(queried known refused)
(published (fact a))
(fired add published)
(queried known answered)
(published (note a))
(fired drop published)
(fired drop refused)
(queried known refused)
(published (fact b))
(fired keep published)
(queried known answered)
(fired pairs refused)
(published (note b))
(fired drop published)
(fired drop refused)
(published (fact d))
(fired add published)
(fired pairs refused)
(published (fact d))
(fired add published)
(published (pair d))
(fired pairs published)
(fired drop refused)
(queried known refused)
(queried known answered)'
commands_say commands_on_one_store.tcalc "$expected" "$@"
expected='(queried alone answered)
(queried below-alone refused)
(queried by-alone undecided)
(queried below-plain answered)
(queried by-plain answered)
(queried below-around answered)
(queried by-around answered)
(queried beside-alone answered)
(queried by-beside answered)
(queried here answered)
(queried direct refused)
(queried by-named undecided)
(queried after-alone undecided)
(queried after-plain answered)'
commands_say lemmas_and_absences.tcalc "$expected" "$@"
# A law whose sort is open goes at the sort of the place, and its premises are asked at this sort.
expected='(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal incomplete)
(queried equal incomplete)
(queried equal incomplete)
(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal incomplete)
(queried equal incomplete)'
commands_say sorts_of_equations.tcalc "$expected" "$@"
expected='(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal answered)
(queried equal incomplete)
(queried equal incomplete)'
commands_say sorts_below_binders.tcalc "$expected" "$@"
expected='(queried steps answered)
(queried steps refused)
(queried steps refused)
(queried steps answered)
(queried steps refused)
(queried steps answered)
(queried steps refused)
(queried steps refused)'
commands_say sorts_of_steps.tcalc "$expected" "$@"
expected='(queried goes answered)
(queried goes answered)
(queried goes refused)
(queried goes answered)
(queried goes answered)
(queried goes answered)
(queried goes refused)
(queried goes answered)
(queried goes answered)
(queried goes refused)
(queried goes answered)
(queried goes refused)
(queried goes answered)
(queried goes refused)'
commands_say sorts_of_premises.tcalc "$expected" "$@"
expected='(queried equal answered)
(queried equal answered)
(queried equal incomplete)
(queried equal incomplete)
(queried equal incomplete)'
commands_say answers_below_binders.tcalc "$expected" "$@"
outcomes() {
    sed -n '/^(outcome /p; s/^(explored .*\((finished [a-z]*)\).*/\1/p'
}
atoms='(outcome ("pair" ("T") ("U") ("a") ("c")) ("same" ("T")))
(finished true)'
test "$("$cetta" --lang tcalc "$fixtures/sorts_of_atoms.tcalc" | outcomes)" = "$atoms"
places='(outcome ("box" ("pair" ("T") ("U") ("tag" ("T")) ("tag" ("U")))) ("box" ("x")))
(finished true)'
test "$("$cetta" --lang tcalc "$fixtures/sorts_of_places.tcalc" | outcomes)" = "$places"
test "$("$cetta" --lang tcalc "$fixtures/sorts_unknown.tcalc" | outcomes)" = '(finished false)'
if [ "$#" -eq 2 ]; then
    test "$("$2" "$fixtures/sorts_of_atoms.tcalc" | outcomes)" = "$atoms"
    test "$("$2" "$fixtures/sorts_of_places.tcalc" | outcomes)" = "$places"
    test "$("$2" "$fixtures/sorts_unknown.tcalc" | outcomes)" = '(finished false)'
fi
result=$("$cetta" --lang tcalc --space-engine native "$fixtures/borrowed_read.tcalc")
expected='(answer seeds (arguments A) (evidence 1))
(answer seeds (arguments B) (evidence 2))
(evidence 1 read-seed (parents))
(evidence 2 read-seed (parents))
(queried seeds answered)'
test "$(printf '%s\n' "$result" | sed -n 1,5p)" = "$expected"
expected='(queried seeds answered)
(proofs seeds complete (rank 1) (count 2))
(queried seeds answered)
(queried missing refused)
(queried missing answered)
(proofs stored-members complete (rank 1) (count 2))
(queried stored-members answered)
(queried picked answered)
(queried picked answered)
(queried escape refused)
(queried escape refused)'
test "$(printf '%s\n' "$result" | sed -n '/^(queried /p; /^(proofs /p')" = "$expected"
printf '%s\n' "$result" | grep -Fxq '(evidence 2 read-pool (parents) (member-read 1 1 (Many A A) A))'
answers='(answer picked (arguments (x. (y. x))) (evidence 2))
(answer picked (arguments (x. (y. y))) (evidence 2))'
test "$(printf '%s\n' "$result" | sed -n '/^(answer picked /p')" = "$answers"
if [ "$#" -eq 2 ]; then
    test "$result" = "$("$2" "$fixtures/borrowed_read.tcalc")"
fi
python3 -B "$fixtures/../check_scope_replay.py" "$@"
printf '%s\n' 'Higher-order matching, scoped returns and proof refusal passed.'
