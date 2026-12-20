#!/bin/sh
# shortcuts_comparison.sh - the comparison of tcalc's shortcuts with the full
# computation (checked execution, entry tcalc.shortcuts) fails when it must, and
# counts what it compares.
#
#   sh tests/tcalc/shortcuts_comparison.sh CORE MUTANT FIXTURE ...
#
# CORE is the standalone runner as built; MUTANT the same runner built with
# CETTA_MUTATION_TCALC_DERIVED_SUCCESSOR, whose first successor looked up is
# another state.  Checked, and sampled (the first observation of each kind is
# always compared), the mutant must report the disagreement on some fixture.
# The runner as built must report none, and its report (CETTA_CHECK_REPORT)
# must count comparisons at every kind of observation, successor, state and
# delta-step, all agreeing; sampled:4 must compare some, and fewer than checked.
set -u
core=$1
mutant=$2
shift 2
mkdir -p runtime && work=$(mktemp -d runtime/tcalc-shortcuts.XXXXXX) || exit 2
trap 'rm -rf "$work"' EXIT

# run BINARY SPEC FIXTURE [REPORT]: the fixture's output, its profile first
run() {
    profile=$(sed -n '1s/^\(;\|\/\/\|%\) profile: //p' "$3")
    if [ -n "$profile" ]; then
        CETTA_CHECK=$2 CETTA_CHECK_REPORT=${4:-} "$1" "$profile" "$3" 2>&1
    else
        CETTA_CHECK=$2 CETTA_CHECK_REPORT=${4:-} "$1" "$3" 2>&1
    fi
}

# flagged BINARY SPEC FIXTURE...: the fixtures whose output reports a disagreement
flagged() {
    binary=$1 spec=$2
    shift 2
    n=0
    for f in "$@"; do
        [ -f "$f" ] || continue
        if run "$binary" "$spec" "$f" | grep -q '(shortcuts disagreed)'; then n=$((n + 1)); fi
    done
    echo "$n"
}

# counted REPORT POINT VERDICT: the sum of the report's counts at one point
counted() {
    awk -v point="$2" -v verdict="$3" '
        $2 == "tcalc.shortcuts" && $3 == point && $4 == verdict { gsub(/\)/, "", $NF); sum += $NF }
        END { print sum + 0 }' "$1"
}

failures=0
fail() { echo "FAIL: tcalc shortcuts comparison: $*"; failures=$((failures + 1)); }

for spec in tcalc.shortcuts=checked tcalc.shortcuts=sampled:1000; do
    n=$(flagged "$mutant" "$spec" "$@")
    [ "$n" -gt 0 ] || fail "a successor looked up wrongly is not reported ($spec)"
    echo "mutant ($spec): $n fixtures report the disagreement"
done

for spec in tcalc.shortcuts=checked tcalc.shortcuts=sampled:4; do
    report="$work/${spec%%:*}.report"
    : > "$report"
    for f in "$@"; do
        [ -f "$f" ] || continue
        if run "$core" "$spec" "$f" "$report" | grep -q '(shortcuts disagreed)'; then
            fail "$f reports a disagreement ($spec)"
        fi
    done
    for point in successor state delta-step; do
        agreed=$(counted "$report" "$point" agree)
        disagreed=$(counted "$report" "$point" disagree)
        [ "$agreed" -gt 0 ] || fail "no comparison counted at $point ($spec)"
        [ "$disagreed" -eq 0 ] || fail "$disagreed disagreements counted at $point ($spec)"
        echo "core ($spec): $point agree $agreed, disagree $disagreed"
    done
    grep -q 'not-covered resource [1-9]' "$report" && fail "a comparison not made for want of memory ($spec)"
done

total() {
    echo $(($(counted "$1" successor agree) + $(counted "$1" state agree) + $(counted "$1" delta-step agree)))
}
total_checked=$(total "$work/tcalc.shortcuts=checked.report")
total_sampled=$(total "$work/tcalc.shortcuts=sampled.report")
[ "$total_sampled" -gt 0 ] && [ "$total_sampled" -lt "$total_checked" ] ||
    fail "sampled:4 compared $total_sampled, checked $total_checked"

if [ "$failures" -ne 0 ]; then
    echo "FAIL: tcalc shortcuts comparison ($failures)"
    exit 1
fi
echo "PASS: tcalc shortcuts comparison: a wrong successor looked up is reported, checked and sampled; as built, $total_checked comparisons checked and $total_sampled sampled at one in 4, all agreeing"
