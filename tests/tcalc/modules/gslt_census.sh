#!/bin/sh
# The GSLT modules of a corpus compiled by lib/tcalc_gslt.metta and run once: a census, run by
# hand (it is not part of make test-tcalc-modules).
#   sh tests/tcalc/modules/gslt_census.sh CETTA WORK DIR...        (from the CeTTa root)
# For every .module under the DIRs, one line: the module compiled, with its count of rules, and
# a smoke reach (one move asked from each rule's left side, its variables filled by the least
# closed terms of their sorts, with no rule from the least term of the first sort; and from each
# congruence rule's left side at depth 2, the variable its premise steps filled by a redex of its
# sort): whether the run finishes within the budget, how many of the left sides take a step and
# how many congruence seeds do; a module with no rule, its static program instead (term formation
# and well-formedness: each constructor applied to least terms checked at its category, and with an
# argument of another sort); or the first refusal with its reason; or the failure.  A module with
# several theories and no entry is a library: each of its theories is read, applied to no
# arguments, on a line of its own.  An import is found
# beside its module, else in the directories CENSUS_LIBRARY lists (separated by ':').
# CENSUS_COMPILE and CENSUS_RUN bound the seconds of each part, CENSUS_BUDGET the run's budget.
set -eu
bin=$1
work=$2
shift 2
root=$(pwd)
compile_limit=${CENSUS_COMPILE:-600}
run_limit=${CENSUS_RUN:-120}
budget=${CENSUS_BUDGET:-2000000}
library=LNil   # the directories of CENSUS_LIBRARY, in order, as a MeTTa list
for d in $(printf '%s' "${CENSUS_LIBRARY:-}" | tr ':' '\n' | sed '1!G;h;$!d'); do
    library="(LCons \"$d\" $library)"
done
mkdir -p "$work"
census() {
for dir in "$@"; do
    find "$dir" -name '*.module' | sort
done | while IFS= read -r m; do
    name=$(printf '%s' "$m" | sed 's|^.*/module/||; s|^.*/oslf-languages/|oslf/|; s|\.module$||; s|/|__|g')
    smoke "$m" "" "$name"
    case $line in
        *"several theories and no entry"*)
            for t in $(printf '%s' "$line" | sed 's/^.*name the theory to read" //' | grep -o '"[^"]*"' | tr -d '"'); do
                smoke "$m" "$t" "$name/$t"; echo "$line"
            done ;;
        *) echo "$line" ;;
    esac
done
}
smoke() {   # smoke MODULE THEORY NAME: the census line of a module's theory, in $line
    m=$1; theory=$2; n=$3; f=$(printf '%s' "$n" | sed 's|/|__|g')
    printf '!(import! &self "%s/lib/tcalc_gslt.metta")\n!(tcalc:gslt-smoke-write "%s" "%s" %s "%s/%s.tcalc")\n' \
        "$root" "$m" "$theory" "$library" "$work" "$f" > "$work/$f.metta"
    start=$(date +%s)
    got=$(timeout "$compile_limit" "$bin" "$work/$f.metta" 2>&1 | tail -1) || true
    took=$(( $(date +%s) - start ))
    case $got in
        "(tcalc:gslt-smoke-written "*)
            set -- $(printf '%s' "$got" | sed 's/^(tcalc:gslt-smoke-written "[^"]*" \([0-9]*\) \([0-9]*\) \([0-9]*\))$/\1 \2 \3/')
            rules=$1; seeds=$2; deep=$3
            start=$(date +%s)
            out=$(timeout "$run_limit" "$bin" --lang tcalc --profile "budget=$budget" "$work/$f.tcalc" 2>&1 \
                | grep -o '(fired [0-9]*)\|(congruence [0-9]*)\|(finished [a-z]*)' | sort -u) || true
            ran=$(( $(date +%s) - start ))
            fired=$(printf '%s\n' "$out" | grep -c '(fired ' || true)
            congruent=$(printf '%s\n' "$out" | grep -c '(congruence ' || true)
            if [ "$deep" = 0 ]; then depth2="no congruence seed"; else depth2="$congruent of $deep congruence seeds step"; fi
            if printf '%s\n' "$out" | grep -q '(finished true)'; then end="finishes"
            elif printf '%s\n' "$out" | grep -q '(finished false)'; then end="exhausts its budget"
            else end="does not end within ${run_limit} s"; fi
            line="$n: compiled (${took} s), $rules rules; the smoke run $end (${ran} s), $fired of $seeds seeds step, $depth2"
            if [ "$rules" = 0 ]; then static_line; fi
            ;;
        "(tcalc:gslt-refused "*)
            line="$n: refused (${took} s): $(printf '%s' "$got" | sed 's/^(tcalc:gslt-refused //; s/)$//' | cut -c1-400)"
            ;;
        *)
            [ -n "$got" ] || got="no answer within ${compile_limit} s"
            line="$n: fails (${took} s): $(printf '%s' "$got" | cut -c1-300)"
            ;;
    esac
}
static_line() {   # the static program of the module's theory, in $line
    printf '!(import! &self "%s/lib/tcalc_gslt.metta")\n!(tcalc:gslt-static-write "%s" "%s" %s "%s/%s.static.tcalc")\n' \
        "$root" "$m" "$theory" "$library" "$work" "$f" > "$work/$f.static.metta"
    got=$(timeout "$compile_limit" "$bin" "$work/$f.static.metta" 2>&1 | tail -1) || true
    case $got in
        "(tcalc:gslt-static-written "*)
            set -- $(printf '%s' "$got" | sed 's/^(tcalc:gslt-static-written "[^"]*" \([0-9]*\) \([0-9]*\) \([0-9]*\) \([0-9]*\) \([0-9]*\))$/\1 \2 \3 \4 \5/')
            out=$(timeout "$run_limit" "$bin" --lang tcalc --profile "budget=$budget" "$work/$f.static.tcalc" 2>&1 \
                | grep -o '(wellformed [0-9]*)\|(misformed [0-9]*)\|(finished [a-z]*)' | sort -u) || true
            well=$(printf '%s\n' "$out" | grep -c '(wellformed ' || true)
            mis=$(printf '%s\n' "$out" | grep -c '(misformed ' || true)
            if printf '%s\n' "$out" | grep -q '(finished true)'; then fin="finishes"; else fin="does not finish"; fi
            line="$n: compiled (${took} s), 0 rules; the static program $fin: $1 sorts ($2 of atoms), $3 constructors, $well of $4 formed terms well-formed, $mis of $5 misformed accepted" ;;
        *) line="$line; the static program is not written: $(printf '%s' "$got" | cut -c1-200)" ;;
    esac
}
census "$@"
