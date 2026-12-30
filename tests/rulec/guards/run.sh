#!/bin/sh
# Usage: sh tests/rulec/guards/run.sh RULEC RULEC_VALIDATE OUTPUT
set -eu
test "$#" -eq 3
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=${ROOT:-$(CDPATH= cd -- "$fixture/../../.." && pwd)}
mkdir -p "$3"
"$1" "$fixture/guards.wire" --bindings "$fixture/guards.bindings" \
    --dag "$3/guards.dag" --emit "$3/guards.c" --emit-h "$3/guards_ids.h" 2> "$3/rulec.log"
"$2" "$fixture/guards.wire" "$3/guards.dag" "$3/guards.c" > "$3/validate.log" || { cat "$3/validate.log" >&2; exit 1; }
# Verify DAG-decided elimination, trial-complement elimination, finite-set collapse,
# and preservation of the seq-empty negative control in emitted C.
rg -F "term-different/complement tests decided by the dispatch" "$3/rulec.log" > /dev/null
rg -F "finite-set guard runs" "$3/rulec.log" > /dev/null
if awk '/\/\* dag_kw\.miss \*\//,/^\s*}/' "$3/guards.c" | rg -F "rc_test_1(" > /dev/null; then
    echo "FAIL: dag_kw.miss still emitted redundant rc_test_1" >&2
    exit 1
fi
if awk '/\/\* trial_eq\.no \*\//,/^\s*}/' "$3/guards.c" | rg -F "rc_test_1(" > /dev/null; then
    echo "FAIL: trial_eq.no still emitted redundant rc_test_1" >&2
    exit 1
fi
if ! awk '/\/\* seq_empty\.miss \*\//,/^\s*}/' "$3/guards.c" | rg -F "rc_test_1(" > /dev/null; then
    echo "FAIL: seq_empty.miss dropped LIT_EMPTY guard despite RC_FLAG_SEQ aliasing" >&2
    exit 1
fi
"${CC:-cc}" -std=gnu11 -O2 -Wall -Wextra -Wpedantic -Werror -Wshadow \
    -I"$root" -I"$root/native/rule_runtime" -I"$root/native/rule_components" -I"$3" \
    "$3/guards.c" "$fixture/check.c" \
    "$root/native/rule_runtime/rc_rt.c" "$root/native/rule_components/rc_atoms.c" \
    "$root/native/rule_components/rc_intern.c" -o "$3/check"
"$3/check"
