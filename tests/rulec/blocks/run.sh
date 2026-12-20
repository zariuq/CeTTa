#!/bin/sh
# A judgment called once may be written as a block of its caller.  In blocks.wire the call of g stands in f.one, a rule
# that is the only one for f(a, x) and is tried beside f.two for f(c, x): the rule is written at both places, so g must
# stay a procedure.
#   sh tests/rulec/blocks/run.sh RULEC RULEC_VALIDATE OUTPUT
set -eu
test "$#" -eq 3
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=${ROOT:-$(CDPATH= cd -- "$fixture/../../.." && pwd)}
mkdir -p "$3"
"$1" "$fixture/blocks.wire" --dag "$3/blocks.dag" --emit "$3/blocks.c" --emit-h "$3/blocks_ids.h" 2> "$3/rulec.log"
"$2" "$fixture/blocks.wire" "$3/blocks.dag" "$3/blocks.c" > "$3/validate.log" || { cat "$3/validate.log" >&2; exit 1; }
"${CC:-cc}" -std=gnu11 -O2 -I"$root" -I"$root/native/rule_runtime" -I"$root/native/rule_components" \
    -I"$3" "$3/blocks.c" "$fixture/check.c" "$root/native/rule_runtime/rc_rt.c" \
    "$root/native/rule_components/rc_intern.c" -o "$3/check"
"$3/check"
