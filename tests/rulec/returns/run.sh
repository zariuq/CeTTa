#!/bin/sh
# Run with RULEC, CETTA and a private output directory as arguments.
# An optional fourth argument points to tcalc/reference.
set -eu
test "$#" -eq 3 || test "$#" -eq 4
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../.." && pwd)
mkdir -p "$3"
out=$(CDPATH= cd -- "$3" && pwd)
"$1" --tcalc-paper "$fixture/miller.tcalc" --emit "$out/miller.c" --emit-h "$out/miller.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -DRC_CHECK_BINDERS -I"$root" -I"$out" \
    "$out/miller.c" "$fixture/check_miller.c" -o "$out/check-miller"
"$out/check-miller"
sed 's/($body y x)/($body x x)/' "$fixture/miller.tcalc" > "$out/duplicate-miller.tcalc"
if "$1" --tcalc-paper "$out/duplicate-miller.tcalc" --emit "$out/duplicate-miller.c" \
        > "$out/duplicate-miller.log" 2>&1; then
    echo 'a duplicate Miller dependency compiled' >&2
    exit 1
fi
rg -F 'duplicate Miller dependency' "$out/duplicate-miller.log" > /dev/null
for test in ordered scoped; do
    "$1" --tcalc-paper "$fixture/$test.tcalc" --emit-flat-tcalc "$out/$test.flat.tcalc" \
        --emit-bindings "$out/$test.bindings" --emit "$out/$test.c" --emit-h "$out/$test.h"
done
"$1" --tcalc-paper "$fixture/relational.tcalc" --emit "$out/relational.c" --emit-h "$out/relational.h" \
    --emit-flat-tcalc "$out/relational.flat.tcalc"
"$1" --tcalc-paper "$fixture/contexts.tcalc" --emit "$out/contexts.c" --emit-h "$out/contexts.h" \
    --emit-reference "$out/contexts-ref.c" --emit-call-schedule "$out/contexts-schedule.jsonl"
rg -F '["empty",0,null,[],[]]' "$out/contexts-schedule.jsonl" > /dev/null
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -DRC_CHECK_BINDERS -I"$root" -I"$out" \
    "$out/ordered.c" "$out/scoped.c" "$out/relational.c" "$out/contexts.c" "$fixture/check.c" -o "$out/check"
"$out/check"
cat "$fixture/relational.tcalc" "$fixture/retained_contexts.tcalc" > "$out/retained.tcalc"
"$1" --tcalc-paper "$out/retained.tcalc" --emit "$out/retained.c" --emit-h "$out/retained.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I"$root" -I"$out" \
    "$out/retained.c" "$out/contexts.c" "$fixture/check_retained.c" -o "$out/check-retained"
"$out/check-retained"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I"$root" \
    "$fixture/check_index.c" -o "$out/check-index"
"$out/check-index"
if test "$#" -eq 4; then
    ref=$(CDPATH= cd -- "$4" && pwd)
    make -s -C "$ref" BUILD="$out/reference" "$out/reference/tcalc_engine.o" "$out/reference/test_calls"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -D_GNU_SOURCE -I"$ref" \
        "$out/contexts-ref.c" "$fixture/check_contexts_ref.c" "$ref/tcalc_calls.c" \
        "$out/reference"/tcalc_*.o -o "$out/check-contexts-ref"
    "$out/check-contexts-ref"
fi

cat "$out/ordered.flat.tcalc" > "$out/queries.tcalc"
cat >> "$out/queries.tcalc" <<'EOF'
(ask-validates (S Z) (S Z) (Step Base))
(ask-validates (S Z) (Step Base) (S Z))
(ask-validates (S Z) (S Z) Base)
(ask-validates (S Z) Z (Step Base))
(ask-expose (S Z))
(ask-inspect Z (Box Z))
(ask-inspect Z (S Z))
EOF
"$2" --lang tcalc --profile 'step=every;observe=outcomes' "$out/queries.tcalc" > "$out/queries.log"
test "$(rg -o '\(ok-validates ' "$out/queries.log" | wc -l)" -eq 1
test "$(rg -o '\(ok-inspect ' "$out/queries.log" | wc -l)" -eq 1
rg -F '(ok-validates (S Z) (S Z) (Step Base))' "$out/queries.log" > /dev/null
rg -F '(val-returns-five (S Z) (S Z) (Step Base) (S Z) Flag (Step Base))' "$out/queries.log" > /dev/null
rg -F '(ok-inspect Z (Box Z))' "$out/queries.log" > /dev/null
rg -F '(finished true)' "$out/queries.log" > /dev/null

sed 's/(make (val-evaluates Z Z Base))/(make (val-evaluates Flag Z Base))/' \
    "$out/ordered.flat.tcalc" > "$out/wrong-key.tcalc"
if "$1" --tcalc-binder "$out/wrong-key.tcalc" --bindings "$out/ordered.bindings" \
    --emit "$out/wrong-key.c" > "$out/wrong-key.log" 2>&1; then
    echo 'a return with a changed request key compiled' >&2
    exit 1
fi
rg -F 'return changes input 1' "$out/wrong-key.log" > /dev/null
sed 's/(val-evaluates Z Z Base)/(val-evaluates Z Z)/' \
    "$out/ordered.flat.tcalc" > "$out/missing-field.tcalc"
if "$1" --tcalc-binder "$out/missing-field.tcalc" --bindings "$out/ordered.bindings" \
    --emit "$out/missing-field.c" > "$out/missing-field.log" 2>&1; then
    echo 'a return with missing evidence compiled' >&2
    exit 1
fi
rg -F 'requires 1 inputs and 2 outputs' "$out/missing-field.log" > /dev/null
sed 's/(read (permit \$key yes))/(read (second-command \$key yes))/' \
    "$fixture/relational.tcalc" > "$out/second-trigger.tcalc"
if "$1" --tcalc-paper "$out/second-trigger.tcalc" --emit "$out/second-trigger.c" \
    > "$out/second-trigger.log" 2>&1; then
    echo 'an admission with two commands compiled' >&2
    exit 1
fi
rg -F 'already has an explicit (read ...) trigger' "$out/second-trigger.log" > /dev/null
echo 'interpreted observations and malformed return refusals passed'
