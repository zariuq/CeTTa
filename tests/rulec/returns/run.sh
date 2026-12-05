#!/bin/sh
# Run with RULEC, CETTA and a private output directory as arguments.
set -eu
test "$#" -eq 3
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../.." && pwd)
mkdir -p "$3"
out=$(CDPATH= cd -- "$3" && pwd)
for test in ordered scoped; do
    "$1" --tcalc-paper "$fixture/$test.tcalc" --emit-flat-tcalc "$out/$test.flat.tcalc" \
        --emit-bindings "$out/$test.bindings" --emit "$out/$test.c" --emit-h "$out/$test.h"
done
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -DRC_CHECK_BINDERS -I"$root" -I"$out" \
    "$out/ordered.c" "$out/scoped.c" "$fixture/check.c" -o "$out/check"
"$out/check"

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
echo 'interpreted observations and malformed return refusals passed'
