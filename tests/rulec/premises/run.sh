#!/bin/sh
# Usage: sh run.sh RULEC TCALC_REFERENCE OUTPUT
set -eu
test "$#" -eq 3
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../.." && pwd)
ref=$(CDPATH= cd -- "$2" && pwd)
mkdir -p "$3"
out=$(CDPATH= cd -- "$3" && pwd)
"$1" --tcalc-paper "$fixture/kernel2.tcalc" --emit "$out/kernel2.c" \
    --emit-h "$out/kernel2.h" --emit-reference "$out/kernel2-ref.c"
make -s -C "$ref" BUILD="$out/reference" "$out/reference/tcalc_engine.o" "$out/reference/test_calls"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -DRC_CHECK_BINDERS \
    -I"$root" -I"$out" -I"$ref" "$fixture/check.c" "$out/kernel2.c" "$out/kernel2-ref.c" \
    "$ref/tcalc_calls.c" "$ref/tcalc_premises.c" "$out/reference"/tcalc_*.o -o "$out/check"
"$out/check" "$out/receipts.sexp" "$out/reviewed-admission.sexp"

printf '%s\n' '(signature (collection @collection-end :sort Bag))' > "$out/reserved.tcalc"
if "$1" --tcalc-paper "$out/reserved.tcalc" --emit "$out/reserved.c" > "$out/reserved.log" 2>&1; then
    echo 'a collection with a reserved carrier name compiled' >&2
    exit 1
fi
rg -F 'belongs to the collection carrier' "$out/reserved.log" > /dev/null

sed 's/(item \$element \$answer) :carrier cons/(item $element $unbound) :carrier cons/' \
    "$fixture/kernel2.tcalc" > "$out/unbound-each.tcalc"
if "$1" --tcalc-paper "$out/unbound-each.tcalc" --emit-reference "$out/unbound-each.c" \
    > "$out/unbound-each.log" 2>&1; then
    echo 'an each premise with an unbound reply compiled' >&2
    exit 1
fi
rg -F 'each needs bound inputs, assumptions and expected replies' "$out/unbound-each.log" > /dev/null

sed 's/(memo 16 epoch)/(memo 16 pure)/' "$fixture/kernel2.tcalc" > "$out/pure-each.tcalc"
"$1" --tcalc-paper "$out/pure-each.tcalc" --emit "$out/pure-each.c" > "$out/pure-each.log" 2>&1
rg -F 'declined pure read of set-of in cached-each' "$out/pure-each.log" > /dev/null
if rg 'tb_memo2_(get|put)\(&ctx->memo_ask_cached_scan_set' "$out/pure-each.c" > /dev/null; then
    echo 'a set carrier used its canonicalizer without a memo source stamp' >&2
    exit 1
fi

cp "$fixture/kernel2.tcalc" "$out/cyclic-each.tcalc"
cat >> "$out/cyclic-each.tcalc" <<'TCALC'
(mode cyclic-item (in $item))
(infer cyclic-check (cyclic-item $item) --- (cyclic-item $item))
(mode scan-cyclic (in $xs) nondet export)
(infer each-cyclic
  (each $element $xs (cyclic-item $element) :carrier cons)
  --- (scan-cyclic $xs))
TCALC
"$1" --tcalc-paper "$out/cyclic-each.tcalc" --emit "$out/cyclic-each.c" \
    --emit-h "$out/cyclic-each.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I"$root" -I"$out" \
    "$fixture/check_cycle.c" "$out/cyclic-each.c" -o "$out/check-cycle"
"$out/check-cycle"

python3 "$root/tests/rulec/memo/run.py" "$1" "$out/memo"
