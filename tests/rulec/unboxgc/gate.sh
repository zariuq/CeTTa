#!/bin/sh
# Unboxed values meet collections (UnboxCollect.module): rulec compiles the module, whose pairs are
# returned unboxed and handed off across every kind of collection point (its collection report must name
# each kind, and every unboxed value live across a collection must have its fields among the roots), and
# the program runs under AddressSanitizer with collections due at nearly every tail call
# (RC_TC_FIRST=64).  Under the sanitizer the runtime poisons what a collection frees, so a reference a
# collection did not root faults where it is read; the values are checked too.
#   sh tests/rulec/unboxgc/gate.sh [CETTA-BINARY]        (from the CeTTa root)
set -eu
G=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$G/../../.." && pwd)
CETTA=${1:-$ROOT/cetta}
W=$ROOT/runtime/rulec-unboxgc
mkdir -p "$W"
CC=${CC:-cc}
$CC -O2 -o "$W/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$W/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
printf '!(import! &self "%s")\n!(wire:dump "%s" "Calc")\n' "$ROOT/tools/rulec/dump_wire.metta" "$G/UnboxCollect.module" > "$W/dump.metta"
"$CETTA" "$W/dump.metta" | grep '^(' > "$W/UnboxCollect.wire"
: > "$W/report.txt"
"$W/rulec" "$W/UnboxCollect.wire" --functional --bindings "$G/unboxgc.bindings" --dag "$W/UnboxCollect.dag" \
  --collection-report "$W/report.txt" --emit "$W/unboxgc.c" --emit-h "$W/unboxgc_ids.h" 2> "$W/rulec.err"
"$W/rulec_validate" "$W/UnboxCollect.wire" "$W/UnboxCollect.dag" "$W/unboxgc.c" > "$W/validate.out"
fail=0
# every kind of site is present, and the fields of every unboxed value live across a collection are roots
for kind in "handoffs into collecting tail calls 1" "unboxed region values 1" "their fields roots 2" \
            "unboxed returns through collecting tail calls 1" "regions with an unboxed argument 1"; do
  grep -q "$kind" "$W/report.txt" || { echo "FAIL: the collection report does not say: $kind"; cat "$W/report.txt"; fail=1; }
done
$CC -O1 -g -std=gnu11 -fsanitize=address -fno-omit-frame-pointer -DRC_TC_FIRST=64 \
  -I"$ROOT" -I"$ROOT/native/rule_runtime" -I"$ROOT/native/rule_components" -I"$W" \
  "$W/unboxgc.c" "$G/unboxgc.c" "$ROOT/native/rule_runtime/rc_rt.c" "$ROOT"/native/rule_components/*.c -o "$W/unboxgc"
if ASAN_OPTIONS=detect_leaks=0 "$W/unboxgc" 0 1 2 5 40 300 > "$W/out.txt" 2> "$W/asan.txt"; then
  cat "$W/out.txt"
else
  echo "FAIL: the module's values or its memory under AddressSanitizer:"; cat "$W/out.txt"; head -30 "$W/asan.txt"; fail=1
fi
rm -f "$W/rulec" "$W/rulec_validate" "$W/dump.metta" "$W/UnboxCollect.wire" "$W/UnboxCollect.dag" "$W/report.txt" \
  "$W/rulec.err" "$W/validate.out" "$W/unboxgc.c" "$W/unboxgc_ids.h" "$W/unboxgc" "$W/out.txt" "$W/asan.txt"
rmdir "$W" 2> /dev/null || true
[ $fail = 0 ] && echo "PASS: unboxed values meet every kind of collection point, their fields roots where they must be"
exit $fail
