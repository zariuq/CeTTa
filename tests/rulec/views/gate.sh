#!/bin/sh
# The functions through which other C code sees a compiled module's values (Views.module, views.c).
#   sh tests/rulec/views/gate.sh [CETTA-BINARY]        (from the CeTTa root)
set -eu
V=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$V/../../.." && pwd)
CETTA=${1:-$ROOT/cetta}
mkdir -p "$ROOT/runtime"
W=$(mktemp -d "$ROOT/runtime/rulec-views.XXXXXX")
trap 'rm -rf "$W"' EXIT INT TERM
CC=${CC:-cc}
$CC -O2 -o "$W/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$W/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
printf '!(import! &self "%s")\n!(wire:dump "%s" "Calc")\n' "$ROOT/tools/rulec/dump_wire.metta" "$V/Views.module" > "$W/dump.metta"
"$CETTA" "$W/dump.metta" | grep '^(' > "$W/Views.wire"
"$W/rulec" "$W/Views.wire" --functional --bindings "$V/views.bindings" --dag "$W/Views.dag" \
  --emit "$W/views_module.c" --emit-h "$W/views_ids.h" 2> "$W/rulec.err" || { cat "$W/rulec.err"; exit 1; }
"$W/rulec_validate" "$W/Views.wire" "$W/Views.dag" "$W/views_module.c" > "$W/validate.out"
$CC -O2 -std=gnu11 -Wall -Wextra -I"$ROOT" -I"$ROOT/native/rule_runtime" -I"$ROOT/native/rule_components" -I"$W" \
  "$W/views_module.c" "$V/views.c" "$ROOT/native/rule_runtime/rc_rt.c" "$ROOT/native/rule_components/rc_intern.c" \
  "$ROOT/native/rule_components/rc_order.c" "$ROOT/native/rule_components/rc_bytes.c" -o "$W/views"
"$W/views"
