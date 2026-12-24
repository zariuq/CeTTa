#!/bin/sh
# Regenerate native/mm0_spec_module/generated/ from MM0Spec.module; docs/mm0_native.txt says where its
# text is.
#
#   sh tools/rulec/regen_mm0_spec_module.sh MODULE-FILE [CETTA-BINARY]
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
MODULE=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
CETTA=${2:-$ROOT/cetta}
WORK=$ROOT/runtime/rulec-mm0-spec
STAGE=$WORK/stage
GEN=$ROOT/native/mm0_spec_module/generated
SG=$STAGE/native/mm0_spec_module/generated
CC=${CC:-cc}
rm -rf "$STAGE"
mkdir -p "$WORK" "$GEN" "$SG"
$CC -O2 -o "$WORK/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$WORK/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
printf '!(import! &self "%s")\n!(wire:dump "%s" "Spec")\n' "$ROOT/tools/rulec/dump_wire.metta" "$MODULE" > "$WORK/dump.metta"
"$CETTA" "$WORK/dump.metta" | grep '^(' > "$WORK/MM0Spec.wire"
SHA=$(sha256sum "$MODULE" | cut -d' ' -f1)
"$WORK/rulec" "$WORK/MM0Spec.wire" --functional --cache-constants --compact \
  --census "$SG/census.txt" --census-tsv "$WORK/census.tsv" --dag "$SG/MM0Spec.dag" \
  --bindings "$ROOT/native/mm0_spec_module/mm0s.bindings" \
  --include-rt ../../rule_runtime/rc_rt.h --component-prefix ../../rule_components/ --source-digest "$SHA" \
  --emit "$SG/mm0s_module.c" --emit-h "$SG/mm0s_module_ids.h"
"$WORK/rulec_validate" "$WORK/MM0Spec.wire" "$SG/MM0Spec.dag" "$SG/mm0s_module.c"
{ echo "; source-digest $SHA"; cat "$WORK/MM0Spec.wire"; } > "$SG/MM0Spec.wire"
cp "$SG/mm0s_module.c" "$SG/mm0s_module_ids.h" "$SG/MM0Spec.dag" "$SG/census.txt" "$SG/MM0Spec.wire" "$GEN/"
sh "$ROOT/tools/rulec/instance_names.sh" "$ROOT/native/mm0/mm0_spec_instance.c" "$GEN/mm0s_instance_names.h" mms_ \
  "$(tr '\n' ' ' < "$ROOT/native/mm0_spec_module/mm0s.exports")" \
  -O2 -std=c11 -pthread -I"$ROOT/src" -I"$ROOT" -I"$ROOT/native/mm0"
rm -rf "$STAGE"
echo "regenerated $GEN from module SHA-256 $SHA"
