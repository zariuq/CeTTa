#!/bin/sh
# Regenerate native/megalodon_aby_module/generated/ from MegalodonAbySearch.module.
#
#   sh tools/rulec/regen_megalodon_aby_module.sh MODULE-FILE [CETTA-BINARY]
#
# MODULE-FILE is kept in Mettapedia as metta/gslt/module/MegalodonAbySearch.module.
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
MODULE=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
CETTA=${2:-$ROOT/cetta}
WORK=$ROOT/runtime/rulec-mgaby
STAGE=$WORK/stage
GEN=$ROOT/native/megalodon_aby_module/generated
SG=$STAGE/native/megalodon_aby_module/generated
CC=${CC:-cc}
rm -rf "$STAGE"
mkdir -p "$WORK" "$SG" "$GEN"
$CC -O2 -o "$WORK/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$WORK/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
printf '!(import! &self "%s")\n!(wire:dump "%s" "AbySearch")\n' "$ROOT/tools/rulec/dump_wire.metta" "$MODULE" > "$WORK/dump.metta"
"$CETTA" "$WORK/dump.metta" | grep '^(' > "$WORK/MegalodonAbySearch.wire"
SHA=$(sha256sum "$MODULE" | cut -d' ' -f1)
"$WORK/rulec" "$WORK/MegalodonAbySearch.wire" --functional \
  --census "$SG/census.txt" --census-tsv "$WORK/census.tsv" --dag "$SG/MegalodonAbySearch.dag" \
  --bindings "$ROOT/native/megalodon_aby_module/mgaby.bindings" \
  --include-rt ../../rule_runtime/rc_rt.h --component-prefix ../../rule_components/ --source-digest "$SHA" \
  --emit "$SG/mgaby_module.c" --emit-h "$SG/mgaby_module_ids.h"
"$WORK/rulec_validate" "$WORK/MegalodonAbySearch.wire" "$SG/MegalodonAbySearch.dag" "$SG/mgaby_module.c"
{ echo "; source-digest $SHA"; cat "$WORK/MegalodonAbySearch.wire"; } > "$SG/MegalodonAbySearch.wire"
cp "$SG/MegalodonAbySearch.wire" "$SG/mgaby_module.c" "$SG/mgaby_module_ids.h" "$SG/MegalodonAbySearch.dag" "$SG/census.txt" "$GEN/"
rm -rf "$STAGE"
echo "regenerated $GEN from module SHA-256 $SHA"
