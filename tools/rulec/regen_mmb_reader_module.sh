#!/bin/sh
# Regenerate native/mmb_reader_module/generated/ from MMBStream.module and the byte-reader library.
#
#   sh tools/rulec/regen_mmb_reader_module.sh READERS-DIR [CETTA-BINARY [MODULE-TOOLS-DIR]]
#   sh tools/rulec/regen_mmb_reader_module.sh --wire WIRE-FILE
#
# READERS-DIR is Mettapedia's metta/gslt/module/readers with mm0/MMBStream.module in it;
# docs/mm0_native.txt says where the text of that module is.
# Uses the existing bytes/ library modules without modifying MMBHeader.module or bytes/*.module.
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=$ROOT/runtime/rulec-mmb-reader
STAGE=$WORK/stage
GEN=$ROOT/native/mmb_reader_module/generated
SG=$STAGE/native/mmb_reader_module/generated
rm -rf "$STAGE"
mkdir -p "$WORK" "$GEN" "$SG"
CC=${CC:-cc}
if [ "$1" = "--wire" ]; then
  sed '1{/^; source-digest /d;}' "$2" > "$WORK/MMBStream.wire"
  DIGEST=$(sed -n '1s/^; source-digest //p' "$2")
  [ -n "$DIGEST" ] || DIGEST=$(sha256sum "$WORK/MMBStream.wire" | cut -d' ' -f1)
else
  RD=$(cd "$1" && pwd)
  CETTA=${2:-$ROOT/cetta}
  MODDIR=$(cd "${3:-$RD/../tools}" && pwd)
  (cd "$ROOT" && make --no-print-directory -f Makefile -f "$MODDIR/authoring.mk" module-authoring-client \
     MODULE_TOOLS_SOURCE_DIR="$MODDIR" MODULE_TOOLS_OUTPUT_DIR="$WORK" > "$WORK/authoring.log" 2>&1)
  cat > "$WORK/request.metta" <<EOM
!(import! &self "$RD/bytes/lib_byte_modules.metta")
!(import! &self fs)
!(let* (((ByteModuleContext \$decode \$arithmetic \$records \$root \$d \$a \$r \$h \$catalog)
          (byte-module:holr-context "$RD/bytes" "$RD/hol"))
        (\$reader (langdef:load-baked-parser "module-core-reader"))
        (\$mmb (byte-module:read-source \$reader "mmb:stream" "$RD/mm0/MMBStream.module"))
        (\$closed (langdef:close-parser \$reader))
        (\$request (ModuleCompilePipeline \$mmb (LCons "Format" LNil) (LCons \$r LNil) \$catalog "MMBStream")))
   (fs:write "$WORK/request.txt" (repr \$request)))
EOM
  rm -f "$WORK/request.txt"
  "$CETTA" "$WORK/request.metta" > /dev/null
  "$WORK/module-authoring" 400000000 "$WORK/request.txt" "$WORK/rules.txt" 2> /dev/null
  "$CETTA" --lang he "$ROOT/tools/rulec/rules_to_wire.metta" "$WORK/rules.txt" | grep '^(' > "$WORK/MMBStream.wire"
  DIGEST=$(cd "$RD" && sha256sum bytes/*.module mm0/MMBStream.module | sort -k2 | sha256sum | cut -d' ' -f1)
fi
tail -1 "$WORK/MMBStream.wire" | grep -q '^(wire-end ' || { echo "regen: no wire rows" >&2; exit 1; }
$CC -O2 -o "$WORK/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$WORK/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
"$WORK/rulec" "$WORK/MMBStream.wire" --functional --safepoint MMBReadCmdLoop --cache-constants \
  --census "$SG/census.txt" --census-tsv "$WORK/census.tsv" --dag "$SG/MMBStream.dag" \
  --bindings "$ROOT/native/mmb_reader_module/mmb_reader.bindings" \
  --include-rt ../../rule_runtime/rc_rt.h --component-prefix ../../rule_components/ --source-digest "$DIGEST" \
  --emit "$SG/mmb_reader.c" --emit-h "$SG/mmb_reader_ids.h"
"$WORK/rulec_validate" "$WORK/MMBStream.wire" "$SG/MMBStream.dag" "$SG/mmb_reader.c"
cp -r "$ROOT/native/rule_runtime" "$ROOT/native/rule_components" "$ROOT/native/rule_module" "$STAGE/native/"
cp "$ROOT/native/mmb_reader_module/mrm_instance.c" "$STAGE/native/mmb_reader_module/"
sh "$ROOT/tools/rulec/instance_names.sh" "$STAGE/native/mmb_reader_module/mrm_instance.c" "$SG/mmb_reader_instance_names.h" mrm_ cetta_mmb_reader \
  -std=c11 -pthread -I"$ROOT/src" -I"$ROOT"
{ echo "; source-digest $DIGEST"; cat "$WORK/MMBStream.wire"; } > "$SG/MMBStream.wire"
cp "$SG/mmb_reader.c" "$SG/mmb_reader_ids.h" "$SG/mmb_reader_instance_names.h" "$SG/MMBStream.dag" "$SG/census.txt" "$SG/MMBStream.wire" "$GEN/"
rm -rf "$STAGE"
echo "regenerated $GEN from the MMB reader modules' digest $DIGEST"
