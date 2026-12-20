#!/bin/sh
# The language definitions of langdef/definitions beside the engine.
#   sh tests/definitions/run.sh CETTA WORK [mutations]
# Builds the definitions and runs check.metta; with "mutations" also makes rules wrong, one at a time, which takes a few
# minutes.  TREE names the CeTTa tree where it is not the folder of this one.
set -eu
CETTA=$1
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$2"
WORK=$(cd "$2" && pwd)
export TREE=${TREE:-$ROOT}
here=$ROOT/tests/definitions
for language in petta:langdef/definitions/PeTTa he:langdef/definitions/HE heap:tests/definitions/Heap; do
  sh "$ROOT/tools/definition_build.sh" "$ROOT/${language#*:}.module" "$WORK/${language%%:*}" "$CETTA"
done
if [ -z "${RULEC:-}" ]; then export RULEC="$WORK/rulec" RULEC_VALIDATE="$WORK/rulec_validate"; fi
list() { for f in "$3"/*.metta; do echo "$1 $2 $f"; done; }
{
  for l in petta he; do list same $l "$here/$l"; list same $l "$here/growth/$l"; list open $l "$here/open/$l"; list differs $l "$here/differences/$l"; done
} > "$WORK/programs"
for l in petta he; do ls "$here/$l"/*.metta > "$WORK/${l}_programs"; done
status=0
for part in programs heap generated ${3:+"$3"}; do
  (cd "$TREE" && "$CETTA" --lang petta --profile extended --no-results "$here/check.metta" "$CETTA" "$ROOT" "$WORK" $part) > "$WORK/$part.log" 2>&1 || status=1
  grep '^(FAIL' "$WORK/$part.log" && status=1
  grep -v '^(FAIL\|^(pass' "$WORK/$part.log" || true
  echo "$part: $(grep -c '^(pass' "$WORK/$part.log" || true) passed, $(grep -c '^(FAIL' "$WORK/$part.log" || true) failed"
done
exit $status
