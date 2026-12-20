#!/bin/sh
# definition_build.sh MODULE DIR [CETTA] - a language definition compiled to a program.
#
# The definition is the theory Definition of the module file MODULE (langdef/definitions/Programs.module says what it
# states).  DIR receives the rules as rulec reads them, the generated C, the reports of the two checks, and the program
# DIR/run (native/definition_run_v1.c).  The steps: lib/definition_rules.metta reads the module, checks it and writes the
# rules; rulec compiles them to C; rulec_validate, which shares no code with rulec, checks the C against the rules.
# A judgment with two rules that may apply to one call gives the values of both; DIR/census names such pairs.
#
#   CETTA            the cetta program to read the module with (default ./cetta)
#   RULEC            rulec, and
#   RULEC_VALIDATE   rulec_validate, where they are already built (else they are built in the folder above DIR)
#   CC               the C compiler (default cc)
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
TREE=${TREE:-$ROOT}
MODULE=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
mkdir -p "$2"
DIR=$(cd "$2" && pwd)
CETTA=${3:-${CETTA:-$TREE/cetta}}
CC=${CC:-cc}
if [ -z "${RULEC:-}" ]; then
  RULEC=$DIR/../rulec
  [ -x "$RULEC" ] || $CC -O2 -I"$TREE" -o "$RULEC" "$TREE"/tools/rulec/compiler/*.c
fi
if [ -z "${RULEC_VALIDATE:-}" ]; then
  RULEC_VALIDATE=$DIR/../rulec_validate
  [ -x "$RULEC_VALIDATE" ] || $CC -O2 -I"$TREE" -o "$RULEC_VALIDATE" "$TREE/tools/rulec/rulec_validate.c"
fi
failed() { echo "$MODULE: $1" >&2; cat "$2" >&2; exit 1; }

(cd "$TREE" && "$CETTA" --lang petta --profile extended --no-results "$ROOT/tools/definition_rules_main.metta" \
  "$MODULE" "$DIR/rules" "$DIR/bindings") > "$DIR/read.log" 2>&1 || failed "cannot be read" "$DIR/read.log"
grep -q '^(definition:rules' "$DIR/read.log" || failed "refused" "$DIR/read.log"
LOOP=$(sed -n 's/^(definition:rules [0-9]* [0-9]* "\(.*\)")$/--safepoint \1/p' "$DIR/read.log")
compile() {   # compile [--safepoint JUDGMENT]
  "$RULEC" "$DIR/rules" --bindings "$DIR/bindings" "$@" --dag "$DIR/dag" --census "$DIR/census" \
    --include-rt native/rule_runtime/rc_rt.h --component-prefix native/rule_components/ \
    --source-digest "$(sha256sum "$DIR/rules" | cut -d' ' -f1)" --emit "$DIR/definition.c" 2> "$DIR/rulec.log"
}
if ! compile $LOOP; then
  # where a query may have several replies, nothing is freed before the run ends
  grep -q 'may give several results' "$DIR/rulec.log" || failed "not compiled" "$DIR/rulec.log"
  grep -v '^(region ' "$DIR/bindings" > "$DIR/bindings.all" && mv "$DIR/bindings.all" "$DIR/bindings"
  compile || failed "not compiled" "$DIR/rulec.log"
fi
"$RULEC_VALIDATE" "$DIR/rules" "$DIR/dag" "$DIR/definition.c" > "$DIR/validate.log" || failed "the C is not what the rules say" "$DIR/validate.log"
$CC -O2 -std=gnu11 -I"$TREE" -I"$TREE/native/rule_runtime" -I"$TREE/native/rule_components" \
  -DDEFINITION="\"$DIR/definition.c\"" "$ROOT/native/definition_run_v1.c" -lgmp -lpthread -o "$DIR/run"
