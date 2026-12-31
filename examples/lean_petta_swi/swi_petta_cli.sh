#!/bin/sh
# Run the PeTTa translator with CeTTa's --lang petta CLI conventions.
# PETTA_HOST chooses swi (default) or cetta-prolog. Both use the same
# prelude and preserve the source directory for relative imports.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)
PETTA_DIR="${PETTA_DIR:-$REPO_ROOT/../PeTTa}"
PETTA_HOST="${PETTA_HOST:-swi}"
CETTA_BIN="${CETTA_BIN:-$REPO_ROOT/cetta}"

EXPR=""
FILE=""

while [ $# -gt 0 ]; do
    case "$1" in
        --lang)       shift 2 ;;
        --no-results) shift ;;
        -e)           EXPR="$2"; shift 2 ;;
        *)
            if [ -n "$FILE" ]; then
                echo "swi_petta_cli.sh: unexpected extra argument: $1" >&2
                exit 2
            fi
            FILE="$1"
            shift
            ;;
    esac
done

SHIM_PATH="$PWD/lib/petta/swi_stdlib_shim.metta"
if [ ! -f "$SHIM_PATH" ]; then
    SHIM_PATH="$REPO_ROOT/lib/petta/swi_stdlib_shim.metta"
fi

metta_escape() {
    printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g'
}

SHIM_ESC=$(metta_escape "$SHIM_PATH")
. "$SCRIPT_DIR/proof_process.sh"
WORKDIR=$(mktemp -d)
trap 'rm -rf "$WORKDIR"' EXIT INT TERM
tmp="$WORKDIR/run.metta"

if [ -n "$EXPR" ]; then
    PWD_ESC=$(metta_escape "$PWD")
    printf '!(import! &self "%s")\n!(swi:foreground-gc)\n!(swi:set-entry-dir "%s")\n%s\n' "$SHIM_ESC" "$PWD_ESC" "$EXPR" > "$tmp"
    run_translated_petta "$PETTA_HOST" "$tmp"
    exit $?
fi

if [ -n "$FILE" ]; then
    FILE_DIR=$(CDPATH= cd -- "$(dirname -- "$FILE")" && pwd)
    FILE_DIR_ESC=$(metta_escape "$FILE_DIR")
    printf '!(import! &self "%s")\n!(swi:foreground-gc)\n!(swi:set-entry-dir "%s")\n' "$SHIM_ESC" "$FILE_DIR_ESC" > "$tmp"
    cat "$FILE" >> "$tmp"
    run_translated_petta "$PETTA_HOST" "$tmp"
    exit $?
fi

echo "swi_petta_cli.sh: expected -e PROGRAM or FILE" >&2
exit 2
