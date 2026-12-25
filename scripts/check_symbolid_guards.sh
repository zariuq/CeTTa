#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

atom_match_files=(
  src/atom.c
  src/match.c
)

builtin_semantic_files=(
  src/eval.c
  src/space.c
  src/compile.c
  src/match.c
  src/grounded.c
)

eval_symbolid_files=(
  src/eval.c
)

raw_atom_hits="$(
  rg -n -e '\.kind\s*=\s*ATOM_' -e '->kind\s*=\s*ATOM_' \
    src native tests/support -g '*.c' -g '*.h' || true
)"
raw_atom_hits="$(
  printf '%s\n' "$raw_atom_hits" | rg -v '^src/atom\.c:' || true
)"
if [ -n "$raw_atom_hits" ]; then
  printf '%s\n' "$raw_atom_hits"
  echo "SymbolId guard failed: raw Atom kind construction must stay centralized in src/atom.c." >&2
  exit 1
fi

# Symbols compare by identity.  The text of a string and the digits of a big
# integer are values of their own and compare as text: such a comparison reads
# ground.sval, or the lines just above it name the big integer.
if awk '
    FNR == 1 { number = 0 }
    /bigint/ { number = FNR }
    /strcmp\(/ && !/ground\.sval/ && (!number || FNR - number > 8) {
      print FILENAME ":" FNR ":" $0
      found = 1
    }
    END { exit !found }' "${atom_match_files[@]}"; then
  echo "SymbolId guard failed: unexpected strcmp in atom/match hot paths." >&2
  exit 1
fi

builtin_hits="$(
  rg -n 'expr_head_is\([^)]*"search-policy"|atom_is_symbol\([^)]*"(True|False|=|->|:|Atom|%Undefined%|Variable|Bindings|capture|function)"' \
    "${builtin_semantic_files[@]}" || true
)"
if [ -n "$builtin_hits" ]; then
  printf '%s\n' "$builtin_hits"
  echo "SymbolId guard failed: semantic builtin checks regressed to text in guarded files." >&2
  exit 1
fi

eval_regressions="$(
  rg -n 'expr_head_is\(|atom_is_symbol\(|registry_(bind|lookup)\(' \
    "${eval_symbolid_files[@]}" || true
)"
if [ -n "$eval_regressions" ]; then
  printf '%s\n' "$eval_regressions"
  echo "SymbolId guard failed: eval.c regressed to text/head or text-keyed registry dispatch." >&2
  exit 1
fi

echo "PASS: symbolid guard"
