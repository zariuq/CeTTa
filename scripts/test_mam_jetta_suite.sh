#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/scripts/bench_mam_jetta_suite.sh"
CETTA_BIN="${CETTA_BIN:-$ROOT/cetta}"

# Prime is opt-in (ENABLE_LANG_PRIME=1): its lane runs in a binary built with it.
languages='he prime petta'; summary='he=5 prime=5 petta=5'
case $("$CETTA_BIN" --lang prime -e '!(+ 1 2)' 2>&1 >/dev/null || true) in
  *'Prime is not built into this binary'*) languages='he petta'; summary='he=5 petta=5' ;;
esac

MAM_JETTA_SCALE=smoke \
MAM_JETTA_LANGUAGES="$languages" \
MAM_JETTA_HE_PROFILE=extended \
MAM_JETTA_REQUIRE_PASS=1 \
CETTA_BIN="$CETTA_BIN" \
  "$BENCH"

echo "MAMJeTTaSmokeContractSummary PASS $summary"
