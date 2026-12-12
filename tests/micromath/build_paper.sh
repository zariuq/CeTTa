#!/bin/sh
# Parked with rulec (2026-12-09): micromath_paper.tcalc no longer says export, so rulec emits none of the entry points mm_paper_bench.c calls.
# Build with RULEC OUTPUT, optionally followed by the stock Micromath source directory.
set -eu
test "$#" -eq 2 || test "$#" -eq 3
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../.." && pwd)
rulec=$1
mkdir -p "$2"
out=$(CDPATH= cd -- "$2" && pwd)
stock=${3:-}

"$rulec" --tcalc-paper "$fixture/micromath_paper.tcalc" \
    --discard-step-outputs --split-command-input eval-op \
    --emit "$out/micromath_paper_gen.c" --emit-h "$out/micromath_paper_gen.h"

set -- -O2 -Wall -Wextra -Wpedantic -Werror -I"$root" -I"$out" \
    -DRC_INDEXED_MAPS -DMMP_COMPILED_ONLY -DMMP_INDEX_SLOTS -DMMP_SPLIT_COMMAND_INPUT \
    "$fixture/mm_paper_bench.c" "$out/micromath_paper_gen.c"
if test -n "$stock"; then
    "${CC:-cc}" -O2 -Wall -Wextra -Werror -c "$stock/kernel.c" -o "$out/stock-kernel.o"
    set -- "$@" -DMMP_WITH_STOCK_KERNEL -I"$stock" "$out/stock-kernel.o"
fi
"${CC:-cc}" "$@" -o "$out/mm-paper"
