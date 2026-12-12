#!/bin/sh
# tcalc_measure.sh: the measurement driver of tcalc's performance gate, built
# on its own, and its workloads (run from the CeTTa root).
#
#   sh tests/tcalc/tcalc_measure.sh build [BIN]
#       compiles tests/tcalc/tcalc_measure.c as the growth gates are compiled,
#       into BIN (runtime/tcalc/tcalc_measure)
#   sh tests/tcalc/tcalc_measure.sh run DIR [FILE ...]
#       writes the generated workloads into DIR, then measures every workload
#       (the fixtures named below, the generated programs, the growth gates'
#       programs, and each FILE) with BIN; tab-separated values on standard
#       output
#
# The generated workloads: r110_generations (Rule 110 on a ring of 8 cells,
# generations 0 to 4), and the scale-ups identical_atoms_5000 (identical_atoms
# with 5000 copies) and r110_ring16 (Rule 110 on a ring of 16 cells,
# generations 0 to 1).
set -eu
cc=${CC:-gcc}
flags="-O2 -g -std=c11 -Wall -Wextra -Wpedantic -Werror -Wshadow -Wconversion -Wno-sign-conversion -D_POSIX_C_SOURCE=200809L"
bin=${TCALC_MEASURE:-runtime/tcalc/tcalc_measure}

case ${1:-} in
build)
    out=${2:-$bin}
    mkdir -p "$(dirname "$out")"
    # shellcheck disable=SC2086  # the flags are words
    $cc $flags -Inative/tcalc tests/tcalc/tcalc_measure.c native/tcalc/tcalc_core.export.c \
        native/tcalc/tcalc_syntax.c native/tcalc/tcalc_notation.c src/checked.c -o "$out"
    ;;
run)
    dir=${2:?give the directory for the generated workloads}
    shift 2
    mkdir -p "$dir"
    sh tests/tcalc/gen_rule110_ring.sh 8 4 > "$dir/r110_generations.tcalc"
    sh tests/tcalc/gen_identical_atoms.sh 5000 > "$dir/identical_atoms_5000.tcalc"
    sh tests/tcalc/gen_rule110_ring.sh 16 1 > "$dir/r110_ring16.tcalc"
    "$bin" --growth tests/tcalc/identical_atoms.tcalc "$dir/r110_generations.tcalc" \
        tests/tcalc/tiles_2x3.tcalc tests/tcalc/chr_primes.chr tests/tcalc/flat_identical_atoms.tcalc \
        tests/tcalc/transitive_closure.tcalc "$dir/identical_atoms_5000.tcalc" "$dir/r110_ring16.tcalc" "$@"
    ;;
*)
    echo "usage: sh tests/tcalc/tcalc_measure.sh build [BIN] | run DIR [FILE ...]" >&2
    exit 2
    ;;
esac
