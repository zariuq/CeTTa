#!/bin/sh
# --lang python beside CPython, workload by workload: instructions (user space) and the ratio.
#
#   bench_python_vs_cpython.sh CETTA PYTHON3 BENCHDIR WORKDIR [NAME...]
#
# BENCHDIR holds the workloads (tests/python/bench): the core ones (a loop, calls, a dict, a class,
# recursion, cycles for the collector) and the library ones (the str methods, files, imports, calls
# into an imported module, exec'd code).  Each runs in a fresh directory under WORKDIR, on a copy of
# the workloads, so nothing is written among them.  CeTTa's module cache is a directory of the run's
# own, warmed before it is measured (two runs, each waited for until the compiles it started in the
# background are done); CPython's bytecode cache is warmed the same way.  Each count is perf's
# instructions:u over three runs.  NAMEs select workloads; none: all of them.
#
# The last row runs fib_25 on the machine (CETTA_PY_MODE=machine: no code lowered).
set -u
[ $# -ge 4 ] || { echo "usage: $0 CETTA PYTHON3 BENCHDIR WORKDIR [NAME...]" >&2; exit 2; }
case $1 in /*) CETTA=$1 ;; *) CETTA=$PWD/$1 ;; esac
PY=$2
case $3 in /*) BENCH=$3 ;; *) BENCH=$PWD/$3 ;; esac
case $4 in /*) WORKROOT=$4 ;; *) WORKROOT=$PWD/$4 ;; esac
shift 4
ONLY="$*"
command -v perf >/dev/null 2>&1 || { echo "$0: perf is needed (perf stat -e instructions:u)" >&2; exit 2; }
mkdir -p "$WORKROOT"
WORK=$(mktemp -d "$WORKROOT/bench-python.XXXXXX") || exit 2
mkdir "$WORK/run" "$WORK/cache" "$WORK/pycache"
cp -R "$BENCH/." "$WORK/run/"
export PYTHONPYCACHEPREFIX="$WORK/pycache" PYTHONHASHSEED=0 CETTA_PY_CACHE_DIR="$WORK/cache" LC_ALL=C

want() { [ -z "$ONLY" ] && return 0; case " $ONLY " in *" $1 "*) return 0 ;; esac; return 1; }
count() { perf stat -x, -e instructions:u -r 3 "$@" 2>&1 >/dev/null | awk -F, '/instructions/ {print $1}'; }
settle() {  # the compiles a run started in the background write NAME.c first: wait until none is left
    i=0
    while ls "$WORK/cache"/*.c >/dev/null 2>&1 && [ $i -lt 600 ]; do sleep 0.5; i=$((i + 1)); done
}
row() {  # NAME MODE FILE [ARG...]   (MODE: - for the default lane, else CETTA_PY_MODE's value)
    name=$1; mode=$2; shift 2
    want "$name" || return 0
    cd "$WORK/run" || exit 2
    ours=$(
        [ "$mode" = - ] || export CETTA_PY_MODE=$mode
        for k in 1 2; do
            "$CETTA" --lang python "$@" >/dev/null 2>&1
            settle
        done
        count "$CETTA" --lang python "$@")
    "$PY" "$@" >/dev/null 2>&1
    theirs=$(count "$PY" "$@")
    awk -v n="$name" -v o="${ours:-0}" -v c="${theirs:-0}" 'BEGIN {
        printf "%-20s %16d %16d %8s\n", n, o, c, (o > 0 && c > 0) ? sprintf("%.2f", o / c) : "?" }'
}

printf "%-20s %16s %16s %8s\n" workload CeTTa CPython ratio
for w in empty loop_100k while_100k fn_10k dict_20k class_10k fib_25 gc_cycles \
         strmeth strcall fileio imports calls0 calls1 calls2 calls3; do
    row $w - $w.py
done
for k in loop call1 call3; do row interp-$k - interp.py $k; done
row machine:fib_25 machine fib_25.py

# the run's own files, by name: the copies, what fileio wrote, the caches
cd "$WORK" || exit 2
rm -f run/fileio_work.txt run/fileio_work.bin
(cd "$BENCH" && find . -type f) | while read -r f; do rm -f "run/$f"; done
find cache pycache -type f -exec rm -f {} +
find run cache pycache -depth -type d -exec rmdir {} + 2>/dev/null
cd "$WORKROOT" && rmdir "$WORK" 2>/dev/null
exit 0
