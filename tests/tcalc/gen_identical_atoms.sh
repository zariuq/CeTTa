#!/bin/sh
# gen_identical_atoms.sh COPIES: the program of identical_atoms.tcalc with COPIES
# identical atoms (c), written to standard output.  1000 copies give that
# fixture byte for byte; COPIES copies explore 2 * COPIES + 2 states.
set -eu
n=${1:-}
case $n in
'' | *[!0-9]* | 0*) echo "usage: gen_identical_atoms.sh COPIES (a positive number)" >&2; exit 2 ;;
esac
cat <<EOF
; A counter of $n identical atoms (c), added into (d) one at a time.  Each
; (c) is an occurrence of its own, so at every step the decrement has $n
; matches; they select the same terms, so they reach one state, and under step
; one only one copy is tried.  $((2 * n + 2)) states, one outcome.
(step one)
(at loop)
EOF
i=0
while [ "$i" -lt "$n" ]; do
    echo '(c)'
    i=$((i + 1))
done
cat <<'EOF'
(d)
(transform decrement (take (at loop) (c)) (make (at add)))
(transform finished (take (at loop)) (absent (c)) (make (halt)))
(transform increment (take (at add)) (make (d) (at loop)))
EOF
