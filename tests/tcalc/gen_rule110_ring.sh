#!/bin/sh
# gen_rule110_ring.sh CELLS GENERATIONS: Rule 110 on a ring of CELLS cells,
# one live cell at the last position, its generations 0 to GENERATIONS, as a
# tcalc program on standard output.  A state is the set of cells made so far:
# a cell can be made once it and its two neighbours of the generation before
# are.  8 cells and 4 generations explore 3361 states; 16 cells and 1
# generation 2^16 = 65536.
set -eu
w=${1:-}
g=${2:-}
for v in "$w" "$g"; do
    case $v in
    '' | *[!0-9]* | 0*) echo "usage: gen_rule110_ring.sh CELLS GENERATIONS (positive numbers)" >&2; exit 2 ;;
    esac
done
cat <<EOF
; Rule 110 on a ring of $w cells, generations 0 to $g. A cell is the atom
; (cell GEN POS VALUE). The rule only reads and makes; no atom is consumed,
; and each atom it makes names its generation, so a firing reads one generation
; whatever the order. (r110 L C R V) is the local rule: 110 = 01101110.
(step one)
(observe outcomes)
(r110 1 1 1 0)
(r110 1 1 0 1)
(r110 1 0 1 1)
(r110 1 0 0 0)
(r110 0 1 1 1)
(r110 0 1 0 1)
(r110 0 0 1 1)
(r110 0 0 0 0)
EOF
i=0
while [ "$i" -lt "$w" ]; do
    echo "(right $i $(((i + 1) % w)))"
    i=$((i + 1))
done
i=0
while [ "$i" -lt "$g" ]; do
    echo "(next $i $((i + 1)))"
    i=$((i + 1))
done
i=0
while [ "$i" -lt "$w" ]; do
    if [ "$i" -eq $((w - 1)) ]; then echo "(cell 0 $i 1)"; else echo "(cell 0 $i 0)"; fi
    i=$((i + 1))
done
cat <<'EOF'
(transform tick (read (cell $g $i $l) (cell $g $j $c) (cell $g $k $r) (right $i $j) (right $j $k)
                 (next $g $h) (r110 $l $c $r $v))
  (absent (cell $h $j $w))
  (make (cell $h $j $v)))
EOF
