"""Generate a fixed-law finite-magma control from Arena's magma-list-deep-n36.lean.

The permutation p = (0 1 2 3)(4 5 6) acts inside each nine-element block.
The operation keeps the right operand's block. It applies p^9 if the left
operand is in that block, and p otherwise. For the Arena equation, the four
operations on x apply p^36 or p^12. Both fix x. The two operations in the
second equation take 0 to 2, furnishing the requested counterexample.

The positive test visits n^2 pairs. Its four left indices are y, x, y, y.
For fixed y, each right index permutes x over the carrier. Summing index + 1
for the four flat-list lookups gives 2*n^4 + 2*n^2 cell visits without sharing.
The exports support separate measurements of kernel instructions and caching.
"""

import argparse
from pathlib import Path
import re
import sys


ACROSS = (1, 2, 3, 0, 5, 6, 4, 7, 8)
WITHIN = (1, 2, 3, 0, 4, 5, 6, 7, 8)
EQUATION = "x = y ◇ (y ◇ (x ◇ (y ◇ x)))"


def table_value(left, right):
    block, offset = divmod(right, len(ACROSS))
    permutation = WITHIN if left // len(ACROSS) == block else ACROSS
    return block * len(ACROSS) + permutation[offset]


def scaled_source(template, size):
    if size <= 0 or size % len(ACROSS):
        raise ValueError("the carrier size must be a positive multiple of nine")
    if EQUATION not in template or "x = x ◇ (x ◇ x)" not in template:
        raise ValueError("expected the two equations from Arena's deep-n36 fixture")
    values = ",".join(str(table_value(x, y)) for x in range(size) for y in range(size))
    source, replacements = re.subn(
        r"^  let m : Magma \(Fin 36\) := magmaFin 36 \[[0-9, ]+\]$",
        f"  let m : Magma (Fin {size}) := magmaFin {size} [{values}]",
        template, flags=re.MULTILINE,
    )
    witness = "  refine ⟨Fin 36, m, ?_⟩"
    if replacements != 1 or source.count(witness) != 1:
        raise ValueError("expected one flat table and one carrier witness")
    return source.replace(witness, f"  refine ⟨Fin {size}, m, ?_⟩")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("template", type=Path, help="Arena's magma-list-deep-n36.lean")
    parser.add_argument("size", type=int, help="carrier size, for example 18, 36 or 72")
    args = parser.parse_args()
    try:
        sys.stdout.write(scaled_source(args.template.read_text(), args.size))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
