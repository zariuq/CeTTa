#!/usr/bin/env python3
"""Compare an order-pinned PathMap mirror with its authoritative occurrences."""

import os
import re
import subprocess
import sys


PROGRAM = """
!(bind! &read (new-space {backend}))
!(add-atom &read (edge a 1))
!(add-atom &read (=% (h 1) 3))
!(add-atom &read (:< A B))
!(add-atom &read (=e One Two))
!(add-atom &read (=e> Three Four))
!(add-atom &read (=e< Five Six))
!(collapse (match &read (=% (h 1) $v) (directional $v)))
!(collapse (match &read (:< A $v) (subtype $v)))
!(collapse (match &read (=e One $v) (alias $v)))
!(collapse (match &read (=e> Three $v) (alias-right $v)))
!(collapse (match &read (=e< Five $v) (alias-left $v)))
!(let $hits (collapse (match &read (:< A $v) Hit)) (size-atom $hits))
!(collapse (match &read (edge a $v) (seen $v)))
!(add-atom &read ($h a 2))
!(collapse (match &read (edge a $v) (seen $v)))
!(add-atom &read (edge a 1))
!(collapse (match &read (edge a $v) (seen $v)))
!(remove-atom &read ($h a 2))
!(collapse (match &read (edge a $v) (seen $v)))
"""

EXPECTED = [
    "[((directional 3))]",
    "[((subtype B))]",
    "[((alias Two))]",
    "[((alias-right Four))]",
    "[((alias-left Six))]",
    "[1]",
    "[((seen 1))]",
    "[((seen 1) (seen 2))]",
    "[((seen 1) (seen 2) (seen 1))]",
    "[((seen 1) (seen 1))]",
]


def main():
    cetta = sys.argv[1]
    for engine, indexed in (("", "0"), ("pathmap", "0"), ("pathmap", "1")):
        run = subprocess.run(
            [cetta, "--quiet", "--lang", "he", "--profile", "extended",
             "--emit-runtime-stats", "-e", PROGRAM.format(backend=engine)],
            text=True, capture_output=True, check=True, timeout=30,
            env={**os.environ, "CETTA_PATHMAP_QUERY_INDEX": indexed,
                 "CETTA_PATHMAP_PULL_CONSUMERS": "1"},
        )
        assert run.stdout.splitlines() == EXPECTED, (engine, indexed, run.stdout)
        if indexed == "1":
            count = re.search(r"^runtime-counter pathmap-indexed-count-pushdown (\d+)$",
                              run.stderr, re.MULTILINE)
            assert count and int(count[1]) > 0, "the covered read must use the index"
    print("PASS: order-pinned PathMap preserves declarations, open matches and duplicate order")


if __name__ == "__main__":
    main()
