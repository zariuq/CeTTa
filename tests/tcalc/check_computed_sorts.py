#!/usr/bin/env python3
"""The applications in a sort are computed when it is compared.

Each contraction costs a unit of the budget, so a check that has none left is
incomplete. A sort that a program declares is computed when the program is
read, and one without an end is refused there. The work follows the distinct
parts of a sort, which can stand in it many times.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

HEAD = '''(budget %d)
(native-binder lam)
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort "Nat" "Sort") (result-sort "zero" "Nat")
(telescope "hold" (Pi (Arrow (Arrow "Sort" "Sort") "Sort") (P. (Pi (@apply P (s. s)) (x. (result "Nat"))))))
%s(object-signature)
(mode ok (in 0) (out) (sorts "Nat"))
(infer Ok (($x "Nat")) --- (ok $x))
'''


def run(text):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "sorts.tcalc"
        path.write_text(text)
        done = subprocess.run([sys.argv[1], "--lang", "tcalc", str(path)], capture_output=True, text=True, timeout=600)
    return done.stdout + done.stderr


def nested(levels):
    """A function that applies its parameter below all levels, where each level holds the one below it twice."""
    sort, value = '(@apply p "Nat")', '("zero")'
    for _ in range(levels):
        sort, value = f"(@apply (x. (Arrow x x)) {sort})", "(y. y)"
    return f'(query (ok ("hold" (p. {sort}) {value})))\n'


loop = '(@apply (x. (@apply x x)) (x. (@apply x x)))'
out = run(HEAD % (1000, f'(telescope "loop" (Pi {loop} (x. (result "Nat"))))\n') + '(query (ok ("zero")))\n')
assert 'at most 4096' in out, out
assert '(queried ok answered)' in run(HEAD % (1000, '') + nested(60))
assert '(queried ok incomplete)' in run(HEAD % (40, '') + nested(60))
print("PASS: a sort is computed once for each of its parts, within the budget, and one without an end is not read")
