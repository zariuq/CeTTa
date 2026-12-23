"""Probe a host capability not used by the observation proofs.

Without --diagnose this is a strict acceptance gate. Never infer a
universal negative guard by failing to match a schematic argument.
"""
import argparse
import re
import subprocess
from runner import BIN

program = """(step one)
(result-sort "A" "T")
(result-sort "F" "T")
(congruence "F" 0 "T")
(result-sort "G" "T")
(congruence "G" 0 "T")
(rewrite "Act" (at "T" ("F" $x) ~> ("G" $x) (when (relation "can" (sorts "T") $x))))
(object-signature)
(mode can (in $v) (out) (sorts "T"))
(infer ExceptA (($x "T")) (check (apart $x ("A"))) --- (can $x))
"""

def trace(arg, symbolic):
    g = f'(prove "T" ("F" {arg}) ~> ("G" {arg}))'

    def ask(goal):
        cmd = f'(under (schematic (parameters "x") (premises)) {goal})' if symbolic else goal
        p = subprocess.run([BIN, "--lang", "tcalc", "--profile", "budget=36000", "/dev/stdin"],
                           text=True, capture_output=True, check=True, timeout=20,
                           input=program + "\n" + cmd + "\n")
        lines = p.stdout.splitlines()
        if p.stderr or not lines:
            raise ValueError((p.stderr, lines))
        m = re.fullmatch(r'\((?:conditional-)?proof (\w+) \(work \d+\)\)', lines[-1])
        if m is None or len(lines) != 1 + (m[1] in ("checked", "proved")):
            raise ValueError(lines)
        return m[1], lines[0]

    verdict, article = ask(g)
    if verdict == "proved":
        if ask(f'(read-proof {g[:-1]} {article}))')[0] != "checked":
            raise ValueError("unreplayable proof")
    return verdict

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--diagnose", action="store_true")
args = cli.parse_args()
x = '((Free "T") "x")'
observed = trace(x, True), trace('("A")', False), trace(f'("G" {x})', True)
print("symbolic apart, excluded instance, constructor clash:", observed)
if observed == ("proved", "refused", "proved") and args.diagnose:
    print("UNSAFE: schematic negative guards excluded; no positive credit")
elif observed != ("undecided", "refused", "proved"):
    raise SystemExit("host not qualified for schematic apartness")
