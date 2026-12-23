"""A guard (apart x A) holds for some values of an unknown x and not for
others, so it is undecided; at x = A it is refused, and a term with
another constructor passes. Failing to match an unknown proves nothing.
"""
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

x = '((Free "T") "x")'
observed = trace(x, True), trace('("A")', False), trace(f'("G" {x})', True)
print("symbolic apart, excluded instance, constructor clash:", observed)
if observed != ("undecided", "refused", "proved"):
    raise SystemExit("a guard on an unknown was decided")
