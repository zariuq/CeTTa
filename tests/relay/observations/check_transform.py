"""Native scopes and conditional receipt replay at checked maps."""
import json
from pathlib import Path
import sys
from runner import ROOT, BIN, run, exact

sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_sources

code = compile_sources(BIN, [("Transport", Path("langdef/relay/ModelObservations.module"), "Scoped")])["Transport"]
preamble = f"""!(import! &self theory)
!(bind! &code {json.dumps(code)})
"""

def ask(q):
    return f'!(theory:dispatch Transport (quote {q}) 5000000 Check &code (quote {q}))\n'

def scope(t, x, y):
    return f'("Scope" ({x}. ("Scope" ({y}. ("M" {x} ("M" {y} {t}))))))'

a, b = '("A")', '("B")'
ctx = f'(z. {scope("z", "x", "y")})'
focus = f'(focus {a} {b} {ctx} {scope(a,"u","v")} {scope(b,"n","m")})'
dup = '(z. ("M" z z))'
worlds = '("Original") ("Image") ("Smaller")'
push = '("Push" ("Image") ("Push" ("Original") ("Here")))'
pull = '("Pull" ("Image") ("Pull" ("Smaller") ("Here")))'
def universal(t):
    return f'(uniform {worlds} {t} (x. (y. ("Cong" {t} x y {push}))))'

positive = [focus, '(path (r. ("M" ("B") r)))', universal(dup), universal(ctx)]
negative = [focus.replace("focus", "move"), f'(path {dup})', '(path (x. ("A")))',
            focus.replace(scope(b,"n","m"), scope("n","n","m")),
            focus.replace(scope(a,"u","v"), scope(a,"v","u").replace('"M" v', '"M" u')),
            universal(dup).replace('x y (', 'x x (')]
exact("scoped paths vs congruence", preamble + ''.join(map(ask, positive+negative)),
      ["[(Checked Transport)]"] * len(positive) + ["[(NotDerived Transport)]"] * len(negative))

# The receiver constructs its maps and goal afresh. Feed only the article
# back; the discovery command is not evaluated in the second process.
source = preamble + """!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
!(import-as! &self model-reading reading)
!(import-as! &self finite-memory mem)
!(import! &self observe)
""" + (ROOT / "examples/relay/observations/tower.metta").read_text()
producer, receiver = source.split("; Producer.\n")
base = producer + receiver.split("; Receiver.\n")[1]
routes = {}
for direction in ("Send", "Reflect"):
    line, = run(source + f"!(ring:produce &code {direction} (ring:maps))", 1)
    if not line.startswith("[(Route ") or "(derivation " not in line or not line.endswith(")]"):
        raise ValueError(line[:300])
    routes[direction] = line[1:-1]
bad_map = "(0 1 2 3 0 1 3 2)"
verify = base + f"""
!(bind! &go (quote {routes['Send']}))
!(bind! &back (quote {routes['Reflect']}))
!(ring:check (ring:maps))
!(ring:replay &code Send (ring:maps) &go)
!(ring:replay &code Reflect (ring:maps) &back)
!(ring:replay &code Reflect (ring:maps) &go)
!(bind! &wrong (let (Tower $x $p $y $q $z) (ring:maps) (Tower $x {bad_map} $y $q $z)))
!(ring:replay &code Send &wrong &go)
!(let (Route $m $e $p) &go (ring:replay &code Send &wrong (Route &wrong $e $p)))
!(let* (((Route $m $e $p) &go) ((Route $n $f $r) &back))
    (ring:replay &code Send (ring:maps) (Route $m $e $r)))
"""
exact("discharging the maps", verify, [
    "[(Transport (0 1 0 1 0 1 0 1))]", "[(Checked (InModel True))]",
    "[(Checked (InModel True))]", "[(Rejected premise)]", "[(Rejected tower)]",
    "[(Rejected first)]", "[(Rejected article)]",
])
