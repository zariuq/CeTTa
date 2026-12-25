"""Translate the returned ground-child fragment into data for Lean's kernel.

No proof command, tactic or symbol spelling comes from the evidence.
The expected problem and vocabulary below are fixed by the reader.
"""
from argparse import ArgumentParser
from pathlib import Path
import subprocess

from check_mixed import selected_answer
from check_views import parse
from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
EMIT = """!(let (Imported $ls $end) (mixed:import &sig &roots decreasing &packet 5000000)
    (Transcript &sig (cl:pack &roots) $ls $end &other (cl:pack &new) &table))"""
EXPECTED = parse("""(Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (r 1)))""")
SYMBOLS = {n: n for group in EXPECTED[1:] for n, _ in group} | {"clauses::eq": "eq"}


def require(ok, item):
    if not ok:
        raise ValueError(f"Outside the requested replay fragment: {item!r}")


def number(n):
    require(type(n) is int and n >= 0, n)
    return str(n)


def seq(items):
    return "[" + ",".join(items) + "]"


def expr(t, width):
    name, *args = t if isinstance(t, tuple) else (t,)
    if name == "idx":
        i, = args
        require(int(number(i)) < width, t)
        return ".slot " + number(width - 1 - i)
    require(name in SYMBOLS, t)
    return f'.node "{SYMBOLS[name]}" ' + seq(expr(a, width) for a in args)


def row(packed, ground=False):
    tag, width, body = packed
    require(tag == "Contextual" and (not ground or width == 0), packed)
    for _ in range(int(number(width))):
        binder, body = body
        require(binder == "lam", binder)
    signs = {"Pos": "true", "Neg": "false"}
    ls = seq(f"({signs[pol]},{expr(lit, width)})" for pol, lit in body)
    return ls if ground else f"({width},{ls})"


def instruction(rule):
    def direction(d):
        return {"forward": "false", "backward": "true"}[d]

    match rule:
        case ("Super", ("either" | "decreasing"), a, i, d, b, j, path):
            return " ".join([".superpose", number(a), number(i), direction(d),
                             number(b), number(j), seq(map(number, path))])
        case ("Merge", a, i, d, j, e):
            return " ".join([".merge", number(a), number(i), direction(d),
                             number(j), direction(e)])
        case (op, *args) if op in ("Resolve", "Factor", "Delete"):
            return " ".join(["." + op.lower(), *map(number, args)])
    raise ValueError(rule)


def proof(rows, name, end):
    cmds, out = [], []
    for line, rule, claim in rows:
        require(line == "Line", line)
        cmds.append(instruction(rule))
        out.append(row(claim, ground=True))
    return f"""
def {name} : List Instruction := {seq(cmds)}
theorem {name}Verified :
    transcript alphabet (roots "a") {name} {number(end)} = some {seq(out)} := by rfl
theorem {name}Refutes : refutes alphabet (roots "a") {name} = true := by decide +kernel
theorem {name}Stale : transcript alphabet (roots "b") {name} {number(end)} = none := by rfl
#print axioms {name}Verified
#print axioms {name}Refutes
#print axioms {name}Stale
"""


def lean(data, response):
    tag, signature, roots, mixed, end, other, revised, table = data
    require((tag, signature, end) == ("Transcript", EXPECTED, 6), data)
    kind, context, original, lines, last = response
    require((kind, context, original, last) == ("Joined", signature, roots, end), response)
    require(lines[0] == mixed[0], lines)
    require(table == parse("""(Model 2 ((f (0 0)) (g (1 0)) (a (0)) (b (1)))
           ((p (False True)) (q (False False False False)) (t (True False)) (r (False False))))"""), table)
    return f"""import Mettapedia.Languages.MeTTa.Relay.ClauseTransport
namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.LP.ClauseModels.Addressed
namespace CrossCheck
set_option maxHeartbeats 1500000


def alphabet : Alphabet :=
  ⟨[("f",1),("g",1),("a",0),("b",0)], [("p",1),("q",2),("t",1),("r",1)]⟩

def roots (last : String) : Inputs :=
  [(1,[(true,.node "eq" [.node "f" [.slot 0],.node "g" [.slot 0]]),
       (true,.node "t" [.slot 0])]),
   (0,[(false,.node "p" [.node "f" [.node "a" []]])]),
   (0,[(true,.node "p" [.node "g" [.node "a" []]])]),
   (0,[(false,.node "t" [.node last []])])]


example : roots "a" = {seq(map(row, roots))} := by rfl
example : roots "b" = {seq(map(row, revised))} := by rfl
{proof(mixed, 'mixed', end)}
{proof(other, 'manual', end)}
{proof(lines, 'fromATP', end)}
def table : Diagram :=
  ⟨2,[("f",[0,0]),("g",[1,0]),("a",[0]),("b",[1])],
     [("p",[false,true]),("q",[false,false,false,false]),("t",[true,false]),("r",[false,false])]⟩
theorem changedModel : satisfies alphabet (roots "b") table = true := by decide +kernel
theorem oldFails : satisfies alphabet (roots "a") table = false :=
  incompatible _ _ _ _ mixedRefutes
#print axioms changedModel
#print axioms oldFails
#print axioms transcript_sound
#print axioms replayNode_move
#print axioms replayRows_move
#print axioms branch_refutes
#print axioms replayNode_store
#print axioms second_read
#print axioms article_store
#print axioms store_article
#print axioms satisfies_sound
#print axioms refutes_sound
end CrossCheck
end Mettapedia.Languages.MeTTa.Relay.ClauseArticle
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--lean-root", type=Path, required=True)
    opt = parser.parse_args()
    src = (ROOT / "examples/relay/mixed_proof.metta").read_text()
    run = Relay(opt.binary).execute(src + "\n" + EMIT, "--quiet")
    run.check_returncode()
    packet, = [s for s in run.stdout.splitlines() if s.startswith("[(Transcript ")]
    require(packet.endswith(")]"), packet)
    reader = Relay(opt.binary)
    joined = reader.execute(selected_answer(reader) + """
!(let (Imported $ls $end) (mixed:attach &sig &roots &prefix &selected &answer 5000000)
     (Joined &sig (cl:pack &roots) $ls $end))""", "--quiet")
    joined.check_returncode()
    reply, = [s for s in joined.stdout.splitlines() if s.startswith("[(Joined ")]
    require(reply.endswith(")]"), reply)
    code = lean(parse(packet[1:-1]), parse(reply[1:-1]))
    p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                       cwd=opt.lean_root, input=code, text=True, capture_output=True)
    print(p.stdout, end="")
    if p.stderr:
        print(p.stderr)
    p.check_returncode()
    audits = p.stdout.replace("\n", " ").split("depends on axioms: [")[1:]
    require(len(audits) == 21, audits)
    for result in audits:
        require({a.strip() for a in result.split("]")[0].split(",")} <=
                {"propext", "Classical.choice", "Quot.sound"}, result)
    print("PASS: mixed, merged ATP suffix and manual transcripts, changed premise and finite model in Lean")


if __name__ == "__main__":
    main()
