"""Cross the recorded Horn handoff into an independently written Lean problem.

The only proof payload entering Lean is a list of occurrence indices.
Check the returned intermediate claims against the fixed receiver too.
"""
import os
from pathlib import Path
import shlex
import subprocess
import sys
from runner import HERE
from check_handoff import EXPECTED, receive
sys.path.insert(0, str(HERE.parent))
from check_mixed_kernel import instruction, number, parse, require, seq

packet = (HERE / "handoff.sexp").read_text().strip()
require(receive(packet) == EXPECTED, "native replay")
tag, question, proof = parse(packet)
require(tag == "Evidence" and question == parse("""(Reading branch1
 (Signature ((cnf.a 0) (cnf.b 0)) ((cnf.p 1) (cnf.q 1) (cnf.r 1)))
 ((Contextual 0 ((Pos (cnf.p cnf.a))))
  (Contextual 1 (lam ((Neg (cnf.p (idx 0))) (Pos (cnf.q (idx 0))))))
  (Contextual 1 (lam ((Neg (cnf.q (idx 0))) (Pos (cnf.r (idx 0))))))
  (Contextual 0 ((Neg (cnf.r cnf.b)))))
 () Entails (Pos (cnf.r cnf.a)))"""), question)
kind, lines, end, _article = proof
require(kind == "Proof" and end == 7, (kind, end))
wanted = parse("""((Contextual 0 ((Pos (cnf.q cnf.a))))
                  (Contextual 0 ((Pos (cnf.r cnf.a)))) (Contextual 0 ()))""")
steps = []
for (line, rule, conclusion), expected in zip(lines, wanted, strict=True):
    require(line == "Line" and conclusion == expected, conclusion)
    require(rule[0] == "Resolve" and len(rule) == 5, rule)
    steps.append(instruction(rule))

code = f"""import Mettapedia.Validation.MeTTa.Relay.ObservationHandoff
open Mettapedia.Logic.LP.ClauseModels.Addressed
open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Validation.MeTTa.Relay.ObservationHandoff
def captured : List Instruction := {seq(steps)}
theorem replayCaptured : transcript alphabet query captured {number(end)}
    = some [[(true,q a)],[(true,r a)],[]] := by rfl
theorem refuteCaptured : refutes alphabet query captured = true := by decide +kernel
theorem withdrawn : transcript alphabet query.tail captured {number(end)} = none := by rfl
#print axioms replayCaptured
#print axioms refuteCaptured
#print axioms withdrawn
"""
cmd = shlex.split(os.environ.get("RELAY_LEAN_COMMAND", "lake env lean"))
proc = subprocess.run([*cmd, "-DwarningAsError=true", "--stdin"], text=True, timeout=180,
                      cwd=Path(os.environ["RELAY_LEAN_ROOT"]), input=code, capture_output=True)
require(not proc.stderr and proc.returncode == 0, (proc.stderr, proc.stdout))
for name in ("replayCaptured", "refuteCaptured", "withdrawn"):
    require(f"'{name}'" in proc.stdout, name)
    require("sorryAx" not in proc.stdout, proc.stdout)
print(proc.stdout, end="")
