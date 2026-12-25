"""An external active line -> manual step -> search -> checked receipt.

This narrow adapter recognizes the fixed Horn fixture's resolution step.
Neither the status nor the two matched lines certify an inference. Relay
checks it against its own strict parse, then the recipient checks again.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
from runner import HERE, run

CNF = (HERE / "handoff.p").read_text()
PRE = """!(import-as! &self saturation gc)
!(import-as! &self model-reading reading)
!(import! &self observe)
!(import! &self why)
!(import! &self cnf)
!(import-as! &self lib_tptp tptp)
!(bind! &read (tptp:open-reader strict))
""" + f"!(bind! &problem (cnf:problem &read {json.dumps(CNF)}))\n" + """
!(bind! &sig (let (Problem $s $r) &problem $s))
!(bind! &roots (let (Problem $s $r) &problem $r))
!(bind! &goal (observe:ask branch1 &sig &roots () Entails (Pos (cnf.r cnf.a))))
"""


def active(binary):
    cmd = [binary, "--input_syntax", "tptp", "-t", "3", "-av", "off", "-s", "10",
           "-p", "tptp", "--show_active", "on"]
    result = subprocess.run(cmd, input=CNF, capture_output=True, text=True, timeout=20, check=True)
    if result.stderr:
        raise ValueError(result.stderr[:400])
    return result.stdout


def prefix(output):
    line, = re.findall(r"^\[SA\] active: \d+\. q\(a\) \[resolution (\d+,\d+)\]$", output, re.M)
    final, = re.findall(r"start Saturation\.(.*?)% SZS output end Saturation\.", output, re.S)
    if not re.search(r"cnf\(u\d+,axiom,\s*q\(a\)\)\.", final):
        raise ValueError("the derived unit did not survive")
    left, right = (int(x)-1 for x in line.split(","))
    return f"((Line (Resolve {left} 0 {right} 0) (Contextual 0 ((Pos (cnf.q cnf.a))))))"

def produce(lines):
    source = PRE + f"!(bind! &start (quote {lines}))\n" + """
!(bind! &both (let (Extended $ls $use) (mixed:submit &sig &roots &start (Resolve 4 0 2 0)) $ls))
!(bind! &pause (reading:from-prefix &goal &both 0 0))
!(let (Pending $q (Search $state)) &pause (Paused search))
!(bind! &seal (reading:resume-with &goal &pause gc:lightest 12 0))
!(let (Pending $q (Seal $ls)) &seal (Paused seal (size-atom $ls)))
!(bind! &article (reading:resume &goal &seal 0 5000000))
!(let $out &article $out)
"""
    start, stop, answer = run(source, 3)
    if (start, stop) != ("[(Paused search)]", "[(Paused seal 3)]"):
        raise ValueError((start, stop))
    if not answer.startswith("[(Evidence ") or not answer.endswith(")]"):
        raise ValueError(answer[:300])
    return answer[1:-1]


def receive(packet):
    # No proof search or article producer in this program.
    src = PRE + f"!(bind! &article (quote {packet}))\n" + """
!(observe:replay &goal &article 5000000)
!(observe:replay &goal &article 0)
!(let (Evidence $q (Proof $lines $end $a)) &article
    (observe:replay &goal (Evidence $q (Proof $lines 6 $a)) 5000000))
!(let (Evidence $q (Proof $ls $end $a)) &article
    (observe:replay &goal (Evidence $q (Proof (cdr-atom $ls) $end $a)) 5000000))
!(bind! &fresh (observe:ask branch2 &sig &roots () Entails (Pos (cnf.r cnf.a))))
!(observe:replay &fresh &article 5000000)
!(bind! &reduced (observe:ask branch2 &sig (cdr-atom &roots) () Entails (Pos (cnf.r cnf.a))))
!(let (Needs $missing $state)
      (why:revise &goal &article &reduced (Gone 0 1 2) 5000000)
   (Retired $missing))
!(bind! &model (Model 2 ((cnf.a (0)) (cnf.b (1)))
                   ((cnf.p (True False)) (cnf.q (True False)) (cnf.r (True False)))))
!(bind! &named (observe:ask branch1 &sig &roots () (In &model) (Pos (cnf.r cnf.a))))
!(bind! &table (Evidence &named (Table True 6)))
!(observe:replay &named &table 0)
!(let $question (observe:challenge &named &table)
   (observe:replay $question &article 5000000))
"""
    return run(src, 8)

EXPECTED = [
    "[(Checked Superposition)]", "[(Pending budget)]", "[(Rejected input)]",
    "[(Rejected input)]", "[(Rejected stale)]",
    "[(Retired ((Missing 5 (0)) (Missing 6 (5)) (Missing 7 (6))))]",
    "[(Checked (InModel True))]", "[(Checked Superposition)]",
]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--vampire", type=Path, help="capture a fresh saturation before independent replay")
    args = cli.parse_args()
    saved = (HERE / "handoff.sexp").read_text().strip()
    if args.vampire:
        output = active(args.vampire.resolve())
        packet = produce(prefix(output))
        print("live capture:", next(s for s in output.splitlines() if s.startswith("% Version:")))
    else:
        packet = saved
    verdicts = receive(packet)
    if verdicts != EXPECTED:
        raise ValueError(verdicts)
    print(f"mixed handoff: {len(packet.encode())} bytes; {len(verdicts)} responses, producer={bool(args.vampire)}")
