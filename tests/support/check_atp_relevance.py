#!/usr/bin/env python3
"""Compare the compiled SInE rules with D0 and an independent layer expansion."""
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol, parse_sexprs

PROGRAM = ROOT / "examples/atp/relevance.metta"


def closure(rows, goals, depth, tolerance):
    mentions = {}
    for i, symbols in enumerate(rows):
        for s in set(symbols):
            mentions.setdefault(s, set()).add(i)
    triggers = {}
    for i, symbols in enumerate(rows):
        limit = min(len(mentions[s]) for s in symbols) * tolerance
        for s in symbols:
            if len(mentions[s]) <= limit:
                triggers.setdefault(s, set()).add(i)
    wave = set(goals)
    answer = {(i, 0) for i in wave}
    for d in range(1, depth + 1):
        wave = {j for i in wave for s in rows[i] for j in triggers.get(s, ())}
        answer.update((i, d) for i in wave)
    return answer


def layers(binary, work):
    # Repeated symbols contribute once per clause. Each unique predicate
    # shape labels one input. Avoid variants and preserve all IDs.
    randoms = random.Random(37)
    rows = [("a", "a", "b"), ("b", "c"), ("c", "d"), ("d", "a"),
            ("q", "r"), ("r", "q"), ("q", "q")]
    for n in (12, 32, 96):
        while len(rows) < n:
            triple = tuple(f"p{randoms.randrange(19)}" for _ in range(3))
            if triple not in rows:
                rows.append(triple)
    facts = " ".join("(" + " ".join(f"(pos {s})" for s in fields) + ")" for fields in rows)
    goals = (0, 7, 11)
    tests = [(0, 1), (2, 1), (4, 1), (4, 2)]
    queries = " ".join(f"(depths $p $kb (0 7 11) {d} {k})" for d, k in tests)
    text = f"""
(= (depths $p $kb $goals $d $k)
   (let (Focus $out) (focus:compute $p $kb $goals $d $k 1000)
      (collapse (match $out (Depth $i $j) ($i $j)))))
!(let* (($p (focus:prepare)) ($kb (gc:start oldest ({facts})))) (Layers {queries}))
"""
    [result] = parse_sexprs(invoke(binary, work, text))
    if result[0] != Symbol("Layers") or len(result) != len(tests) + 1:
        raise ValueError(str(result)[:160])
    for (depth, tolerance), values in zip(tests, result[1:]):
        expected = closure(rows, goals, depth, tolerance)
        if len(values) != len(expected) or set(values) != expected:
            raise AssertionError((depth, tolerance, set(values) ^ expected))
    print("PASS: rare triggers, repeated symbols, cycles and depth on 96 clauses")


def invoke(binary, work, program):
    source = work / "run.metta"
    source.write_text(f"!(import! &self {json.dumps(str(PROGRAM))})\n" + program)
    r = subprocess.run([binary, "--lang", "petta", "--profile", "extended", source],
                       check=True, text=True, capture_output=True, cwd=ROOT)
    if r.stderr or not r.stdout.startswith("true\n"):
        raise RuntimeError((r.stdout[:200], r.stderr[:200]))
    return r.stdout[5:].strip()


def controls(binary, work):
    # One program is read from the language Space and consumed both ways.
    text = r'''
!(let* (($compiled (focus:prepare))
        ((Sine $l $p $_rules) $compiled)
        ($g (new-space))
        ($_a (add-atom $g (Seed 4)))
        ($_b (add-atom $g (Seed 4)))
        ($_c (add-atom $g (Has 4 20)))
        ($_d (add-atom $g (Trigger 20 1)))
        ($_e (add-atom $g (Succ 0 1)))
        ((Focus $ref) (focus:reference $compiled $g 100000))
        ($ordinary (collapse (match $ref (Depth $i $d) ($i $d))))
        ((DltComplete $s $outputs) (dlt:run $l $p $g 100))
        ($fast (collapse (match $s (D0 "Depth" $i $d) ($i $d))))
        ($short (dlt:run $l $p $g 0))
        ($_mut (add-atom &self (= (edited) yes)))
        ($_new (add-atom $g (Seed 8)))
        ((DltComplete $t $_o) (dlt:run $l $p $g 100))
        ($again (collapse (match $t (D0 "Depth" $i $d) ($i $d))))
        ($originals (collapse (match $g (Seed 4) kept)))
        ($_bad (add-atom $g (Seed 2.3)))
        ($bad (dlt:run $l $p $g 100))
        ($cmp (lang:compile $l r#"
.decl A(i:number)
.decl B(i:number)
.input A
.output B
B(X) :- A(X), X > 0.
"#))
        ($other (dlt:run $l $cmp (new-space) 100)))
  (Results $ordinary $fast $short $again $originals $bad $other))
'''
    [(tag, ordinary, fast, short, again, originals, bad, other)] = parse_sexprs(invoke(binary, work, text))
    wanted = [(1, 1), (4, 0)]
    if (tag != Symbol("Results") or sorted(ordinary) != wanted or sorted(fast) != wanted
            or sorted(again) != wanted + [(8, 0)] or short != Symbol("DltFuelExhausted")
            or originals != (Symbol("kept"),) * 2 or bad != Symbol("DltOutside") or other != bad):
        raise AssertionError((ordinary, fast, short, again, originals, bad, other))
    print("PASS: independent D0 closure, new input, live recompile, invalid fields and short budget")


def search(binary, work):
    fixture = work / "problem.p"
    fixture.write_text("".join(f"cnf(unused{i},axiom,noise{i}(d)).\n" for i in range(8)) +
                       "cnf(start,axiom,seed(a)).\ncnf(extra,axiom,bud(a)).\n"
                       "cnf(goal,negated_conjecture,~seed(a)|~bud(a)).\n")
    twin = work / "twin.p"
    twin.write_text(fixture.read_text().replace("~bud(a)", "~bud(b)"))
    test, sat = (json.dumps(str(f)) for f in (fixture, twin))
    eq = json.dumps(str(ROOT / "tests/atp/problems/superposition_unit.p"))
    text = f"""
(= (goals $file)
   (let* (((fo-resolution:problem $_s $cs) (gct:problem $file TPTP:NoLibraryRoot))
          ($plain (gcc:input-forms (gcc:inputs optimized $cs)))
          ($kb (gc:start oldest $plain)))
     (feat:goals $kb $cs)))
!(goals {test})
!(let* (($kb (gc:start oldest (((neg p) (neg q)) ((pos p))))))
    (feat:goals $kb (fo-resolution:clauses-nil)))
!(guide:case oldest {test} 64)
!(let $p (focus:prepare)
    (Runs (focus:case $p 100 {test} 64)
          (focus:case $p 100 {sat} 64)
          (focus:case $p 100 {eq} 64)
          (focus:case $p 0 {test} 64)))
"""
    out = invoke(binary, work, text)
    match = re.fullmatch(r"\(10\)\n\(0\)\n\(Report oldest (\d+) checked\)\n"
                         r"\(Runs \(Report focused (\d+) checked\) "
                         r"\(Report focused \d+ saturated\) \(Report focused \d+ checked\) "
                         r"\(Report focused 0 \(Incomplete DltFuelExhausted\)\)\)", out)
    if not match or int(match[2]) >= int(match[1]):
        raise RuntimeError(out[:320])
    print("PASS: non-unit goal, all-negative fallback, equality and satisfiable twin")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="cetta-focus-") as directory:
        for check in (layers, search, controls):
            check(Path(sys.argv[1]).resolve(), Path(directory))
