#!/usr/bin/env python3
"""Relay solutions on the shared MM2 application and schema inputs.

Use the upstream data generators and independent oracles. A row is an
observation, not a claim that Relay implements another dialect's algorithm.
Several language-specific rows can have identical inputs and observations;
execute each distinct Relay program once and account for both numbers.
"""
from collections import Counter
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "benchmarks/mam_families"))
sys.path.insert(0, str(ROOT / "tests/tmetta"))
import app_panel as app
from check import bag


def fixed_point(data, clauses):
    # The quoted Transform source is separate from the caller's Space.
    rules = "(step every) (space set)\n" + clauses + "\n" + data
    return f'!(transform:outcomes {json.dumps(rules)} "")\n'


def program(problem):
    params, family = problem["params"], problem["family"]
    if family == "ancestor":
        shape, width, depth = (params[k] for k in ("shape", "width", "depth"))
        edges, start = app.ancestor_graph(shape, width, depth)
        edges.extend(app.unrelated_families(params["unrelated_facts"] // depth, depth))
        pattern = app.parent_pattern(params["layout"])
        return fixed_point(app.family_facts(edges, params["layout"]),
                           f"""(origin {start})
(transform parent (read (origin $c) {pattern}) (make (ancestor $c $p)))
(transform earlier (read (ancestor $start $c) {pattern}) (make (ancestor $start $p)))""")
    if family == "closure":
        _, edges = app.closure_graph(params["shape"], params["nodes"])
        return fixed_point(app.facts("edge", edges),
                           """(transform direct (read (edge $a $b)) (make (path $a $b)))
(transform hop (read (path $a $b) (edge $b $c)) (make (path $a $c)))""")
    if family == "arithmetic":
        return app.facts("record", app.arithmetic_records(params["records"])) + """
!(let (Row $index $x) (match &self (record $index $x) (Row $index $x))
      (result $index (% (+ (* $x $x) 7) 1000)))
"""
    if family == "sort":
        n = params["size"]
        array = " ".join(map(str, app.sort_input(n)))
        data = f"!(bind! &ordered (sort-atom (quote ({array}))))\n"
        if problem["role"] == "natural":
            return data + """!(sorted (foldl-atom (foldl-atom &ordered () $acc $x (cons-atom $x $acc))
    Nil $acc $x (Cons $x $acc)))
"""
        return data + "!(let $i (amb " + " ".join(map(str, range(n))) + ") (A $i (index-atom &ordered $i)))\n"
    if family == "grouped_count":
        observations, labels = app.tally_examples(params["examples"], params["columns"])
        data = app.facts("observed", observations) + app.facts("labelled", labels)
        columns = " ".join(f"c{i}" for i in range(params["columns"]))
        return data + f"""
(= (group-size $k $v $l)
   (count (reify (match &self (, (observed $k $e $v) (labelled $e $l)) $e))))
!(let* (($k (amb {columns})) ($v (amb YES NO)) ($l (amb YES NO))
        ($n (group-size $k $v $l)))
   (if (> $n 0) (tally $k $v $l $n) (fail)))
"""
    if family == "counter_machine":
        selectors = []
        vs = [f"$r{i}" for i in range(5)]
        state = "(Regs " + " ".join(vs) + ")"
        for i in range(5):
            store = " ".join(vs[:i] + ["$x"] + vs[i + 1:])
            selectors += [f"(= (read {i} {state}) {vs[i]})",
                          f"(= (write {i} $x {state}) (Regs {store}))"]
        done = " ".join(f"(register {i} {v})" for i, v in enumerate(vs))
        return app.counter_program_facts() + "\n".join(selectors) + f"""
(= (tick $i $rs) (let $op (match &self (program $i $op) $op) (do $op $i $rs)))
(= (do H $i {state}) (amb {done}))
(= (do (INC $j) $i $rs) (tick (+ $i 1) (write $j (+ (read $j $rs) 1) $rs)))
(= (do (DEC $j) $i $rs) (tick (+ $i 1) (write $j (- (read $j $rs) 1) $rs)))
(= (do (JZ $j $k) $i $rs) (tick (if (== (read $j $rs) 0) $k (+ $i 1)) $rs))
!(tick 0 (Regs 0 0 {params["register_value"]} 0 0))
"""
    raise ValueError(family)


def observe(problem, lines):
    kind = problem["family"]
    if kind in ("ancestor", "closure"):
        if (len(lines) != 1 or "(finished true)" not in lines[0] or
                "(cycle false)" not in lines[0] or lines[0].count("(outcome ") != 1):
            raise AssertionError(f"incomplete Transform closure: {lines[0][-240:] if lines else 'no result'}")
        tag = "ancestor" if kind == "ancestor" else "path"
        return Counter(re.findall(rf"\({tag} [\w]+ [\w]+\)", lines[0]))
    if kind == "sort" and lines[:1] == ["[()]"]:
        lines = lines[1:]
    if len(lines) != 1:
        raise AssertionError(f"expected a result bag, got {len(lines)}")
    return bag(lines[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="./cetta", type=Path)
    parser.add_argument("--scale", choices=["smoke", "measure"], default="smoke")
    parser.add_argument("--only", nargs="+", default=list(app.FAMILIES)[:6])
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--select", default=".")
    opts = parser.parse_args()
    binary = str(opts.binary.resolve())
    seen = {}
    failed = []
    total = 0
    for family in opts.only:
        for problem in app.FAMILIES[family](opts.scale):
            if not re.search(opts.select, problem["case"]):
                continue
            total += 1
            text = program(problem)
            code = text.encode("utf8")
            key = hashlib.sha256(code).hexdigest()
            expected = Counter(problem["expected"])
            if key in seen:
                if seen[key] != expected:
                    raise AssertionError(f"{problem['case']}: inconsistent row")
                continue
            seen[key] = expected
            print(f"{problem['case']} bytes={len(code)}", end=" ", flush=True)
            start = time.monotonic()
            try:
                with tempfile.NamedTemporaryFile(suffix=".metta") as file:
                    file.write(code)
                    file.flush()
                    run = subprocess.run([binary, "--lang", "relay", file.name], capture_output=True,
                                         timeout=opts.timeout, text=True)
                if run.returncode:
                    raise AssertionError((run.returncode, run.stderr[-250:]))
                actual = observe(problem, run.stdout.splitlines())
                if actual != expected:
                    raise AssertionError(("missing", list((expected-actual).items())[:3],
                                          "extra", str(list((actual-expected).items())[:3])[:150]))
                print(f"answers={sum(actual.values())} seconds={time.monotonic()-start:.3f}", flush=True)
            except (subprocess.TimeoutExpired, AssertionError) as error:
                print(f"FAIL {error}", flush=True)
                failed.append(problem["case"])
    if failed or not total:
        raise SystemExit(f"unqualified: {failed or 'no matching cases'}")
    print(f"PASS: {total} source rows; {len(seen)} distinct Relay programs")


if __name__ == "__main__":
    main()
