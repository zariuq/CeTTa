#!/usr/bin/env python3
"""Interpret the original Rho allocation premise by an authored relation step."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


DEFINITION = '''(relation-step "FreshAtom" (sorts "World" "Name")
  (from "PoolRequest" "FreshAt" 0) (to "Name" 1))'''
FREE = '(LCons ("a" (tbase "Name")) (LCons ("b" (tbase "Name")) (LCons ("c" (tbase "Name")) LNil)))'


def pool(*names):
    tuples = "".join(f' (tuple ((Free "Name") {json.dumps(name)}))' for name in names)
    return f'(relation-table "PoolName" (sorts "Name"){tuples})'


def world(*names):
    result = '"World0"'
    for name in names:
        result = f'"WorldExtend"({result},{name})'
    return result


def config(held, process):
    return f'"Config"({world(*held)},{process})'


def body(channel, value):
    return f'"POutput"({channel},"PDrop"({value}))'


def restrict(binder, term):
    return f'"PNew"(^{binder}.{term})'


def allocation(name, held, process, fresh, result, *labels):
    return Goal(name, "FreshPool", "~>", config(held, process), config((*held, fresh), result),
                1, labels, sort="Configuration")


DOUBLE = restrict("x", restrict("y", body("x", "y")))
NEIGHBOR = '"POutput"("NQuote"("PZero"),"PZero")'
GOALS = (
    allocation("first-a", (), DOUBLE, "a", restrict("y", body("a", "y")), "Allocate", "PoolBase"),
    allocation("first-b", (), DOUBLE, "b", restrict("y", body("b", "y")), "Allocate", "PoolBase"),
    allocation("second-b", ("a",), restrict("y", body("a", "y")), "b", body("a", "b"),
               "Allocate", "PoolExtend", "PoolBase"),
    allocation("second-a", ("b",), restrict("y", body("b", "y")), "a", body("b", "a"),
               "Allocate", "PoolExtend", "PoolBase"),
    allocation("other-world", ("a", "c"), restrict("y", body("a", "y")), "b", body("a", "b"),
               "Allocate", "PoolExtend", "PoolBase"),
    allocation("parallel", (), '{"PNew"(^x."PDrop"(x)),' + NEIGHBOR + '}', "a",
               '{"PDrop"(a),' + NEIGHBOR + '}', "AllocatePar", "PoolBase"),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    module = Path(__file__).with_name("fresh_pool.module").resolve(strict=True)
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    driver = work / "lower-fresh-pool.metta"
    driver.write_text("\n".join(imports + [lower_goal(goal, modules, paths[goal.name], module_path=module, free=FREE)
                                          for goal in GOALS]) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in GOALS
    ], output

    def observe(path):
        # The inverse QuoteDrop equation also opens alternatives inside
        # every stored name. Retry only a fully spent search allowance.
        for budget in (100000, 1000000):
            trace = run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", path)
            if trace.strip() != f"(proof unfinished (work {budget}))":
                return trace
        return trace

    witnesses = {}
    for goal in GOALS:
        declarations, claim = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        context = f"{declarations}\n{pool('a', 'b')}\n{DEFINITION}"
        request = write_goal(work, f"{goal.name}-pool", context, claim)
        result = observe(request).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        witness = result[0]
        assert all(f'"{label}" (at' in witness for label in goal.labels), (goal.name, witness)
        replay = write_goal(work, f"{goal.name}-replay", context, claim, witness)
        assert observe(replay).startswith("(proof checked "), (goal.name, witness)
        witnesses[goal.name] = (declarations, claim, witness)

    declarations, claim, second = witnesses["second-b"]
    assert '(step (sorts "PoolRequest" "Name") ("FreshAt" ("WorldExtend" ("World0") ((Free "Name") "a")))' in second
    prefix, token, _ = second.partition("(premises ")
    _, _, other = witnesses["other-world"][2].partition("(premises ")
    assert token and other
    stale = write_goal(work, "other-world-proof", f"{declarations}\n{pool('a', 'b')}\n{DEFINITION}",
                       claim, prefix + token + other)
    assert observe(stale).startswith("(proof invalid-witness ")
    extended = write_goal(work, "extended-pool", f"{declarations}\n{pool('c', 'b', 'a')}\n{DEFINITION}", claim, second)
    assert observe(extended).startswith("(proof checked ")

    for name, old, atom, facts, expected in (
        ("reused", '("WorldExtend" ("World0") ((Free "Name") "a"))', 'a', pool('a', 'b'), "refused"),
        ("outside", '("World0")', 'c', pool('a', 'b'), "refused"),
        ("exhausted", '("WorldExtend" ("WorldExtend" ("World0") ((Free "Name") "a")) ((Free "Name") "b"))',
         'b', pool('a', 'b'), "refused"),
        ("duplicate-world", '("WorldExtend" ("WorldExtend" ("World0") ((Free "Name") "a")) ((Free "Name") "a"))',
         'b', pool('a', 'b'), "refused"),
        ("unavailable-pool", '("World0")', 'a', "", "unfinished"),
    ):
        context = f'''{declarations}
{facts}
{DEFINITION}
(result-sort Probe Availability)
(result-sort Available Availability)
(rewrite ProbePool (at Availability (Probe) ~> (Available)
  (when (relation "FreshAtom" (sorts "World" "Name") {old} ((Free "Name") "{atom}")))))'''
        probe = write_goal(work, name, context, '(prove Availability (Probe) ~> (Available))')
        assert observe(probe).startswith(f"(proof {expected} "), name

    wrong = DEFINITION.replace('(to "Name" 1)', '(to "Name" 0)')
    malformed = write_goal(work, "wrong-port", f"{declarations}\n{pool('a', 'b')}\n{wrong}", claim)
    declined = subprocess.run([binary, "--lang", "tcalc", malformed], text=True, capture_output=True)
    assert declined.returncode != 0 and "a projection must use each port at its declared sort" in declined.stderr

    print("The original Rho allocations replay through an authored relation step and the actual updated world.")


if __name__ == "__main__":
    main()
