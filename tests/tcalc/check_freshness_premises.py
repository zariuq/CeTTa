#!/usr/bin/env python3
"""Check authored freshness and replay it on the instantiated subject."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


CASES = (
    ("shadowed", '"Pair"(a,"Lam"(^a."Var"(a)))', '"Ok"', "Apart"),
    ("free", '"Pair"(a,"Lam"(^b."Var"(a)))', '"Ok"', ""),
    ("different", '"Pair"(a,"Var"(b))', '"Ok"', "Apart"),
    ("constant", '"Pair"("Constant","Var"(b))', '"Ok"', ""),
    ("bound-name", '"Lam"(^a."Pair"(a,"Var"(b)))', '"Lam"(^a."Ok")', "Apart"),
    ("bound-occurs", '"Lam"(^a."Pair"(a,"Var"(a)))', '"Lam"(^a."Ok")', ""),
    ("bound-shadow", '"Lam"(^a."Pair"(a,"Lam"(^a."Var"(a))))', '"Lam"(^a."Ok")', "Apart"),
    ("bound-under", '"Lam"(^a."Pair"(a,"Lam"(^b."Var"(a))))', '"Lam"(^a."Ok")', ""),
    ("sibling", '"Lam"(^a."Lam"(^b."Pair"(a,"Var"(b))))', '"Lam"(^a."Lam"(^b."Ok"))', "Apart"),
    ("literal", '"Check"("Var"(b))', '"Ok"', "Literal"),
    ("literal-occurs", '"Check"("Var"(a))', '"Ok"', ""),
    ("each-fresh", '"CheckAll"(a,{"Lam"(^a."Var"(a)),"Var"(b)})', '"Ok"', "AllApart"),
    ("each-occurs", '"CheckAll"(a,{"Lam"(^a."Var"(a)),"Var"(a)})', '"Ok"', ""),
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
    module = Path(__file__).with_name("freshness_premises.module").resolve(strict=True)
    paths = {name: work / f"{name}.tcalc" for name, *_ in CASES}
    driver = work / "lower-freshness.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    goals = [Goal(name, "FreshnessPremises", "~>", source, target, 0, (label,), sort="Term")
             for name, source, target, label in CASES]
    driver.write_text("\n".join(imports + [lower_goal(goal, modules, paths[goal.name], module_path=module)
                                          for goal in goals]) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{name}")' for name, *_ in CASES
    ], output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    witnesses = {}
    for name, _, _, label in CASES:
        declarations, statement = paths[name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == 3 and declarations.count("(fresh ") == 3, declarations
        result = observe(paths[name]).splitlines()
        if not label:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (name, result)
            continue
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (name, result)
        assert f'"{label}" (at' in result[0] and "(fresh-proof)" in result[0], result[0]
        replay = write_goal(work, f"{name}-replay", declarations, statement, result[0])
        assert observe(replay).startswith("(proof checked "), (name, result[0])
        witnesses[name] = result[0]

    for invalid, valid in (("free", "shadowed"), ("constant", "different"), ("literal-occurs", "literal"),
                           ("each-occurs", "each-fresh"), ("bound-occurs", "bound-name"),
                           ("bound-under", "bound-shadow")):
        declarations, statement = paths[invalid].read_text().rstrip().rsplit("\n", 1)
        forged = write_goal(work, f"{invalid}-forged", declarations, statement, witnesses[valid])
        assert observe(forged).startswith("(proof invalid-witness "), invalid

    print("Freshness checks free and opened names, distinguishes shadowing and is rechecked on replay.")


if __name__ == "__main__":
    main()
