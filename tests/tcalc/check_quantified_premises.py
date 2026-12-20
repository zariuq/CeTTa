#!/usr/bin/env python3
"""Check quantified premises and replay their ordered member proofs."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


GOALS = (
    Goal("members", "QuantifiedPremises", "~>", '"Check"({"Pass"("A"), "Pass"("B"), "Pass"("A")})',
         '"Ok"', 0, ("All", "Visit"), sort="Term"),
    Goal("empty", "QuantifiedPremises", "~>", '"Check"({})', '"Ok"', 0, ("All",), sort="Term"),
    Goal("under", "QuantifiedPremises", "~>", '"Under"(^x.{"Pass"(x), "Pass"("A")})',
         '"Ok"', 0, ("AllUnder", "Visit"), sort="Term"),
    Goal("shadow", "QuantifiedPremises", "~>", '"Keep"("A", {"Pass"("B")})',
         '"A"', 0, ("Shadow", "Visit"), sort="Term"),
    Goal("nested", "QuantifiedPremises", "~>", '"Nested"({"Pass"("A"), "Pass"("B")})',
         '"Ok"', 0, ("Twice", "Visit"), sort="Term"),
    Goal("set", "QuantifiedPremises", "~>", '"Distinct"(#{"Pass"("A"), "Pass"("B"), "Pass"("A")})',
         '"Ok"', 0, ("AllDistinct", "Visit"), sort="Term"),
    Goal("vector", "QuantifiedPremises", "~>", '"Ordered"(["Pass"("B"), "Pass"("A"), "Pass"("B")])',
         '"Ok"', 0, ("AllOrdered", "Visit"), sort="Term"),
    Goal("missing-member", "QuantifiedPremises", "~>", '"Check"({"Pass"("A"), "B"})',
         '"Ok"', 0, (), sort="Term"),
    Goal("wrong-shadow", "QuantifiedPremises", "~>", '"Keep"("A", {"Pass"("B")})',
         '"B"', 0, (), sort="Term"),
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
    module = Path(__file__).with_name("quantified_premises.module").resolve(strict=True)
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    driver = work / "lower-quantified-premises.metta"
    driver.write_text("\n".join(imports + [lower_goal(goal, modules, paths[goal.name], module_path=module)
                                          for goal in GOALS]) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in GOALS
    ], output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    witnesses = {}
    for goal in GOALS:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == 7 and declarations.count("(each ") == 7, declarations
        result = observe(paths[goal.name]).splitlines()
        if not goal.labels:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (goal.name, result)
            continue
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert all(f'"{label}" (at' in result[0] for label in goal.labels), result[0]
        replay = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert observe(replay).startswith("(proof checked "), (goal.name, result[0])
        witnesses[goal.name] = (declarations, statement, result[0])

    assert witnesses["empty"][2].count("(each-proof)") == 1
    assert witnesses["nested"][2].count("(each-proof ") == 3
    assert witnesses["under"][2].count('(scope (sorts "Term")') == 2
    assert witnesses["set"][2].count('"Visit" (at') == 2
    vector = witnesses["vector"][2]
    assert vector.count('"Visit" (at') == 3
    assert vector.index('(step "Term" ("Pass" ("B"))') < vector.index('(step "Term" ("Pass" ("A"))')
    declarations, statement, proof = witnesses["members"]
    assert proof.count('"Visit" (at') == 3, proof
    missing = write_goal(work, "incomplete-proof", declarations, statement,
                         proof[:proof.index("(each-proof ")] + "(each-proof))))")
    assert observe(missing).startswith("(proof invalid-witness ")
    different = write_goal(work, "wrong-member-proof", declarations, statement, proof.replace('("B")', '("A")'))
    assert observe(different).startswith("(proof invalid-witness ")
    assert '(step "Term" x $!x_0)' in declarations
    hidden = write_goal(work, "escaped-local", declarations.replace('~> ("Ok") (when (each',
                         '~> $!x_0 (when (each', 1), statement)
    rejected = subprocess.run([binary, "--lang", "tcalc", hidden], text=True, capture_output=True)
    assert rejected.returncode != 0 and "bound by its left side and premises" in rejected.stderr, rejected.stderr

    print("Quantified premises preserve scope, bag occurrences, set equality and vector order in replay.")


if __name__ == "__main__":
    main()
