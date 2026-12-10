#!/usr/bin/env python3
"""Check ordered calls of the authored step in plain CeTTa."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


GOALS = (
    Goal("union", "RegexCore", "~>",
         '"rx:nullable"("rx:union"("rx:zero","rx:epsilon"))', '"rx:true"', 0,
         ("NULL-UNION", "NULL-ZERO", "NULL-EPSILON", "OR-FT"), sort="Bool"),
    Goal("repeat", "RegexCore", "~>",
         '"rx:nullable"("rx:union"("rx:epsilon","rx:epsilon"))', '"rx:true"', 0,
         ("NULL-UNION", "NULL-EPSILON", "OR-TT"), sort="Bool"),
    Goal("domain", "Peano", "~>",
         '"Pi"("App"("Lam"("Srt"("SortType"),^x.x),"Con"("c:zero")),^y.y)',
         '"Pi"("Con"("c:zero"),^y.y)', 0, ("PiDomain", "Beta"), sort="LFTerm"),
    Goal("body", "Peano", "~>",
         '"Pi"("Srt"("SortType"),^x."App"("Lam"("Srt"("SortType"),^y.y),x))',
         '"Pi"("Srt"("SortType"),^x.x)', 0, ("Beta",), sort="LFTerm"),
)
METTA = Goal(
    "if", "MeTTaCore", "~>",
    '"mc.eval"("mp.nil","nat.s"("nat.s"("nat.z")),"ma.if"("ma.bool"("bool.t"),'
    '"ma.nat"("nat.z"),"ma.nat"("nat.s"("nat.z"))))',
    '"mvs.cons"("ma.nat"("nat.z"),"mvs.nil")',
    0, ("EVAL-IF", "EVAL-BOOL", "EVAL-IF-T", "EVAL-NAT", "EVAL-IF-NIL", "VALS-APP-CONS"), sort="MVals",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--metta-core", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    goals = (*GOALS, METTA) if options.metta_core else GOALS
    counts = {"RegexCore": 26, "Peano": 5, "MeTTaCore": 356}
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in goals}
    driver = work / "lower-premises.metta"
    driver.write_text("\n".join(imports + [
        lower_goal(goal, modules, paths[goal.name],
                   module_path=options.metta_core.resolve(strict=True) if goal == METTA else None)
        for goal in goals
    ]) + "\n")
    lowered = [line for line in run(binary, driver).splitlines() if line.startswith("(lowered ")]
    assert lowered == [f'(lowered "{goal.name}")' for goal in goals], lowered
    witnesses = {}
    for goal in goals:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == counts[goal.module]
        result = run(binary, "--lang", "tcalc", "--profile", "budget=1000000", paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        offset = 0
        for label in goal.labels:
            offset = result[0].index(f'"{label}" (at', offset) + len(label)
        replay = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    declarations, statement, witness = witnesses["union"]
    evaluation = write_goal(work, "evaluate-union", declarations, '("rx:nullable" ("rx:union" ("rx:zero") ("rx:epsilon")))')
    answers = run(binary, "--lang", "tcalc", evaluation).splitlines()
    assert '(outcome ("rx:true"))' in answers and "(finished true)" in answers[-1], answers
    wrong = write_goal(work, "wrong-outcome", declarations, statement.replace('~> ("rx:true")', '~> ("rx:false")'))
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof refused ")
    assert witnesses["repeat"][2].count('"NULL-EPSILON" (at') == 2
    forged = write_goal(work, "forged-premise", declarations, statement,
                        witness.replace('"OR-FT" (at', '"OR-FF" (at'))
    assert run(binary, "--lang", "tcalc", forged).startswith("(proof invalid-witness ")
    example = '(step "Bool" ("rx:nullable" ("rx:zero")) ("rx:false") (witness (rewrite "NULL-ZERO" (at) ("rx:false"))))'
    other = '(step "Bool" ("rx:nullable" ("rx:epsilon")) ("rx:true") (witness (rewrite "NULL-EPSILON" (at) ("rx:true"))))'
    premise = witness.index("(premises ")
    assert example in witness[premise:], witness
    omitted = write_goal(work, "omitted-premise", declarations, statement, witness.replace(example, "", 1))
    assert run(binary, "--lang", "tcalc", omitted).startswith("(proof invalid-witness ")
    reordered = write_goal(work, "reordered-premises", declarations, statement,
                           witness.replace(f"{example} {other}", f"{other} {example}", 1))
    assert run(binary, "--lang", "tcalc", reordered).startswith("(proof invalid-witness ")
    assert run(binary, "--lang", "tcalc", "--profile", "budget=20", paths["union"]).startswith("(proof unfinished ")
    with_open = declarations + """
(rewrite Alternative
  (at "Bool" ("rx:nullable" ("rx:union" ("rx:zero") ("rx:epsilon"))) ~> ("rx:false") (when (relation Missing (sorts)))))
"""
    positive = write_goal(work, "partial-positive", with_open, statement)
    undecided = write_goal(work, "partial-unresolved", with_open,
                           statement.replace('~> ("rx:true")', '~> ("rx:false")'))
    assert "(proof proved " in run(binary, "--lang", "tcalc", positive)
    assert run(binary, "--lang", "tcalc", undecided).startswith("(proof unfinished ")

    choices = """(result-sort Pick T)
(result-sort A T)
(result-sort B T)
(result-sort Start T)
(result-sort Answer T)
(result-sort Need T)
(congruence Need 0 T)
(rewrite First (at T (Pick) ~> (A)))
(rewrite Second (at T (Pick) ~> (B)))
(rewrite Supply (at T (Need (B)) ~> (Answer)))
(rewrite Both (at T (Start) ~> $answer (when (step T (Pick) $x) (step T (Need $x) $answer))))
"""
    branch = write_goal(work, "backtrack", choices, "(prove T (Start) ~> (Answer))")
    result = run(binary, "--lang", "tcalc", branch).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Second" (at' in result[0], result
    replay = write_goal(work, "backtrack-replay", choices, "(prove T (Start) ~> (Answer))", result[0])
    assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")
    unordered = write_goal(work, "unbound-input", choices.replace(
        "(step T (Pick) $x) (step T (Need $x) $answer)", "(step T (Need $x) $answer) (step T (Pick) $x)",
    ), "(prove T (Start) ~> (Answer))")
    refused = subprocess.run([binary, "--lang", "tcalc", unordered], text=True, capture_output=True)
    assert refused.returncode != 0 and "uses variables from the left side or earlier premises" in refused.stderr

    recursion = """(result-sort Request T)
(result-sort Seed T)
(result-sort Derived T)
(rewrite Recursive (at T (Request) ~> (Derived) (when (step T (Request) (Seed)))))
"""
    claim = "(prove T (Request) ~> (Derived))"
    cycle = write_goal(work, "unsupported-cycle", recursion, claim)
    assert run(binary, "--lang", "tcalc", cycle).startswith("(proof refused ")
    grounded = write_goal(work, "grounded-recursion", recursion + "(rewrite Base (at T (Request) ~> (Seed)))", claim)
    result = run(binary, "--lang", "tcalc", grounded).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Base" (at' in result[0], result

    unbounded = """(result-sort Begin T)
(result-sort Ready T)
(result-sort Wait T)
(result-sort Next T)
(result-sort Z T)
(congruence Wait 0 T)
(congruence Next 0 T)
(rewrite Answer (at T (Begin) ~> (Ready)))
(rewrite Await (at T (Begin) ~> (Wait (Z)) (when (step T (Wait (Z)) (Ready)))))
(rewrite Grow (at T (Wait $x) ~> (Ready) (when (step T (Wait (Next $x)) (Ready)))))
"""
    positive = write_goal(work, "unbounded-positive", unbounded, "(prove T (Begin) ~> (Ready))")
    pending = write_goal(work, "unbounded-pending", unbounded, "(prove T (Begin) ~> (Wait (Z)))")
    assert "(proof proved " in run(binary, "--lang", "tcalc", "--profile", "budget=2000", positive)
    assert run(binary, "--lang", "tcalc", "--profile", "budget=2000", pending).startswith("(proof unfinished ")

    # A finite conversion can expose a firing while another premise keeps growing.
    converted_input = unbounded.replace("(rewrite Answer (at T (Begin) ~> (Ready)))", """
(result-sort Alternate T)
(equation Alias (at T (Begin) = (Alternate)))
(rewrite Answer (at T (Alternate) ~> (Ready)))
""")
    claim = "(prove T (Begin) ~> (Ready))"
    conversion = write_goal(work, "growing-premise-and-conversion", converted_input, claim)
    result = run(binary, "--lang", "tcalc", "--profile", "budget=2000", conversion).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Alias" (at' in result[0], result
    replay = write_goal(work, "growing-premise-conversion-replay", converted_input, claim, result[0])
    assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")

    raw = """(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort Entry T)
(result-sort Pass T)
(equation Alias (at T (A) = (B)))
(rewrite Fire (at T (B) ~> (C)))
(rewrite Gate (at T (Entry) ~> (Pass) (when (step T (A) (C)))))
"""
    claim = "(prove T (Entry) ~> (Pass))"
    response = write_goal(work, "converted-observation", raw, "(prove T (A) ~> (C))")
    assert "(proof proved " in run(binary, "--lang", "tcalc", response)
    unsatisfied = write_goal(work, "raw-premise", raw, claim)
    assert run(binary, "--lang", "tcalc", unsatisfied).startswith("(proof refused ")
    converted = write_goal(work, "converted-premise", raw, claim,
                           '(witness (rewrite "Gate" (at) (Pass) (premises (step T (A) (C) '
                           '(witness (forward "Alias" (at) (B)) (rewrite "Fire" (at) (C)))))))')
    assert run(binary, "--lang", "tcalc", converted).startswith("(proof invalid-witness ")

    print("Authored ordered calls, repeated premises, native binders, recursion and witness refusal passed.")


if __name__ == "__main__":
    main()
