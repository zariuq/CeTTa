#!/usr/bin/env python3
"""Replay authored steps whose premises introduce local binders."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


GOALS = (
    Goal("twice", "LocalPremises", "~>",
         '"Ask"(^x."App"("Lam"(^y.y),"App"("Lam"(^z.z),x)))',
         '"Answer"(^x.x)', 0, ("Twice", "Beta"), sort="Term"),
    Goal("weaken", "LocalPremises", "~>", '"Ready"', '"Answer"(^u."Lam"(^v.u))',
         0, ("Weaken", "Beta"), sort="Term"),
    Goal("confirm", "LocalPremises", "~>", '"Gate"', '"Ready"', 0, ("Confirm", "Beta"), sort="Term"),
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
    module = Path(__file__).with_name("local_premises.module").resolve(strict=True)
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    driver = work / "lower-local-premises.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    commands = [lower_goal(goal, modules, paths[goal.name], module_path=module) for goal in GOALS]
    scoped = work / "congruence.tcalc"
    commands.append(compile_theory(module, "ScopedCongruence", scoped))
    commands.append(f'!(gslt:compile-inferences {json.dumps(str(module))} "Escape" LNil)')
    leaving = work / "leave-scope.tcalc"
    commands.append(compile_theory(module, "EscapeResult", leaving))
    driver.write_text("\n".join(imports + commands) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [f'(lowered "{goal.name}")' for goal in GOALS], output
    assert output[-2].startswith("(gslt:invalid ") and '"Invalid"' in output[-2], output
    assert output[-1] == '(compiled "EscapeResult" 2 0)', output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    # The answer can leave its binder exactly when it is independent
    # of that binder. Both child reductions have a beta witness.
    rules = leaving.read_text()
    closed = '("Ask" (x. ("App" ("Lam" (z. z)) ("Ready"))))'
    dependent = closed.replace('("Ready")', 'x')
    claim = f'(prove "Term" {closed} ~> ("Ready"))'
    proof, verdict = observe(write_goal(work, "closed-return", rules, claim)).splitlines()
    assert verdict.startswith("(proof proved ") and '"LeaveScope" (at' in proof
    assert observe(write_goal(work, "replay-return", rules, claim, proof)).startswith("(proof checked ")
    leaked = claim.replace(closed, dependent)
    assert observe(write_goal(work, "stolen-return", rules, leaked, proof)).startswith("(proof invalid-witness ")
    answers = observe(write_goal(work, "no-escape", rules, f'(successors "Term" {dependent})')).splitlines()
    assert len(answers) == 1 and answers[0].startswith("(successors complete "), answers

    witnesses = {}
    for goal in GOALS:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == 4 and declarations.count("(scope (sorts ") == 4, declarations
        result = observe(paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert all(f'"{label}" (at' in result[0] for label in goal.labels), result[0]
        replay = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert observe(replay).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    declarations, statement, proof = witnesses["twice"]
    assert proof.count('(scope (sorts "Term")') == 2 and proof.count('"Beta" (at') == 2, proof
    assert '("Answer" (lam ^0))' in proof, proof
    escaped = write_goal(work, "escaped", declarations, statement,
                         proof.replace('("Answer" (lam ^0))', '("Answer" (lam ^1))', 1))
    rejected = subprocess.run([binary, "--lang", "tcalc", escaped], text=True, capture_output=True)
    assert rejected.returncode != 0 and "bound variable is outside its binder" in rejected.stderr
    malformed = declarations.replace('(scope (sorts "Term")', '(scope (sorts "Name" "Term")', 1)
    bad_scope = subprocess.run([binary, "--lang", "tcalc", write_goal(work, "bad-scope", malformed, statement)],
                               text=True, capture_output=True)
    assert bad_scope.returncode != 0 and "one abstraction for each local sort" in bad_scope.stderr

    declarations, statement, proof = witnesses["weaken"]
    assert '("Answer" (lam ("Lam" (lam ^1))))' in proof, proof
    captured = '(prove "Term" ("Ready") ~> ("Answer" (x. ("Lam" (y. y)))))'
    assert observe(write_goal(work, "captured", declarations, captured)).startswith("(proof refused ")
    wrong = write_goal(work, "wrong-owner", declarations, captured, proof.replace("(lam ^1)", "(lam ^0)"))
    assert observe(wrong).startswith("(proof invalid-witness ")

    declarations, statement, proof = witnesses["confirm"]
    assert '(scope (sorts "Name" "Term") (lam (lam (step "Term"' in proof, proof
    changed = write_goal(work, "changed-binders", declarations, statement,
                         proof.replace('(sorts "Name" "Term")', '(sorts "Term" "Name")'))
    assert observe(changed).startswith("(proof invalid-witness ")

    assert output[-3] == '(compiled "ScopedCongruence" 3 0)', output
    theory = scoped.read_text()
    y = '((Free "T") "y")'
    for name, body, expected, renamed, citation in (
        ("drop", '("F" x)', '(x. x)', '(z. z)', "Drop"),
        ("different", f'("G" x {y})', None, None, None),
        ("same", f'("G" {y} {y})', '(x. ("C"))', '(z. ("C"))', "Pair"),
    ):
        source = f'("Lam" (x. {body}))'
        successors = observe(write_goal(work, name, theory, f'(successors "T" {source})')).splitlines()
        assert successors[-1].startswith("(successors complete "), successors
        if expected is None:
            assert len(successors) == 1, successors
            continue
        [answer, _] = successors
        target = f'("Lam" {expected})'
        prefix = f'(successor {target} '
        assert answer.startswith(prefix) and '"LamCong" (at' in answer and f'"{citation}" (at' in answer, answer
        witness = answer[len(prefix):-1]
        claim = f'(prove "T" {source} ~> {target})'
        replay = write_goal(work, name + "-successor", theory, claim, witness)
        assert observe(replay).startswith("(proof checked "), answer
        alpha_claim = f'(prove "T" {source} ~> ("Lam" {renamed}))'
        alpha_replay = write_goal(work, name + "-alpha-successor", theory, alpha_claim, witness)
        assert observe(alpha_replay).startswith("(proof checked "), answer

    print("Authored local binders open, return and replay at their declared sorts.")


if __name__ == "__main__":
    main()
