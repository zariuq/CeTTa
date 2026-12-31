#!/usr/bin/env python3
"""Check typed conversion, shared derivations and the arithmetic of the current Lean definitions."""

import argparse
from pathlib import Path
import re

from check_lean_gslt import check_root, compile_views
from guest_derivations import display, execute, forms
from lean_course import Checker
from lean_literal_claims import statements


def replay(binary, theory, goal, proof, budget, *, valid=True):
    request = f"(read-judgment {proof} (conclusion {goal}))"
    [reply] = execute(binary, theory, request, budget)
    if valid:
        check_root(reply, goal)
    else:
        assert reply == "(judgment-proof invalid)", (goal, reply[:250])


def controls(binary, program, work, budget):
    prop = '("lean:sort" ("lean:zero"))'
    type0 = '("lean:sort" ("lean:succ" ("lean:zero")))'
    ident = f'("lean:lam" {type0} (x. x))'
    applied = f'("lean:app" {ident} {prop})'
    labels = re.findall(r"^\(infer (\S+)", program, re.M)

    def derives(a, b, ty):
        goal = f"(eq {a} {b} {ty})"
        query = f"(derive {goal} (shared))"
        for _ in range(3):
            assert execute(binary, program, query, 1) == ["(queried eq incomplete)"]
        answer = execute(binary, program, query, budget)
        assert answer[-1] == "(queried eq answered)", answer[-1]
        proofs = [line for line in answer if line.startswith("(derivation ")]
        assert proofs
        for proof in proofs:
            replay(binary, program, goal, proof, budget)
            replay(binary, program, f"(eq {a} {b} {prop})", proof, budget, valid=False)
        return goal, forms(proofs[0])[0]

    goal, tree = derives(prop, prop, type0)
    beta, reduction = derives(applied, prop, type0)
    assert labels[int(reduction[-1][2])] == "Beta"
    head, sequent, rule, fresh, parents, reads, members = reduction[-1]
    assert len(parents) == 3 and parents[1] != parents[2]
    exchanged = head, sequent, rule, fresh, (parents[0], parents[2], parents[1]), reads, members
    replay(binary, program, beta, display((*reduction[:-1], exchanged)), budget, valid=False)

    # A cached proof must be checked again against the actual rules and expected conclusion.
    _, app = derives(applied, applied, type0)
    assert labels[int(app[-1][2])] == "App"
    proposal = work / "application.receipt"
    proposal.write_text(display(app))
    replay(binary, program, f"(eq {applied} {applied} {type0})", proposal.read_text(), budget)
    other = program.replace('(eq $a $c $A) ---', '(eq $a $c $f) ---', 1)
    assert other != program
    replay(binary, other, f"(eq {applied} {applied} {type0})", proposal.read_text(), budget, valid=False)
    head, sequent, rule, fresh, parents, reads, members = app[-1]
    bad = head, sequent, str(labels.index("Conv")), fresh, parents, reads, members
    replay(binary, program, f"(eq {applied} {applied} {type0})", display((*app[:-1], bad)), budget, valid=False)

    # Each transitivity step has two occurrences of the very same earlier proof.
    nodes = list(tree)
    head, sequent, _, fresh, _, reads, members = nodes[-1]
    first = len(nodes)
    for _ in range(1280):
        prior = str(len(nodes) - 2)
        nodes.append((head, sequent, str(labels.index("Trans")), fresh, ("parents", prior, prior), reads, members))
    packed = display(tuple(nodes))
    assert len(forms(packed)[0]) == first + 1280
    replay(binary, program, goal, packed, budget)
    edited = list(nodes)
    node = edited[first + 640]
    edited[first + 640] = (*node[:4], ("parents", "1", node[4][2]), *node[5:])
    replay(binary, program, goal, display(tuple(edited)), budget, valid=False)
    print("Typed application, beta, changed environment, swapped premises and 1280 shared transitivity steps")


def shifts(binary, program, budget):
    """Distinguish a policy that selects one answer from all answers of the same clauses."""
    mode = next(line for line in program.splitlines() if line.startswith("(mode gives "))
    assert mode.endswith(" (first supplied))")
    exhaustive = program.replace(mode, mode.removesuffix(" (first supplied))") + ")")
    zero = '("Zero")'
    one = f'("Odd" {zero})'
    two = f'("Even" {one})'
    huge = '("Even" ' * 64 + one + ")" * 64
    for a, b, result, wrong in ((zero, huge, zero, one), (one, one, two, zero)):
        for version in (program, exhaustive):
            correct = f'(gives ("ShiftLeft") {a} {b} {result})'
            changed = f'(gives ("ShiftLeft") {a} {b} {wrong})'
            answers = execute(binary, version, f"(derive {correct} (shared))", budget)
            assert answers[-1] == "(queried gives answered)", answers[-1]
            [proof] = [s for s in answers if s.startswith("(derivation ")]
            for claim, ok in ((correct, True), (changed, False)):
                [checked] = execute(binary, version, f"(read-judgment {proof} (conclusion {claim}))", budget)
                assert checked.startswith("(judgment-proof checked " if ok else "(judgment-proof invalid)"), checked[:200]
            negative = execute(binary, version, f"(derive {changed} (shared))", budget)
            if version == exhaustive:
                assert negative == ["(queried gives refused)"], negative[-1]
            else:
                assert negative in (["(queried gives refused)"], ["(queried gives undecided)"]), negative[-1]
    print("Zero shifted by 2^64 and one shifted by one, both complete and first-answer policies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--budget", type=int, default=4000000)
    parser.add_argument("--operation", action="append")
    args = parser.parse_args()
    module = args.module.resolve(strict=True)
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    synthesize, _ = compile_views(binary, module, work)
    controls(binary, synthesize, work, args.budget)
    build = module.parents[3] / "lean/mettapedia"
    checker = Checker(binary, work, args.lean, build)
    shifts(binary, checker.program.read_text(), args.budget)
    text = Path(__file__).with_name("lean_typed_calls.lean").read_text()
    text += "\nnamespace CallExamples\n" + "\n".join(statements(build, args.operation)) + "\nend CallExamples\n"
    roots = ["CallExamples." + n for n in re.findall(r"^(?:def|theorem) (\w+)", text, re.M)]
    assert len(set(roots)) == len(roots)
    checker.inventory("TypedCalls", text, roots)
    checker.check_inventory(roots, [])
    print(len(roots), "typed declarations, including local conversion and literal operation equations")


if __name__ == "__main__":
    main()
