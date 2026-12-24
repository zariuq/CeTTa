#!/usr/bin/env python3
"""Run the same open computation through a diamond of theories and through both dialects."""

import argparse
import json
from pathlib import Path
import subprocess

from guest_derivations import execute, forms


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "tcalc_two_visits.metta"
MODULE = ROOT / "examples" / "TwoVisits.module"
PATH = ('(prove "Term" ("Under" (x. ("Under" (y. ("Pair" ("Request" x y) ("Request" x y)))))) '
        '~>* ("Under" (u. ("Under" (v. ("Pair" ("Done" u v) ("Done" u v)))))))')
JUDGMENT = '(derive finish ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed")))'


def invoke(binary, *args):
    return subprocess.run([binary, *args], cwd=ROOT, text=True, capture_output=True, check=True).stdout


def compile_and_check(binary, work):
    definitions, main = EXAMPLE.read_text().split("!(tv:check", 1)
    definitions = definitions.replace('"../lib/', '"lib/')
    target = work / "receiving.tcalc"
    # Turn the ticket provider's one step into two, via Red. The map
    # still carries paths but it no longer implements the ticket service.
    slow = work / "Slow.module"
    change = MODULE.read_text().replace("Enabled(Vocabulary())", '''Vocabulary()
    Equations { Wake . x:Term, y:Term |- "Request"(x,y) = "Job"(x,y); }
    Rewrites { Unlock . |- "Red"("Zero"()) ~> "Green"("Zero"()); }''')
    assert "Unlock" in change
    slow.write_text(change)
    receiver = json.dumps(str(slow))
    # The only action separating the two sides is on Other. It never occurs in the question.
    questions = [
        "!(tv:check" + main,
        f'!(gslt:rewrite-grades (gslt:check-transform-path-map ("examples/TwoVisits.module" "B") '
        f'({receiver} "C") LNil (tv:id) "budget=100000"))',
        f"""!(let $slow (stage {receiver} "C"
                 (relations (relation-step "mark" (sorts "Nat" ("Ticket" ("Zero")))
                  (from "Nat" 0) (to ("Ticket" ("Zero")) 1))))
                (gslt:check-transform-cone (tv:edge (tv:b) $slow (tv:id)) LNil 100000))""",
        "!(gslt:check-transform-cone (tv:square (tv:id)) LNil 150000)",
        "!(gslt:check-transform-cone (tv:edge (tv:b) (tv:c) (tv:split (operators) 2)) LNil 150000)",
        """!(let* (($q (tv:whole (tv:b)))
                   ($first (tv:one (tv:b)))
                   ($next (tv:edge (tv:b) (tv:c) (tv:split (operators) 1)))
                   ($before (tv:solve $first $q))
                   ($sent (gslt:transport-transform-family (fixed $first) $q $before $next LNil 150000)))
              (gslt:check-transform-family (postcompose (fixed $first) $next) $q $sent LNil 150000))""",
        f'''!(let (Ok (StageProgram $_ $_ $program)) (gslt:compile-probe-stage (tv:d) LNil)
                 (fs:write {json.dumps(str(target))} $program))''',
    ]
    outputs = invoke(binary, "--lang", "petta", "-e", definitions + "\n".join(questions)).splitlines()
    loaded, early, joint, paths, blocked, square, forged, carried, write = outputs
    assert paths == "paths" and blocked == '(TransportPending proper-step-image "Nat")', (paths, blocked)
    assert (loaded, early, write) == ("true", "(not-yet 1)", "()"), outputs
    assert 'the two routes give different syntax actions' in square, square
    assert 'the target does not replay the image of the rule' in forged, forged
    for result in (joint, carried):
        assert result.startswith("(Ok (together (prove ") and "(finish " in result, result
        for position in range(2):
            for name in ('forward "Wake"', 'rewrite "Admit"', 'rewrite "Release"'):
                assert f'({name} (at 0 0 0 0 {position})' in result, result
        assert '("Green" ("Zero"))' in result and '("Waiting" ^1 ^0)' in result, result
    print("Both occurrences and the judgment replay at D and after transport from B to C.")
    return target.read_text()


def control_programs(binary, program):
    def without(line):
        remaining = [row for row in program.splitlines() if not row.startswith(line)]
        assert len(remaining) == len(program.splitlines()) - 1
        return "\n".join(remaining)

    def proof(text, goal):
        return execute(binary, text, goal, 150000)

    # A path between equation representatives has two distinct uses
    # of Wake and no proper firing. The step question must fail.
    comparison = PATH.replace('"Done"', '"Job"')
    converted, status = proof(program, comparison)
    assert status.startswith("(proof proved ") and converted.count('"Wake"') == 2, status
    assert "(rewrite " not in converted and all(
        f"(at 0 0 0 0 {pos})" in converted for pos in (0, 1)), converted
    assert proof(program, comparison.replace("~>*", "~>"))[-1].startswith("(proof refused ")
    assert proof(program, comparison[:-1] + " " + converted + ")")[-1].startswith("(proof checked ")

    witness, verdict = proof(program, PATH)
    assert verdict.startswith("(proof proved "), verdict
    assert proof(program, PATH[:-1] + " " + witness + ")")[-1].startswith("(proof checked ")
    # Keep both endpoints and the derivation shape. Change only the selected site.
    for original, changed in [('(at 0 0 0 0 1)', '(at 0 0 0 0 0)'),
                              ('rewrite "Open"', 'rewrite "Closed"')]:
        forged = witness.replace(original, changed, 1)
        assert forged != witness
        assert proof(program, PATH[:-1] + " " + forged + ")")[-1].startswith("(proof invalid-witness ")
    for omitted in ['(equation "Wake"', '(rewrite "Open"', '(rewrite "Release"']:
        verdict = proof(without(omitted), PATH)[-1]
        assert verdict.startswith("(proof refused "), (omitted, verdict)


def outcomes(binary, program, lang, budget=150000):
    """The answers of both questions as the MeTTa evaluator receives them."""
    def ask(goal):
        text = json.dumps(program + "\n" + goal + "\n")
        return f'!(tcalc:outcomes {text} "budget={budget}")'

    body = invoke(binary, "--lang", lang, "-e", "\n".join(["!(import! &self tcalc)", ask(PATH), ask(JUDGMENT)])).split("\n", 1)[1]
    if lang == "he":
        body = body.strip()[1:-1].replace("]\n[", "\n")
    return forms(body)


def both_dialects(binary, program):
    for budget, path, judgment in [(150000, "proved", "answered"), (1, "unfinished", "incomplete")]:
        petta, he = (outcomes(binary, program, lang, budget) for lang in ("petta", "he"))
        assert petta == he, (petta, he)
        assert petta[0][-1][:2] == ("proof", path), petta[0][-1]
        assert petta[1][-1] == ("queried", "finish", judgment), petta[1][-1]
    print("Both dialects receive the same proofs, and a cut search is reported as such.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    binary = args.cetta.resolve()
    program = compile_and_check(binary, args.work.resolve())
    control_programs(binary, program)
    both_dialects(binary, program)


if __name__ == "__main__":
    main()
