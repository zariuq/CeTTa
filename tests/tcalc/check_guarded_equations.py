#!/usr/bin/env python3
"""Read and replay conditions of equations from an authored module."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_contextual_gslt import run
from check_declared_equations import write_goal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    module = Path(__file__).with_name("guarded_equations.module").resolve(strict=True)
    source = work / "guarded-equations.tcalc"
    wrong_module = work / "wrong-scope.module"
    checked_source = work / "guarded-judgments.tcalc"
    authored = module.read_text()
    assert authored.count("scopedStep([Term]") == 1
    wrong_module.write_text(authored.replace("scopedStep([Term]", "scopedStep([Ticket]"))
    driver = work / "lower-guarded-equations.metta"
    open_pool = '("Want" ("Cells" ("Open") ("B")))'
    hidden_pool = '("Want" ("Cells" ("Hidden" ("A")) ("B")))'
    symmetric_pool = f'(prove "Term" {open_pool} = {hidden_pool})'
    # Disclose checks the input's sort after the Inspect step.
    inspect = ('(premises (step (sorts "Reading" "Ticket") ("Inspect" ("A")) ("Pass") '
               '(witness (rewrite "InspectA" (at) ("Pass")))) (inhabitant ("A")))')
    # The source of a symmetry is the normalized Hidden pool. Its
    # selected member moves after the constructor rename in Repaint.
    symmetric_witness = ('(witness (symmetry ("Want" ("Cells" ("B") ("Hidden" ("A")))) '
                         f'(forward "Disclose" (at 0 1) ("Want" ("Cells" ("B") ("Open"))) {inspect})))')
    driver.write_text(f'''!(import! &self {json.dumps(str(lib))})
!(case (gslt:compile-inferences {json.dumps(str(module))} "" LNil)
   (((Compiled $rules $frames $text)
      (let $saved (fs:write {json.dumps(str(source))} $text) (compiled $rules $frames)))
    ($bad $bad)))
!(case (gslt:compile-inferences {json.dumps(str(wrong_module))} "" LNil)
   (((Compiled $rules $frames $text) unexpected-compile)
    ($bad scope-refused)))
!(case (gslt:compile-inferences {json.dumps(str(module))} "Checked" LNil)
   (((Compiled $rules $frames $text)
      (let $saved (fs:write {json.dumps(str(checked_source))} $text) (compiled-checks $rules $frames)))
    ($bad $bad)))
!(let* (((CompiledRoute $map $before $after)
          (gslt:compile-inference-route {json.dumps(str(module))} "" "Repaint" LNil))
         (($witness (proof proved (work $w))) (gslt:run-stage-goal $before {symmetric_pool} "")))
   (gslt:transport-transform-proof (CompiledRoute $map $before $after)
     (prove "Term" {open_pool} = {hidden_pool} $witness) ""))
!(let $route (gslt:compile-inference-route {json.dumps(str(module))} "" "Repaint" LNil)
   (gslt:transport-transform-proof $route
     (prove "Term" {open_pool} = {hidden_pool} {symmetric_witness}) ""))
''')
    output = run(binary, driver).splitlines()
    assert "(compiled 6 0)" in output, output
    assert "(compiled-checks 10 0)" in output, output
    assert "scope-refused" in output and "unexpected-compile" not in output, output
    directed, transported = [line for line in output if line.startswith('(Transported (prove "Expr"')]
    assert '(reverse "Disclose" (at 0 1)' in directed and '"InspectA"' in directed, directed
    assert '(symmetry ' in transported and '(forward "Disclose" (at 0 0)' in transported, transported
    program = source.read_text()
    equations = [line for line in program.splitlines() if line.startswith("(equation ")]
    assert len(equations) == 6 and all("(when " in line for line in equations), equations
    provider = '(relation-table "Permitted" (sorts "Term") (tuple ("A")))\n'

    def checked_query(name, left, right):
        body = checked_source.read_text() + provider
        path = work / f"judgment-{name}.tcalc"
        path.write_text(body + f"\n(query {name} {left} {right})\n")
        trace = run(binary, "--lang", "tcalc", path).splitlines()
        assert trace[-1] == f"(queried {name} answered)", trace
        claims = [match.groups() for line in trace if
                  (match := re.fullmatch(r"\(evidence (\d+) prove \(parents\) \(proof (.+)\)\)", line))]
        for number, claim in claims:
            replay = work / f"judgment-{name}-{number}-replay.tcalc"
            replay.write_text(body + f"\n(read-proof {claim})\n")
            assert run(binary, "--lang", "tcalc", replay).splitlines()[-1].startswith("(proof checked "), trace
        return claims, trace

    [(number, claim)], trace = checked_query("repeatedProof", '("Open")', '("Hidden" ("A"))')
    assert any(f'Twice (parents {number} {number})' in line for line in trace), trace
    assert '(reverse "Disclose"' in claim and '"InspectA"' in claim, claim
    [(_, claim)], _ = checked_query("transition", '("Yield")', '("Hidden" ("A"))')
    # The step can end by reversing the equation directly or by
    # symmetry of the forward derivation. Both cite the same inspection.
    inverse = ('(reverse "Disclose"' in claim or
               '(symmetry ("Hidden" ("A")) (forward "Disclose"' in claim)
    assert '(rewrite "Emit"' in claim and inverse and '"InspectA"' in claim, claim
    [(first, source_claim), (second, target_claim)], trace = checked_query("scopedProof", '("Open")', '("Hidden" ("A"))')
    assert first != second and source_claim == target_claim, trace
    assert any(f'AcrossContexts (parents {first} {second})' in line for line in trace), trace

    def observe(name, goal, witness=None, *, declarations=None, budget=100000):
        path = write_goal(work, name, declarations if declarations is not None else program + provider, goal, witness)
        return run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", path).splitlines()

    def wrong_template(name, declarations, goal):
        path = write_goal(work, name, declarations + provider, goal, None)
        result = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
        assert result.returncode and "incompatible sorts in the contextual template for Under" in result.stderr, result

    constant_body = '(prove "Term" ("Left" (a. ("Tagged" ("A")))) = ("Right" (b. ("Tagged" ("A")))))'
    _, checked = observe("ignores-correctly-typed-argument", constant_body)
    assert checked.startswith("(proof proved "), checked
    wrong_template("wrong-scope-sort", program.replace('(scope (sorts "Term")', '(scope (sorts "Ticket")'), constant_body)
    wrong_template("wrong-argument-from-earlier-premise", program.replace('(@apply $p x0)', '(@apply $p $ticket)').replace(
        '(when (scope (sorts "Term")', '(when (step (sorts "Reading" "Ticket") ("Inspect" ("A")) $ticket) (scope (sorts "Term")'),
        constant_body)

    two = program.replace('(Arrow "Term" "Term")', '(Arrow "Term" (Arrow "Ticket" "Term"))')
    two = two.replace('(x. (@apply $p x))', '(x. (t. (@apply $p x t)))')
    two = two.replace('(scope (sorts "Term") (x0. (step "Term" ("TestBody" (@apply $p x0)) ("Accepted"))))',
                      '(scope (sorts "Ticket" "Term") (t. (x. (step "Term" ("TestBody" (@apply $p x t)) ("Accepted")))))')
    permuted_scope = '(prove "Term" ("Left" (a. (b. ("Tagged" a)))) = ("Right" (x. (y. ("Tagged" x)))))'
    witness, status = observe("permuted-scope", permuted_scope, declarations=two + provider)
    assert status.startswith("(proof proved ") and '(scope (sorts "Ticket" "Term")' in witness, (status, witness)
    assert observe("permuted-scope-replay", permuted_scope, witness, declarations=two + provider)[0].startswith("(proof checked ")
    wrong_template("wrong-spine-order", two.replace('(@apply $p x t)) ("Accepted")', '(@apply $p t x)) ("Accepted")'), permuted_scope)

    ready = '("Ready" ("A"))'
    selected = '("Selected" ("A"))'
    equation = f'(prove "Term" {ready} = {selected})'
    symmetric = '(prove "Term" ("Open") = ("Hidden" ("A")))'
    goals = {
        "forward": (equation, '(forward "Select"', '"InspectA"', '"Validate"'),
        "reverse": (f'(prove "Term" {selected} = {ready})', '(reverse "Select"', '"InspectA"', '"Validate"'),
        "one-step": (f'(prove "Term" {ready} ~> ("Accepted"))', '"Select"', '"Fire"'),
        "scoped": ('(prove "Term" ("Left" (a. ("Tagged" a))) = ("Right" (b. ("Tagged" b))))',
                   '"Under"', '(scope (sorts "Term")', '("TestBody" ("Tagged" ^0))'),
        "all": ('(prove "Term" ("Want" ("Cells" ("A") ("A"))) = ("Got" ("Cells" ("A"))))',
                '"All"', '(each-proof (step (sorts "Reading" "Ticket")'),
        "empty": ('(prove "Term" ("Want" ("Cells")) = ("Got" ("Cells")))', '(each-proof)'),
        "fresh": ('(prove "Term" ("Clean" ((Free "Term") "safe")) = ("Plain" ((Free "Term") "safe")))',
                  '"Absent"', '(fresh-proof)'),
        "fact": ('(prove "Term" ("Ask" ("A")) = ("Reply" ("A")))', '"Declared"', '(fact "Permitted"'),
        "guarded-reverse": (symmetric, '(reverse "Disclose"', '"InspectA"'),
        "symmetry-after-rewrite": ('(prove "Term" ("Yield") ~> ("Hidden" ("A")))', '"Emit"', '(symmetry '),
        "reverse-at-place": (symmetric_pool, '(reverse "Disclose" (at 0 1)', '"InspectA"'),
    }
    witnesses = {}
    for name, (goal, *required) in goals.items():
        witness, status = observe(name, goal)
        assert status.startswith("(proof proved ") and all(term in witness for term in required), (name, witness, status)
        witnesses[name] = witness
        [checked] = observe(f"{name}-replay", goal, witness)
        assert checked.startswith("(proof checked "), (name, checked)

    forward = witnesses["forward"]
    assert forward.index('"InspectA"') < forward.index('"Validate"'), forward
    assert '(step (sorts "Reading" "Ticket")' in forward, forward
    assert witnesses["all"].count('"InspectA"') == 1, witnesses["all"]
    for name, goal in (
        ("false", equation.replace('("A")', '("B")')),
        ("equation-alone", equation.replace(" = ", " ~> ")),
        ("scoped-false", '(prove "Term" ("Left" (a. a)) = ("Right" (b. b)))'),
        ("scope-capture", goals["scoped"][0].replace('("Tagged" b)', '("Tagged" ("B"))')),
        ("all-false", goals["all"][0].replace('("Cells" ("A")', '("Cells" ("B") ("A")')),
        ("fresh-false", goals["fresh"][0].replace('"safe"', '"reserved"')),
        ("fact-false", goals["fact"][0].replace('("A")', '("B")')),
    ):
        [status] = observe(name, goal)
        assert status.startswith("(proof refused "), (name, status)

    assert observe("missing-provider", goals["fact"][0], declarations=program)[0].startswith("(proof unfinished ")
    assert observe("short-budget", equation, budget=100)[0].startswith("(proof unfinished ")
    assert observe("missing-evidence", equation, forward.split(" (premises", 1)[0] + "))")[0].startswith("(proof invalid-witness ")
    assert observe("wrong-premise", equation, forward.replace('"InspectA"', '"InspectB"', 1))[0].startswith("(proof invalid-witness ")
    assert observe("unlicensed-fact", goals["fact"][0], witnesses["fact"], declarations=program)[0].startswith("(proof invalid-witness ")
    inverse = f'(witness (symmetry ("Hidden" ("A")) (forward "Disclose" (at) ("Open") {inspect})))'
    assert observe("symmetry", symmetric, inverse)[0].startswith("(proof checked ")
    missing_input = inverse.replace(' (inhabitant ("A"))', '')
    assert observe("missing-input", symmetric, missing_input)[0].startswith("(proof invalid-witness ")
    assert observe("symmetry-at-place", symmetric_pool, symmetric_witness)[0].startswith("(proof checked ")
    invented_input = witnesses["guarded-reverse"].replace('("Hidden" ("A"))', '("Hidden" ("B"))')
    assert observe("invented-input", symmetric.replace('("A")', '("B")'), invented_input)[0].startswith(
        "(proof invalid-witness ")
    wrong_place = symmetric_witness.replace("(at 0 1)", "(at 0 0)", 1)
    assert observe("wrong-inverse-place", symmetric_pool, wrong_place)[0].startswith("(proof invalid-witness ")
    backwards_rewrite = '(witness (symmetry ("Yield") (rewrite "Emit" (at) ("Open"))))'
    backwards_goal = '(prove "Term" ("Open") = ("Yield"))'
    assert observe("backwards-rewrite", backwards_goal, backwards_rewrite)[0].startswith("(proof invalid-witness ")
    [without_target] = observe("inverse-needs-target", '(successors "Term" ("Open"))')
    assert without_target.startswith("(successors unfinished "), without_target
    reading = observe("read-each", goals["all"][0].replace("(prove ", "(read-proof ", 1), witnesses["all"])
    assert '(each-at ((HashSet "Term") ("A"))' in reading[0] and reading[-1].startswith("(proof checked "), reading
    assert '(outcome ("Accepted"))' in observe("ordinary-outcome", ready)
    print("Guarded equations and symmetry preserve their scoped premises and selected places through replay and transport.")


if __name__ == "__main__":
    main()
