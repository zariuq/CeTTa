#!/usr/bin/env python3
"""Derive guarded images from open premises, then replay closed instances."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import refuses_calls, run


def selected_rewrite(binary, work):
    """The chosen contraction has to work with arbitrary premise witnesses."""
    from check_argument_maps import driver

    source = work / "Selections.module"
    source.write_text("""Module Selections {
  Theory Base() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
    }
    Rewrites {
      Tick . |- "A"() ~> "B"();
      Tock . |- "B"() ~> "C"();
    }
  }
  Theory Source() {
    Base()
    Terms { Pair . first:T, second:T |- "pair" first second : T; }
    Rewrites {
      Pick . x:T, y:T | x ~> y, "B"() ~> "C"() |- "Pair"(x,y) ~> x;
    }
  }
  Theory Target() {
    Base()
    Terms {
      Keep . a:T, b:T |- "k" a b : T;
      Wrap . a:T |- "wrap" a : T;
    }
    Rewrites {
      Here . x:T, y:T | x ~> y, "B"() ~> "C"() |- "Keep"("Wrap"(y),x) ~> x;
      Again . x:T, y:T | x ~> y, "B"() ~> "C"() |- "Keep"("Wrap"(y),x) ~> x;
      Reversed . x:T, y:T | y ~> x, "B"() ~> "C"() |- "Keep"("Wrap"(y),x) ~> x;
    }
  }
  theory Source()
}""")
    evaluate = driver(binary, work, source)

    def action(name):
        return (r'(interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)")) '
                f'(judgments) (rewrites ("Pick" "{name}")))')

    def transfer(name):
        return f'''(let $map (am:map steps "Source" "Target" {action(name)})
          (case $map
            (((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_)
              (let* ((($proof $_) (gslt:run-stage-goal $source
                        (prove "T" ("Pair" ("A") ("B")) ~> ("A")) "budget=32000"))
                     ((Transported $path) (gslt:transport-theory-path $map
                        (prove "T" ("Pair" ("A") ("B")) ~> ("A") $proof) "budget=32000")))
                (image $path (gslt:run-stage-goal $target $path "budget=32000"))))
             ($bad $bad))))'''

    here, again, reversed_premise = evaluate("selected", *(transfer(n) for n in ("Here", "Again", "Reversed")))
    assert here.replace('"Here"', '"Again"') == again and here != again, (here, again)
    for result in (here, again):
        assert result.index('(rewrite "Tick"') < result.index('(rewrite "Tock"'), result
        assert "(proof checked " in result and "(hypothesis " not in result, result
    assert reversed_premise.startswith('(gslt:refused "the selected rewrite does not cover'), reversed_premise


def nested_address(binary, work):
    """A derivation inside a path carries its own root address."""
    from guest_derivations import compile_source, display, execute, forms

    def theory(name, rules):
        return f'''
  Theory {name}() {{
    Types {{ T; U; }}
    Terms {{
      A . |- "a" : T;
      Wrap . ^a.p:[T -> T] |- "wrap" p : T;
      Outer . ^a.p:[U -> T] |- "outer" p : T;
      Start . x:T |- "start" x : T;
      Middle . x:T |- "middle" x : T;
      Done . x:T |- "done" x : T;
      Test . x:T |- "test" x : T;
      Good . x:T |- "good" x : T;
    }}
    Rewrites {{
      {rules}
      Inside : if P ~> Q then "Wrap"(^.P) ~> "Wrap"(^.Q);
      Outside : if P ~> Q then "Outer"(^.P) ~> "Outer"(^.Q);
    }}
  }}'''

    before = theory("Source", 'Move . x:T |- "Start"(x) ~> "Done"(x);')
    after = theory("Target", '''
      First . x:T |- "Start"(x) ~> "Middle"(x);
      Check . x:T |- "Test"(x) ~> "Good"(x);
      Last . x:T | "Test"(x) ~> "Good"(x) |- "Middle"(x) ~> "Done"(x);''')
    source = work / "NestedAddress.module"
    target = work / "NestedTarget.module"
    document = "Module NestedAddress {" + before + after
    source.write_text(document + "\n  theory Source()\n}\n")
    target.write_text(document + "\n  theory Target()\n}\n")
    original, receiver = (compile_source(binary, stage, work) for stage in (source, target))
    terms = ['("Start" ("A"))', '("Wrap" (x. ("Start" x)))', '("Outer" (u. ("Wrap" (x. ("Start" x)))))']
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_ind.metta"
    file = json.dumps(str(source))
    driver = work / "nested-address.metta"
    text = f'!(import! &self {json.dumps(str(library))})\n'
    for term in terms:
        edge, complete = execute(binary, original, f'(derivations "T" {term})', 10000)
        assert complete.startswith("(derivations complete "), complete
        claim = display(forms(edge)[0][1])
        text += f'''!(ind:carry path (stage {file} "Source")
   (LCons (to (stage {file} "Target") (interpret (sorts) (operators) (judgments))) LNil)
   {claim} LNil "budget=50000")
'''
    driver.write_text(text)
    loaded, *images = run(binary, driver).splitlines()
    assert loaded == "true" and len(images) == len(terms), images
    for depth, image in enumerate(images):
        [answer] = forms(image)
        assert answer[0] == "Arrived", image
        proof = display(answer[-1])
        assert '(rewrite "Check" (at)' in proof, proof
        if depth == 2:
            assert '(scope (sorts "U" "T") (lam (lam (step "T" ("Test" ^0)' in proof, proof
        [reply] = execute(binary, receiver, f"(check-proof {proof})", 50000)
        assert reply.startswith("(proof checked "), reply
        mutations = [proof.replace('(rewrite "Check" (at)', '(rewrite "Check" at')]
        if depth == 2:
            mutations.append(proof.replace('(sorts "U" "T")', '(sorts "T" "U")'))
        for wrong in mutations:
            [reply] = execute(binary, receiver, f"(check-proof {wrong})", 50000)
            assert reply.startswith("(proof invalid-witness "), reply


def inserted_claims(binary, work):
    """A supplied claim keeps its local domains and its grade in both dialects."""
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_ind.metta"
    witness = '(witness (rewrite "Go" (at) ("B")))'
    step = f'(step "T" ("A") ("B") {witness})'
    proper = f'(prove "T" ("A") ~> ("B") {witness})'
    path = f'(prove "T" ("A") ~>* ("B") (witness {proper}))'
    source = '(prove "T" ("A") ~>* ("B") (witness (hypothesis 1)))'
    action = source.replace("~>*", "~>")

    def scoped(x):
        return f'(scope (sorts "T") (lam {x}))'

    def compatible(x):
        return f'(prove "T" ("A") ~>* ("B") (witness (compatible {x})))'

    cases = [(p, source, path) for p in (step, proper, path)]
    cases += [(p, action, proper) for p in (step, proper, path)]
    cases += [(path, scoped(source), scoped(path)),
              (scoped(path), scoped(source), scoped(path)),
              (step, compatible(action), compatible(proper)),
              (scoped(path), scoped(source).replace('sorts "T"', 'sorts "U"'), None),
              ('(prove "T" ("A") ~>* ("A") (witness))', action, None)]
    # Only proper segments carry a compatibility marker. Giving one to a
    # declared observation would silently change its allowed positions.
    wrapped = f'(compatible {compatible(proper)})'
    for argument in (step, proper, path, f'(compatible {proper})', wrapped):
        cases.append((argument, f'(compatible {source})', wrapped))
    cases += [(f'(compatible {proper})', f'(compatible {action})', f'(compatible {proper})'),
              (f'(compatible {proper})', source, None), (wrapped, source, None)]
    nested = '(scope (sorts "T") (lam (scope (sorts "U") (lam {}))))'
    two = '(scope (sorts "T" "U") (lam (lam {})))'
    cases.append((two.format(path), nested.format(source), nested.format(path)))
    outer = scoped(path.replace('("A")', '^0'))
    caller = '(LCons "T" LNil)'
    inner = '(scope (sorts "U") (lam (scope (sorts "V") (lam {}))))'
    goal = inner.format(source.replace('("A")', '^2'))
    expected = two.format('(scope (sorts "V") (lam ' + path.replace('("A")', '^2') + '))')
    tests = [(f'(gslt:discharge-premise (LCons {p} LNil) {q})', want) for p, q, want in cases]
    tests.append((f'(gslt:discharge-use (LCons {outer} LNil) {caller} {goal})', expected))
    opened = source.replace('("A")', '^0')
    tests.append((f'(gslt:discharge-use (LCons {outer} LNil) {caller} (compatible {opened}))',
                  scoped(wrapped.replace('("A")', '^0'))))
    script = work / "insert.metta"
    script.write_text(f'!(import! &self {json.dumps(str(library))})\n' + "".join(
        f'!{command}\n' for command, _ in tests))
    for language in ("he", "petta"):
        _, *actual = run(binary, "--lang", language, script).splitlines()
        assert len(actual) == len(tests), (language, actual)
        for (_, want), line in zip(tests, actual):
            if language == "he":
                assert line.startswith("[") and line.endswith("]"), line
                line = line[1:-1]
            if want is None:
                assert "(gslt:bad " in line, (language, line)
            else:
                assert line == want, (language, line, want)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    inserted_claims(binary, work)
    selected_rewrite(binary, work)
    nested_address(binary, work)
    here = Path(__file__).resolve().parent
    module = here / "conditional_images.module"
    library = here.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    opening = f"!(import! &self {json.dumps(str(library))})"
    source, target, extended = (work / f"{name}.tcalc" for name in ("source", "target", "extended"))
    driver = work / "compile.metta"
    driver.write_text("\n".join((opening, compile_theory(module, "Source", source),
                                 compile_theory(module, "Target", target),
                                 compile_theory(module, "Extended", extended), "")))
    compiled = run(binary, driver).splitlines()[1:]
    assert compiled == ['(compiled "Source" 2 1)', '(compiled "Target" 4 1)', '(compiled "Extended" 4 1)'], compiled

    allowed = '(relation-table "Allowed" (sorts "Term") (tuple ("A")))'
    revoked = '(relation-table "Allowed" (sorts "Term"))'

    def native(name, prelude, relation, command):
        path = work / f"{name}.tcalc"
        path.write_text("\n".join((prelude.read_text(), relation, command, "")))
        return run(binary, "--lang", "tcalc", path).splitlines()

    def proof(name, statement):
        trace = native(name, source, allowed, f"(prove {statement})")
        assert trace[-1].startswith("(proof proved "), trace
        return f"(prove {statement} {trace[0]})"

    source_step = proof("step", '"Term" ("Box" (a. ("Gate" ("A")))) ~> ("Box" (a. ("Done" ("A"))))')
    source_eq = proof("equation", '"Term" ("Hidden" ("A")) = ("Seen" ("A"))')
    malformed = work / "different-conclusion.module"
    original = module.read_text()
    changed = original.replace('|- "Waiting"(value) ~> "Done"(value);',
                               '|- "Waiting"(value) ~> "Seen"(value);', 1)
    assert changed != original
    malformed.write_text(changed)
    location = json.dumps(str(module))
    for name, claim in (("path", source_step), ("computation", source_eq)):
        refuses_calls(binary, work / f"{name}-call.metta", f'''{opening}
(= (checked) (gslt:check-transform-path-map ({location} "Source") ({location} "Target") LNil
   (interpret (sorts) (operators) (judgments)) "budget=6000"))''',
                      f'(gslt:transport-theory-{name}-in (checked) $record (relations {allowed}) (relations {allowed}) '
                      '"budget=6000")', claim, '("A")')
    driver = work / "interpret.metta"
    driver.write_text(f'''{opening}
(= (mapping $target)
   (gslt:check-transform-path-map ({location} "Source") ($target "Target") LNil
     (interpret (sorts) (operators) (judgments)) "budget=6000"))
(= (checked) (mapping {location}))
(= (step-image)
   (gslt:transport-theory-path-in (checked) {source_step} (relations {allowed}) (relations {allowed}) "budget=6000"))
!(case (checked)
   (((TheoryMapWitnesses (MapSource $syntax $source $rules $boundary
        (ComputationImages $laws $renames $source-modes $target-modes (RewriteImages $mode $rewrites)))
        $target $observer $proofs)
     (case (gslt:find-rule-image "Cross" $rewrites)
       (((some (ConditionalImage $rule $formals $grades $claim)) (open-image $claim))
        ($bad $bad))))
    ($bad $bad)))
!(step-image)
!(gslt:transport-theory-computation-in (checked) {source_eq}
     (relations {allowed}) (relations {allowed}) "budget=6000")
!(gslt:transport-theory-path-in (checked) {source_step} (relations {allowed}) (relations {revoked}) "budget=6000")
!(mapping {json.dumps(str(malformed))})
!(let (Transported $path) (step-image)
   (let (CompiledRoute $map $before $after) (gslt:compile-transform-route {location} "Target" "Later" LNil)
     (let* (((Ok $s) (gslt:relation-environment $before (relations {allowed})))
            ((Ok $t) (gslt:relation-environment $after (relations {allowed}))))
       (gslt:transport-transform-proof (CompiledRoute $map $s $t) $path "budget=6000"))))
''')
    readings = run(binary, driver).splitlines()[1:]
    assert len(readings) == 6, [line[:220] for line in readings]
    open_image, step, equation, denied, no_image, later = readings
    assert open_image.startswith("(open-image (prove "), open_image
    assert open_image.count("(hypothesis 1)") == 1 and open_image.count("(hypothesis 2)") == 2, open_image
    schematic = open_image.removeprefix("(open-image ")[:-1]
    trace = native("open-as-closed", target, allowed, f"(read-proof {schematic})")
    assert trace[-1].startswith("(proof invalid-witness "), trace

    for label, line, program, rules in (("step", step, target, ("Start", "Release", "Measure", "Validate")),
                                        ("equation", equation, target, ("FirstLook", "LastLook")),
                                        ("later", later, extended, ("Start", "Release", "Measure", "Validate"))):
        assert line.startswith("(Transported "), line
        assert all(f'"{rule}"' in line for rule in rules) and "(hypothesis " not in line, line
        image = line.removeprefix("(Transported ")[:-1]
        trace = native(f"receiving-{label}", program, allowed, f"(read-proof {image})")
        assert trace[-1].startswith("(proof checked "), trace
        expanded = trace[0].removeprefix("(proof-reading ")[:-1]
        assert len(image) < len(expanded), (label, len(image), len(expanded))
        assert '(@apply (lam (witness' in image, image
        if label == "equation":
            assert image.count('(fact "Allowed"') == 1 and expanded.count('(fact "Allowed"') == 2
        else:
            assert '(scope (sorts "Term" "Term")' in image and image.count('(rewrite "Measure"') == 1, image
            assert "(premises ^0 ^0)" in image and expanded.count('(rewrite "Measure"') == 2, expanded
            assert ('"Completed"' if label == "later" else '"Done"') in image
    path = step.removeprefix("(Transported ")[:-1]
    wrong_scope = path.replace('(scope (sorts "Term" "Term")', '(scope (sorts "Term")', 1)
    assert wrong_scope != path
    trace = native("wrong-proof-argument-scope", target, allowed, f"(check-proof {wrong_scope})")
    assert trace[-1].startswith("(proof invalid-witness "), trace
    forged = path.replace('(rewrite "Measure"', '(rewrite "Validate"', 1)
    assert forged != path
    trace = native("wrong-proof-argument-action", target, allowed, f"(check-proof {forged})")
    assert trace[-1].startswith("(proof invalid-witness "), trace

    # A nested witness can introduce a premise atom while the claim's
    # enclosing object binder is still in scope.
    scoped = work / "nested-proof-application.tcalc"
    scoped.write_text(target.read_text() + '''
(rewrite "Carry" (at "Term" ("Gate" $x) ~> ("Done" $x)
  (when (relation "Allowed" (sorts "Term") ("A"))
        (relation "Allowed" (sorts "Term") ("A")))))
''')
    claim = '''(scope (sorts "Term") (x.
  (prove "Term" ("Gate" x) ~>* ("Done" x) (witness
    (prove "Term" ("Gate" x) ~> ("Done" x)
      (@apply (item. (witness (rewrite "Carry" (at) ("Done" x)
        (premises (fact "Allowed" (sorts "Term") (tuple item))
                  (fact "Allowed" (sorts "Term") (tuple item)))))) ("A")))))))'''
    trace = native("nested-proof-shares-scope", scoped, allowed, f"(read-proof {claim})")
    assert trace[-1].startswith("(proof checked "), trace
    assert trace[0].count('(fact "Allowed" (sorts "Term") (tuple ("A")))') == 2, trace
    wrong_capture = claim.replace('(rewrite "Carry" (at) ("Done" x)', '(rewrite "Carry" (at) ("Done" item)')
    assert wrong_capture != claim
    trace = native("nested-proof-wrong-capture", scoped, allowed, f"(check-proof {wrong_capture})")
    assert trace[-1].startswith("(proof invalid-witness "), trace

    assert denied.startswith('(gslt:refused "the target does not replay the image of the computation"'), denied
    assert no_image == '(TransportPending rewrite-premises "Cross")', no_image
    print("Conditional rule images replay with shared scoped proof arguments across stages.")


if __name__ == "__main__":
    main()
