#!/usr/bin/env python3
"""Derive guarded images from open premises, then replay closed instances."""

import argparse
import json
import re
from pathlib import Path

from recorded_actions import empty_path, sequence, words
from guest_derivations import forms, display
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
        assert sequence(result, "Tick", "reading.Return", "Tock") == 1, result
        assert "(proof checked " in result and "(hypothesis " not in result, result
    assert reversed_premise.startswith('(gslt:invalid "the selected rewrite does not cover'), reversed_premise


def nested_address(binary, work):
    """A derivation inside a path carries its own root address."""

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
    document = "Module NestedAddress {" + before + after
    source.write_text(document + "\n  theory Source()\n}\n")
    terms = ['("Start" ("A"))', '("Wrap" (x. ("Start" x)))', '("Outer" (u. ("Wrap" (x. ("Start" x)))))']
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_ind.metta"
    file = json.dumps(str(source))
    driver = work / "nested-address.metta"
    text = f'!(import! &self {json.dumps(str(library))})\n'
    def receiver(x):
        return f'(let (Ok (StageProgram $_ $_1 $target)) (gslt:compile-probe-stage (stage {file} "Target") LNil) {x})'

    text += f'''(= (ask $term $goal)
   (let* (((Ok (StageProgram $_ $_1 $program)) (gslt:compile-probe-stage (stage {file} "Source") LNil))
          (($steps (proof proved (work $_2))) (gslt:run-stage-goal $program (prove "T" $term ~>* $goal) "budget=50000")))
     (ind:carry path (stage {file} "Source")
       (LCons (to (stage {file} "Target") (interpret (sorts) (operators) (judgments))) LNil)
       (prove "T" $term ~>* $goal $steps) LNil "budget=50000")))
'''
    for term in terms:
        text += f'!(ask {term} {term.replace("Start", "Done")})\n'
    driver.write_text(text)
    loaded, *images = run(binary, driver).splitlines()
    assert loaded == "true" and len(images) == len(terms), images
    checks = []
    for depth, image in enumerate(images):
        [answer] = forms(image)
        assert answer[0] == "Arrived", image
        proof = display(answer[-1])
        [row] = words(proof)
        contexts = [[], ["Inside"], ["Outside", "Inside"]][depth]
        for label in ("First", "Last"):
            site = row.index(label)
            assert row[site-len(contexts):site] == contexts, row
        assert row.index("Last") < row.index("Check"), row
        checks.append((proof, True))
        checks.append((proof.replace('"Check"', '"First"', 1), False))
        if depth == 2:
            checks.append((proof.replace('"Outside"', '"Inside"', 1), False))
            checks.append((re.sub(r'\("Start" [^\s)]+\)', '("Start" ^1)', proof, count=1), False))
            assert checks[-1][0] != proof
    probe = '!(import! &self ' + json.dumps(str(library)) + ')\n'
    probe += '!' + receiver('(replies ' + ' '.join(
        f'(gslt:run-stage-goal $target (check-proof {term}) "budget=50000")'
        for term, _ in checks) + ')') + '\n'
    driver.write_text(probe)
    _, answers = forms(run(binary, driver))
    assert answers[0] == "replies" and len(answers) == 1 + len(checks)
    for result, (_, valid) in zip(answers[1:], checks):
        assert result[0][:2] == ("proof", "checked" if valid else "invalid-witness"), result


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


def transition_assumptions(binary, work):
    """Assume a path, use it between firings and keep its ordinal at every use."""
    declarations = '''(step one)
(native-binder lam)
(telescope "A" (result "T"))
(telescope "B" (result "T"))
(telescope "C" (result "T"))
(telescope "D" (result "T"))
(telescope "Z" (result "U"))
(rewrite "go" (at "T" ("B") ~> ("C")))
'''
    path = '(path "T" ("A") ("B"))'
    step = '(step "T" ("C") ("D"))'
    both = f'{path} {step}'

    def ask(tag, assumptions, query, rules=""):
        file = work / f"under-{tag}.tcalc"
        file.write_text(f'{declarations}{rules}(object-signature)\n(under (premises {assumptions}) {query})\n')
        return run(binary, "--lang", "tcalc", file).splitlines()

    def prove(tag, assumptions, fields, rules=""):
        proof, result = ask(tag, assumptions, f'(prove {fields})', rules)
        assert result.startswith('(conditional-proof proved '), (tag, result)
        claim = f'(prove {fields} {proof})'
        shown, status = ask(f'{tag}-read', assumptions, f'(read-proof {claim})', rules)
        assert shown.startswith('(conditional-proof-reading ') and status.startswith(
            '(conditional-proof checked '), (tag, shown, status)
        return claim

    def reject(tag, assumptions, query, rules=""):
        [status] = ask(tag, assumptions, query, rules)
        assert status.startswith('(conditional-proof invalid-witness '), (tag, status)

    bare = prove("path", path, '"T" ("A") ~>* ("B")')
    assert '(witness (hypothesis 1))' in bare
    for i in (0, 2):
        reject(f'index-{i}', path, bare.replace("hypothesis 1", f"hypothesis {i}"))
    reject("wrong-sort", path.replace('"T"', '"U"'), bare)
    reject("wrong-value", path.replace('("A")', '("C")'), bare)
    reject("proper", path, bare.replace("~>*", "~>"))
    reject("equation", path, bare.replace("~>*", "="))
    for op in ("~>", "="):
        [status] = ask("proper" if op == "~>" else "equation", path, f'(prove "T" ("A") {op} ("B"))')
        assert status.startswith('(conditional-proof refused '), status
    fields = '"T" ("A") ~>* ("D")'
    chain = prove("join", both, fields)
    assert chain.index("(hypothesis 1)") < chain.index('(rewrite "go"') < chain.index("(hypothesis 2)")
    reject("swapped", f'{step} {path}', chain)
    reject("path-as-step", both.replace("(step ", "(path "), chain)
    distinct = ask("alternatives", f'{both} {path}', f'(derivations {fields})')
    assert len(distinct) == 3 and distinct[2].startswith("(conditional-derivations complete "), distinct
    assert distinct[0].replace("hypothesis 1", "hypothesis 3") == distinct[1] != distinct[0], distinct
    changed = prove("changed-sort", '(path (sorts "T" "U") ("A") ("Z"))',
                    '(sorts "T" "U") ("A") ~>* ("Z")')
    reject("lost-sort", '(path "T" ("A") ("Z"))', changed)
    # A direct guard remains one occurrence. Its graph can continue through later rules.
    rule = '(rewrite "use" (at "T" ("D") ~> ("C") (when (path "T" ("A") ("B")))))\n'
    answers = ask("direct-guard", f'{path} {path}', '(derivations "T" ("D"))', rule)
    assert len(answers) == 3 and answers[2].startswith("(conditional-derivations complete "), answers
    assert answers[0].replace("hypothesis 1", "hypothesis 2") == answers[1] != answers[0], answers
    binder = '(scope (sorts "T") (lam (path "T" ^0 ("B"))))'
    premise = binder.replace('("B")', '("C")')
    scoped = f'(rewrite "use" (at "T" ("D") ~> ("C") (when {premise})))\n'
    applied = prove("under-binder", binder, '"T" ("D") ~> ("C")', scoped)
    assert '(hypothesis 1)' in applied and '(rewrite "go"' in applied
    reject("changed-scope", binder.replace('sorts "T"', 'sorts "U"'), applied, scoped)
    reject("escaped", binder, bare)


def premise_projection(binary, work):
    """Erasing the two wrappers sends Move to the supplied path, even when it is empty."""
    from check_argument_maps import driver

    source = work / "Projection.module"
    source.write_text('''Module Projection {
  Theory Target() {
    Types { Term; }
    Terms {
      A . |- "a" : Term;
      B . |- "b" : Term;
      C . |- "c" : Term;
    }
    Rewrites {
      Go . |- "A"() ~> "B"();
      On . |- "B"() ~> "C"();
    }
  }
  Theory Source() {
    Target()
    Terms { G . x:Term |- "g" x : Term; H . x:Term |- "h" x : Term; }
    Rewrites { Move . x:Term, y:Term | x ~>* y |- "G"(x) ~> "H"(y); }
  }
  theory Source()
}''')
    evaluate = driver(binary, work, source)
    erase = '(interpret (sorts) (operators ("G" "x") ("H" "x")) (judgments))'

    def transfer(end):
        return f'''(let $map (am:map paths "Source" "Target" {erase})
          (case $map
            (((TheoryMapWitnesses (MapSource $_ $source $_2 $_3 $_4) $target $_5 $_6)
              (let* ((($proof $_7) (gslt:run-stage-goal $source
                        (prove "Term" ("G" ("A")) ~>* ("H" ("{end}"))) "budget=32000"))
                     ((Transported $path) (gslt:transport-theory-path $map
                        (prove "Term" ("G" ("A")) ~>* ("H" ("{end}")) $proof) "budget=32000")))
                (image $path (gslt:run-stage-goal $target $path "budget=32000"))))
             ($bad $bad))))'''

    empty, pair, proper = evaluate("project", transfer("A"), transfer("C"),
                                    f'(am:status steps "Source" "Target" {erase})')
    assert '(prove "Term" ("A") ~>* ("A") ' in empty and empty_path(empty), empty
    for line in (empty, pair):
        assert "(proof checked " in line and "hypothesis" not in line and "proof-ref" not in line, line
    assert sequence(pair, "Go", "stage.enter", "stage.move", "On") == 1, pair
    assert not proper.startswith("(checked "), proper



def transport_checks(binary, work):
    here = Path(__file__).resolve().parent
    module = here / "conditional_images.module"
    library = here.parents[1] / "lib/tcalc_gslt_ind.metta"
    allowed = '(relation-table "Allowed" (sorts "Term") (tuple ("A")))'
    revoked = '(relation-table "Allowed" (sorts "Term"))'
    source = json.dumps(str(module))
    setup = f'''!(import! &self {json.dumps(str(library))})
(= (ci:map $file)
   (gslt:check-transform-path-map ({source} "Source") ($file "Target") LNil
     (interpret (sorts) (operators) (judgments)) "budget=6000"))
(= (ci:given $name)
   (let* (((Ok (StageProgram $_ $_1 $program))
           (gslt:compile-probe-stage (stage {source} $name) LNil))
          ((Ok $linked) (gslt:relation-environment $program (relations {allowed}))))
     $linked))
(= (ci:origin $program $x $op $y)
   (let ($proof (proof proved (work $_)))
          (gslt:run-stage-goal $program (prove "Term" $x $op $y) "budget=6000")
     (prove "Term" $x $op $y $proof)))
'''

    def evaluate(tag, commands):
        driver = work / f"{tag}.metta"
        driver.write_text(setup + commands + "\n")
        ok, *result = run(binary, driver).splitlines()
        assert ok == "true", ok
        return result

    [origins] = evaluate("ci-origins", '''!(let $p (ci:given "Source")
   (initial
     (ci:origin $p ("Box" (a. ("Gate" ("A")))) ~>* ("Box" (a. ("Done" ("A")))))
     (ci:origin $p ("Hidden" ("A")) = ("Seen" ("A")))
     (ci:origin $p ("Seen" ("A")) = ("Hidden" ("A")))))''')
    [(_, path, forward, reverse)] = forms(origins)
    for name, claim in (("path", path), ("computation", forward)):
        refuses_calls(binary, work / f"{name}-call.metta", setup,
                      f'(gslt:transport-theory-{name}-in (ci:map {source}) $record '
                      f'(relations {allowed}) (relations {allowed}) "budget=6000")',
                      display(claim), '("A")')
    malformed = work / "different-conclusion.module"
    original = module.read_text()
    changed = original.replace('|- "Waiting"(value) ~> "Done"(value);',
                               '|- "Waiting"(value) ~> "Seen"(value);', 1)
    assert changed != original
    malformed.write_text(changed)

    def transfer(claim, left=allowed, right=allowed):
        return (f'(gslt:transport-theory-computation-in $map {display(claim)} '
                f'(relations {left}) (relations {right}) "budget=6000")')

    main = f'''!(let $map (ci:map {source})
    (case $map
      (((TheoryMapWitnesses (MapSource $_ $_1 $_2 $_3
          (ComputationImages $_4 $_5 $_6 $_7 (RewriteImages $_8 $rules))) $_9 $_10 $_11)
        (let (some (ConditionalImage $_12 $_13 $_14 $schema)) (gslt:find-rule-image "Cross" $rules)
          (images $schema {transfer(path)} {transfer(forward)} {transfer(reverse)}
             {transfer(path, right=revoked)} {transfer(path, left=revoked)})))
       ($bad $bad))))
!(case (ci:map {json.dumps(str(malformed))})
    (((TheoryMapWitnesses $_ $_2 $_3 $_4) success) ($bad $bad)))'''
    result, wrong_goal = evaluate("ci-images", main)
    assert wrong_goal.startswith("(TransportPending rewrite-premises ") or wrong_goal.startswith("(gslt:invalid "), wrong_goal
    [packet] = forms(result)
    assert packet[0] == "images", result[:500]
    _, schematic, moved, eq, back, denied, no_source = packet
    [proof] = words(display(schematic))
    assert proof.count("given.0") == 1 and proof.count("given.1") == 2, proof
    for failure in (denied, no_source):
        assert failure[0] == "gslt:invalid", failure
    for transported in (moved, eq, back):
        assert transported[0] == "Transported", transported
    [steps] = words(display(moved))
    assert steps.count("Beneath") == 2 and steps.count("Start") == steps.count("Release") == 1, steps
    assert [s for s in steps if s in {"Measure", "Validate"}] == ["Measure", "Validate"] * 2, steps
    for transfer_result, direction, labels in ((eq, "forward", ["FirstLook", "LastLook"]),
                                                (back, "reverse", ["LastLook", "FirstLook"])):
        [events] = words(display(transfer_result))
        assert [x.split(".")[-1] for x in events if f".{direction}." in x] == labels, events
        assert events.count("reading.supply") == 2, events

    [later] = evaluate("ci-later", f'''!(let* (((CompiledRoute $map $before $after)
                     (gslt:compile-transform-route {source} "Target" "Later" LNil))
            ((Ok $s) (gslt:relation-environment $before (relations {allowed})))
            ((Ok $t) (gslt:relation-environment $after (relations {allowed}))))
       (gslt:transport-transform-proof (CompiledRoute $map $s $t) {display(moved[1])} "budget=6000"))''')
    assert later.startswith("(Transported ") and '"Completed"' in later, later
    assert list(words(later)) == [steps], later
    path = display(moved[1])
    controls = [display(t[1]) for t in (moved, eq, back)]
    controls.extend((display(schematic), path.replace('"Measure"', '"Validate"', 1),
                     path.replace('"Beneath"', '"Release"', 1), path.replace('("A")', '("B")', 1)))
    answers = evaluate("ci-replay", '!(let $program (ci:given "Target") (responses ' + ' '.join(
        f'(gslt:run-stage-goal $program (check-proof {term}) "budget=6000")' for term in controls) + '))')
    [replies] = forms(answers[0])
    assert len(replies) == len(controls) + 1
    for i, reply in enumerate(replies[1:]):
        assert reply[0][:2] == ("proof", "checked" if i < 3 else "invalid-witness"), reply


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    transition_assumptions(binary, work)
    premise_projection(binary, work)
    inserted_claims(binary, work)
    selected_rewrite(binary, work)
    nested_address(binary, work)
    transport_checks(binary, work)
    allowed = '(relation-table "Allowed" (sorts "Term") (tuple ("A")))'
    # A nested witness can introduce a premise atom while the claim's
    # enclosing object binder is still in scope.
    scoped = work / "nested-proof-application.tcalc"
    scoped.write_text('''(step one) (native-binder lam) (object-signature)
(telescope "A" (result "Term"))
(telescope "Gate" (Pi "Term" (x. (result "Term"))))
(telescope "Done" (Pi "Term" (x. (result "Term"))))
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
    def read(term):
        guest = work / "scoped-application.tcalc"
        guest.write_text(scoped.read_text() + allowed + f"\n(read-proof {term})\n")
        return run(binary, "--lang", "tcalc", guest).splitlines()

    trace = read(claim)
    assert trace[-1].startswith("(proof checked "), trace
    assert trace[0].count('(fact "Allowed" (sorts "Term") (tuple ("A")))') == 2, trace
    wrong_capture = claim.replace('(rewrite "Carry" (at) ("Done" x)', '(rewrite "Carry" (at) ("Done" item)')
    assert wrong_capture != claim
    trace = read(wrong_capture)
    assert trace[-1].startswith("(proof invalid-witness "), trace

    print("Conditional rule images replay with shared scoped proof arguments across stages.")


if __name__ == "__main__":
    main()
