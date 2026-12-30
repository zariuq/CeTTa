#!/usr/bin/env python3
"""Carry ordered guard evidence into an independently checked receiving theory."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_path_lifting import check_path_lifting
from check_reading_images import check_reading_images
from guest_derivations import display, execute, forms


def check_collection_contexts(binary, work):
    """Check open declaration images and their actual instantiated paths."""
    here = Path(__file__).resolve().parent
    service = here.parents[1] / "lib/tcalc_gslt_ind.metta"
    module = here / "collection_images.module"
    src, dst = work / "collection-source.tcalc", work / "collection-target.tcalc"
    quoted = json.dumps(str(module))
    setup = f'''!(import! &self {json.dumps(str(service))})
(= (place:source) (stage {quoted} "Source"))
(= (place:target) (stage {quoted} "Target"))
(= (place:map $mode $target $action)
   (gslt:check-transform-map-in (receipts $mode) ({quoted} "Source") ({quoted} $target)
      LNil $action "budget=22000"))
''' + r'''
(= (place:copy) (interpret (sorts) (operators ("Bag" "\"Both\"(\"Bag\"(xs),\"Bag\"(xs))")) (judgments)))
(= (place:wrap) (interpret (sorts) (operators ("Done" "\"Box\"(\"Done\"())")
                 ("Check" "\"Box\"(\"Check\"(xs))")) (judgments)))
(= (place:id) (interpret (sorts) (operators) (judgments)))
(= (place:act $via)
   (case (ind:action (place:source) $via LNil "budget=28000")
     (((Ok $_ $symbols) $symbols) ($bad $bad))))
(= (place:leg $m) (to (place:target) $m))
'''

    def batch(name, calls):
        script = work / f"collections-{name}.metta"
        script.write_text(setup + "\n".join(calls) + "\n")
        loaded, *answers = run(binary, script).splitlines()
        assert loaded == "true" and len(answers) == len(calls), (name, answers)
        return answers

    batch("compile", [compile_theory(module, "Source", src), compile_theory(module, "Target", dst)])

    def step(subject, result):
        goal = f'(prove "Answer" {subject} ~> {result})'
        witness, state = execute(binary, src.read_text(), goal, 24000)
        assert state.startswith("(proof proved "), (goal, state)
        return f"{goal[:-1]} {witness})"

    checks = [
        ("wrap", '("Check")', '("Done")'),
        ("wrap", '("Check" ("A"))', '("Done")'),
        ("copy", '("Bag" ("A") ("C"))', '("Bag" ("B") ("C"))'),
        ("copy", '("Bag" ("A") ("C") ("C"))', '("Bag" ("B") ("C") ("C"))'),
    ]
    supplied = [step(x, y) for _, x, y in checks]
    calls = [f'!(gslt:transport-theory-path (place:map paths "Target" (place:{op})) {claim} "budget=28000")'
             for (op, _, _), claim in zip(checks, supplied, strict=True)]
    moved = batch("move", calls)
    for (op, x, y), result in zip(checks, moved, strict=True):
        [(tag, path)] = forms(result)
        assert tag == "Transported", result

        def image(z):
            return f'("Both" {z} {z})' if op == "copy" else f'("Box" {z})'

        assert display(path[2]) == image(x) and display(path[4]) == image(y), path
        proof = display(path)
        if op == "copy":
            # Each copy uses the same member of its own bag.
            assert '(at 0 (choose 0))' in proof and '(at 1 (choose 0))' in proof, proof
            for port in (0, 1):
                wrong = proof.replace(f"(at {port} (choose 0))", f"(at {port} (choose 1))")
                [state] = execute(binary, dst.read_text(), f"(check-proof {wrong})", 28000)
                assert state.startswith("(proof invalid-witness "), (wrong, state)
        else:
            assert '(at 0)' in proof and '(at 1)' not in proof, proof
        received = dst.read_text()
        [status] = execute(binary, received, f"(check-proof {proof})", 28000)
        assert status.startswith("(proof checked "), status
        _, status = execute(binary, received, f'(prove "Answer" {image(x)} ~>* {image(y)})', 28000)
        assert status.startswith("(proof proved "), status
        if '("A")' in x:
            bad = proof.replace('(rewrite "Step"', '(rewrite "Missing"', 1)
            assert bad != proof
            [status] = execute(binary, received, f"(check-proof {bad})", 28000)
            assert status.startswith("(proof invalid-witness "), status

    grades, split, blocked = batch("no-frame", [
        '!(gslt:rewrite-grades (place:map paths "Target" (place:copy)))',
        '!(place:map steps "Target" (place:copy))',
        '!(place:map paths "SyntaxOnly" (place:wrap))'])
    assert grades == '(graded (steps "Item") (paths "Answer"))', grades
    assert split.startswith('(TransportPending rewrite-premises "BagCong")'), split
    assert blocked.startswith('(TransportPending rewrite-premises "CheckAll")'), blocked

    via = "(place:leg (place:copy))"
    direct, composed = batch("compose", [
        f"!(place:act (via {via}))",
        f"!(place:act (via {via} (place:leg (place:id))))"])
    assert direct == composed and '("Both" ("Bag" (@rest ^0)) ("Bag" (@rest ^0)))' in direct, direct
    print("Checked quantified sets, copied bags, changed premises and composition at arbitrary widths.")


def check_path_premise(binary, work, opening):
    """Widening a producer must invalidate even an earlier use of its old grade."""
    module = work / "PathPremise.module"
    module.write_text('''Module PathPremise {
  Theory Sig() {
    Types { T; Ans; }
    Terms {
      A . |- "a" : T;
      Mid . |- "mid" : T;
      Apart . |- "apart" : T;
      B . |- "b" : T;
      Done . |- "done" : Ans;
      Check . x:T |- "check" x : Ans;
    }
  }
  Theory Single() {
    Sig()
    Rewrites { One . x:T | x ~> "B"() |- "Check"(x) ~> "Done"(); }
  }
  Theory Source() {
    Single()
    Rewrites { Go . |- "A"() ~> "B"(); }
  }
  Theory Split() {
    Sig()
    Rewrites { First . |- "A"() ~> "Mid"(); Last . |- "Mid"() ~> "B"(); }
  }
  Theory Narrow() {
    Split()
    Rewrites { One . x:T | x ~> "B"() |- "Check"(x) ~> "Done"(); }
  }
  Theory Wide() {
    Split()
    Rewrites { One . x:T | x ~>* "B"() |- "Check"(x) ~> "Done"(); }
  }
  Theory Specific() {
    Sig()
    Rewrites { Need . | "Apart"() ~> "B"() |- "Check"("Apart"()) ~> "Done"(); }
  }
  Theory Before() {
    Specific()
    Rewrites { Go . |- "A"() ~> "B"(); }
  }
  Theory After() {
    Specific()
    Rewrites { First . |- "A"() ~> "Mid"(); Last . |- "Mid"() ~> "B"(); }
  }
  Theory Equated(base:Specific) {
    base
    Equations { Link . |- "Apart"() = "A"(); }
  }
  Theory Old() { Equated(Before()) }
  Theory New() { Equated(After()) }
  Theory Frames() {
    Sig()
    Types { Item; }
    Terms {
      F . i:Item |- "f" i : Item;
      X . |- "x" : Item;
      Y . |- "y" : Item;
      Lift . x:T |- "lift" x : Ans;
      Look . x:Item |- "look" x : Ans;
    }
    Rewrites {
      Keep . i:Item | i ~> "Y"() |- "Look"(i) ~> "Done"();
      Inside : if p ~> q then "F"(p) ~> "F"(q);
      Outside : if p ~> q then "Lift"(p) ~> "Lift"(q);
      ItemStep . |- "X"() ~> "Y"();
    }
  }
  Theory Framed() { Frames() Rewrites { Go . |- "A"() ~> "B"(); } }
  Theory Copied() {
    Frames()
    Rewrites { First . |- "A"() ~> "Mid"(); Last . |- "Mid"() ~> "B"(); }
  }
  Theory Poly() {
    Types { BoxP(X); }
    Terms {
      MkP[X] . x:X |- "mk" x : BoxP(X);
      UnP[X] . p:BoxP(X) |- "un" p : X;
      Via[X] . x:X |- "via" x : X;
    }
  }
  Theory Beta() {
    Poly()
    Rewrites {
      BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x;
      WrapP[X] . x:X |- "MkP"("UnP"("MkP"(x))) ~> "MkP"(x);
    }
  }
  Theory PathBeta() {
    Poly()
    Rewrites {
      InP[X] . x:X |- "UnP"("MkP"(x)) ~> "Via"(x);
      OutP[X] . x:X |- "Via"(x) ~> x;
    }
  }
  Theory Tests(base:Sig) {
    base
    Terms { Both[X] . x:X, y:X |- "both" x y : Ans; }
    Rewrites { BothStep[X] . x:X, y:X | x ~> y |- "Both"(x,y) ~> "Done"(); }
  }
  Theory Early() { Framed() \\/ Beta() }
  Theory Late() { Copied() \\/ Beta() }
  Theory OpenBefore() { Tests(Early()) }
  Theory OpenAfter() { Tests(Late()) }
  Theory Broken() { Copied() \\/ PathBeta() }
  theory Source()
}
''')
    driver = work / "path-premise.metta"
    driver.write_text(f'''{opening}
(= (example:file) {json.dumps(str(module))})
(= (example:map $src $dest)
   (gslt:check-inference-path-map ((example:file) $src) ((example:file) $dest) LNil
     (interpret (sorts) (operators) (judgments)) "budget=32000"))
(= (example:query $theory)
   (let (Compiled $_ $_ $p) (gslt:compile-inferences (example:file) $theory LNil)
     (gslt:run-stage-goal $p (prove "Ans" ("Check" ("A")) ~>* ("Done")) "budget=32000")))
!(example:query "Source")
!(example:query "Narrow")
!(example:query "Wide")
!(example:map "Source" "Narrow")
!(gslt:rewrite-grades (example:map "Before" "After"))
!(gslt:rewrite-grades (example:map "Old" "New"))
!(gslt:rewrite-grades (example:map "Framed" "Copied"))
!(gslt:rewrite-grades (example:map "Early" "Late"))
!(gslt:rewrite-grades (example:map "OpenBefore" "OpenAfter"))
!(gslt:rewrite-grades (example:map "Early" "Broken"))
!(let ($proof $_) (example:query "Source")
   (gslt:transport-theory-path (example:map "Source" "Wide")
     (prove "Ans" ("Check" ("A")) ~>* ("Done") $proof) "budget=32000"))
''')
    (loaded, source, narrow, wide, blocked, disjoint, aliased, frames,
     polymorphic, consumes, produces, moved) = run(binary, driver).splitlines()
    assert loaded == "true" and '(rewrite "Go" ' in source and "(proof proved " in source, source
    assert narrow.startswith("((proof refused "), narrow
    assert '(rewrite "First" ' in wide and '(rewrite "Last" ' in wide and "(proof proved " in wide, wide
    assert blocked == '(TransportPending rewrite-premises "One")', blocked
    # A later equation can bring the new path into a previously
    # disjoint head. Both declarations need the same interpretation.
    assert disjoint == aliased == '(TransportPending rewrite-premises "Need")', (disjoint, aliased)
    # Only the outer frame depends on T. Its conclusion must be
    # reconsidered when the later rule Go widens the child relation.
    assert frames == '(graded (steps "Item") (paths "T" "Ans"))', frames
    assert polymorphic == '(graded (steps "Item" "BoxP") (paths "T" "Ans"))', polymorphic
    # A variable input includes the widened sort T. Conversely, an
    # output at any sort can introduce a two-step image at Item.
    assert consumes == '(TransportPending rewrite-premises "BothStep")', consumes
    assert produces == '(TransportPending rewrite-premises "Keep")', produces
    assert moved.startswith("(Transported ") and '(rewrite "First" ' in moved and '(rewrite "Last" ' in moved, moved
    print("A two-step image serves an explicit path premise and cannot discharge a single step.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    module = here / "guarded_images.module"
    library = here.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    opening = f"!(import! &self {json.dumps(str(library))})"
    source, target, path_target, typed_paths = (work / f"{name}.tcalc" for name in (
        "source", "target", "path-target", "typed-paths"))
    driver = work / "compile-guarded.metta"
    driver.write_text("\n".join((opening, compile_theory(module, "Source", source),
                                 compile_theory(module, "Target", target),
                                 compile_theory(module, "PathTarget", path_target),
                                 compile_theory(module, "TypedPaths", typed_paths), "")))
    compiled = run(binary, driver).splitlines()[1:]
    assert compiled == ['(compiled "Source" 4 1)', '(compiled "Target" 4 1)', '(compiled "PathTarget" 5 1)',
                        '(compiled "TypedPaths" 5 0)'], compiled
    assert '(scope (sorts "Expr") (x0. (path ' in path_target.read_text()

    def providers(sort, allowed):
        return (f'(relation-table "Allowed" (sorts "{sort}") (tuple ("{allowed}")))',
                f'(collection-members "Member" (sorts (HashSet "{sort}") "{sort}"))')

    supplied = providers("Term", "A")
    received = providers("Expr", "Z")
    missing = providers("Expr", "B")

    def read(program, relations, name, request):
        path = work / f"{name}.tcalc"
        path.write_text("\n".join((program.read_text(), *relations, request, "")))
        return run(binary, "--lang", "tcalc", path).splitlines()

    def claim(name, request):
        [witness, state] = read(source, supplied, name, f"(prove {request})")
        assert state.startswith("(proof proved "), (name, state)
        return f"(prove {request} {witness})"

    scoped = claim("scoped", '"Term" ("Box" (q. ("Gate" ("A")))) ~> ("Box" (q. ("Done" ("A"))))')
    picked = claim("picked", '"Term" ("Choose" ("Tray" ("A") ("B"))) ~> ("Done" ("B"))')
    other = claim("picked-other", '"Term" ("Choose" ("Tray" ("A") ("B"))) ~> ("Done" ("A"))')
    both = claim("both", '"Term" ("Audit" ("Tray" ("A") ("B"))) ~> ("Done" ("B"))')
    compound = claim("picked-compound", '"Term" ("Choose" ("Tray" ("Probe" ("A")) ("Done" ("B")))) ~> ("Done" ("Done" ("B")))')
    equation = claim("equation", '"Term" ("Done" ("A")) = ("Reveal" ("A"))')
    assert "(member-proof 1)" in picked, picked
    assert "(member-proof 0)" in compound, compound
    malformed = work / "wrong-guard.module"
    original = module.read_text()
    changed = original.replace('Release . value:Expr | "Allowed"', 'Release . value:Expr | "Forbidden"', 1)
    assert changed != original
    malformed.write_text(changed)
    longer = work / "two-step-guard.module"
    changed = original.replace('Validate . value:Expr |- "Check"(value) ~> "Ready"(value);',
                               'Validate . value:Expr |- "Check"(value) ~> "Visible"(value);\n'
                               '      Confirm . value:Expr |- "Visible"(value) ~> "Ready"(value);', 1)
    assert changed != original
    longer.write_text(changed)
    # Each new receiver still needs one proper step at just one site.
    # The source of that premise now has a two-step image.
    at_scope = work / "one-scoped-step.module"
    changed = changed.replace('"Allowed"(value), "Check"(value) ~> "Ready"(value)',
                              '"Allowed"(value), "Check"(value) ~>* "Ready"(value)', 1)
    at_scope.write_text(changed)
    at_member = work / "one-member-step.module"
    changed = changed.replace('scopedStep([Expr]', 'scopedPath([Expr]', 1)
    at_member.write_text(changed)

    def relation_atom(declarations):
        return f'(relations {" ".join(declarations)})'

    translations = {"A": '"Z"()', "Probe": '"Check"(x)', "Gate": '"Start"(x)',
                    "Reveal": '"Visible"(x)', "Choose": '"Take"(items)', "Box": '"Keep"(^v.?f[v])'}
    templates = " ".join(f'("{name}" {json.dumps(body)})' for name, body in translations.items())
    collapsed = templates.replace(json.dumps(translations["A"]), json.dumps('"B"()'), 1)
    driver = work / "guarded-maps.metta"
    driver.write_text(f'''{opening}
(= (mapping $target $theory $operators)
   (gslt:check-inference-path-map ({json.dumps(str(module))} "Source") ($target $theory) LNil
     (interpret (sorts ("Term" "Expr")) $operators (judgments)) "budget=6000"))
(= (checked) (mapping {json.dumps(str(module))} "Target" (operators {templates})))
(= (path-map) (mapping {json.dumps(str(module))} "PathTarget" (operators {templates})))
!(gslt:transport-theory-path-in (checked) {scoped} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-path-in (checked) {picked} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-path-in (checked) {compound} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-computation-in (checked) {equation}
     {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-path-in (checked) {scoped} {relation_atom(supplied)} {relation_atom(missing)} "budget=6000")
!(gslt:transport-theory-path-in (mapping {json.dumps(str(module))} "Target" (operators {collapsed}))
   {picked} {relation_atom(supplied)} {relation_atom(missing)} "budget=6000")
!(gslt:transport-theory-path-in (mapping {json.dumps(str(module))} "Target" (operators {collapsed}))
   {other} {relation_atom(supplied)} {relation_atom(missing)} "budget=6000")
!(gslt:transport-theory-path-in (mapping {json.dumps(str(module))} "Target" (operators {collapsed}))
   {both} {relation_atom(supplied)} {relation_atom(missing)} "budget=6000")
!(gslt:transport-theory-path-in (checked) {both} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(mapping {json.dumps(str(longer))} "Target" (operators {templates}))
!(mapping {json.dumps(str(at_scope))} "Target" (operators {templates}))
!(mapping {json.dumps(str(at_member))} "Target" (operators {templates}))
!(gslt:transport-theory-path-in (mapping {json.dumps(str(longer))} "Target" (operators {templates}))
   {scoped} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(mapping {json.dumps(str(malformed))} "Target" (operators {templates}))
!(gslt:transport-theory-path-in (path-map) {scoped} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-computation-in (path-map) {equation}
     {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
''')
    readings = run(binary, driver).splitlines()[1:]
    assert len(readings) == 16, [line[:180] for line in readings]
    (opened, member, compound_member, law, denied, quotient, same_member, merged,
     separated, at_law, at_binder, at_each, path_needed, no_image, scoped_path, path_law) = readings
    assert all(line.startswith("(Transported ") for line in (opened, member, compound_member, law)), (
        opened, member, compound_member, law)
    assert '"Release" (at 0 0)' in opened and '"Validate"' in opened and '(tuple ("Z"))' in opened, opened
    assert '(scope (sorts "Expr" "Expr")' in opened, opened
    assert '"Select"' in member and '(member-proof 0)' in member, member
    assert '"Select"' in compound_member and '(member-proof 1)' in compound_member, compound_member
    assert '"Expose"' in law and '(tuple ("Z"))' in law and '"Validate"' in law, law
    assert denied.startswith('(gslt:invalid "the target does not replay the image of the computation"'), denied
    # The two original ordinals select the same receiving set member.
    assert "(member-proof 0)" in other and "(member-proof 1)" in picked
    assert quotient == same_member and "(member-proof 0)" in quotient, (quotient, same_member)
    for label, line, facts, count in (("collapsed", quotient, missing, 0),
                                      ("merged", merged, missing, 1),
                                      ("separated", separated, received, 2)):
        assert line.startswith("(Transported "), line
        proof = line.removeprefix("(Transported ")[:-1]
        assert proof.count('"Validate"') == count, proof
        trace = read(target, facts, label, f"(read-proof {proof})")
        assert trace[-1].startswith("(proof checked "), trace
        if label != "separated":
            # The proof is at the one receiving class, independently of
            # whether the source image was printed with both occurrences.
            normal = proof.replace('("Tray" ("B") ("B"))', '("Tray" ("B"))')
            trace = read(target, facts, f"{label}-one", f"(read-proof {normal})")
            assert trace[-1].startswith("(proof checked "), trace
        if label == "merged":
            child = ('(step "Expr" ("Check" ("B")) ("Ready" ("B")) '
                     '(witness (rewrite "Validate" (at) ("Ready" ("B")))))')
            assert child in proof
            for n, changed in enumerate(("", f"{child} {child}")):
                wrong = proof.replace(child, changed)
                trace = read(target, facts, f"wrong-count-{n}", f"(read-proof {wrong})")
                assert trace[-1].startswith("(proof invalid-witness "), trace
        if label == "collapsed":
            wrong = proof.replace("(member-proof 0)", "(member-proof 1)")
            trace = read(target, facts, "no-second-member", f"(read-proof {wrong})")
            assert trace[-1].startswith("(proof invalid-witness "), trace
    assert at_law == '(TransportPending equation-premises "Show")', at_law
    assert at_binder == '(TransportPending rewrite-premises "Cross")', at_binder
    assert at_each == '(TransportPending rewrite-premises "AuditAll")', at_each
    assert path_needed == at_law, path_needed
    assert no_image == '(TransportPending rewrite-premises "Cross")', no_image
    for label, line in (("scoped", opened), ("member", member), ("compound-member", compound_member), ("equation", law)):
        proof = line.removeprefix("(Transported ")[:-1]
        trace = read(target, received, f"receiving-{label}", f"(read-proof {proof})")
        assert trace[-1].startswith("(proof checked "), trace
        if label == "member":
            changed = proof.replace("(member-proof 0)", "(member-proof 1)")
            trace = read(target, received, "receiving-wrong-member", f"(read-proof {changed})")
            assert trace[-1].startswith("(proof invalid-witness "), trace
    for label, line in (("scoped-path", scoped_path), ("path-equation", path_law)):
        assert line.startswith("(Transported "), line
        assert '(rewrite "Validate"' in line and '(rewrite "Confirm"' in line, line
        proof = line.removeprefix("(Transported ")[:-1]
        trace = read(path_target, received, f"receiving-{label}", f"(read-proof {proof})")
        assert trace[-1].startswith("(proof checked "), trace
        wrong_relation = path_target.read_text().replace('(path ', '(step ')
        wrong = work / "one-firing-target.tcalc"
        wrong.write_text(wrong_relation)
        trace = read(wrong, received, f"receiving-wrong-grade-{label}", f"(read-proof {proof})")
        assert trace[-1].startswith("(proof invalid-witness "), trace
    receiving_goal = '"Expr" ("Keep" (x. ("Start" ("Z")))) ~> ("Keep" (x. ("Done" ("Z"))))'
    trace = read(path_target, received, "search-path-premise", f"(prove {receiving_goal})")
    assert '"Validate"' in trace[0] and '"Confirm"' in trace[0] and trace[-1].startswith("(proof proved "), trace
    mixed_goal = '"Verdict" ("Ask" ("Key")) ~> ("Grant" ("Key"))'
    [witness, state] = read(typed_paths, (), "nested-typed-path", f"(prove {mixed_goal})")
    assert state.startswith("(proof proved "), (witness, state)
    assert '(prove (sorts "Input" "Output")' in witness and '(prove "Index" ^0 ~>* ^0 (witness))' in witness, witness
    assert all(f'"{label}"' in witness for label in ("Represent", "Kick", "Return")), witness
    for label, proof, status in (("good", witness, "checked"),
                                 ("broken", witness.replace('(rewrite "Return"', '(rewrite "Kick"', 1), "invalid-witness")):
        trace = read(typed_paths, (), f"replay-nested-{label}", f"(read-proof (prove {mixed_goal} {proof}))")
        assert trace[-1].startswith(f"(proof {status} "), trace
    at_input = '(Arrow "Input" "Input")'
    at_output = '(Arrow "Output" "Output")'
    for label, sorts, status in (("same", at_input, "checked"),
                                ("between", f"(sorts {at_input} {at_output})", "invalid-witness")):
        trace = read(typed_paths, (), f"empty-{label}",
                     f"(read-proof (prove {sorts} (a. a) ~>* (b. b) (witness)))")
        assert trace[-1].startswith(f"(proof {status} "), trace
    trace = read(typed_paths, (), "circular-path", '(prove "Verdict" ("Recheck" ("Key")) ~> ("Missing"))')
    assert trace[-1].startswith("(proof refused "), trace
    trace = read(typed_paths, (), "path-inference", '(query arrived ("Key"))')
    assert trace[-1] == '(queried arrived answered)', trace
    print("Guarded rule images replay with the selected premises in the receiving frame.")
    check_path_premise(binary, work, opening)
    check_path_lifting(binary, work, opening)
    check_collection_contexts(binary, work)
    check_reading_images(binary, work / "reading-images")


if __name__ == "__main__":
    main()
