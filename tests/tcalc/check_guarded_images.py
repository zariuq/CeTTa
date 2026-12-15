#!/usr/bin/env python3
"""Carry ordered guard evidence into an independently checked receiving theory."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run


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

    def relation_atom(declarations):
        return f'(relations {" ".join(declarations)})'

    translations = {"A": '"Z"()', "Probe": '"Check"(x)', "Gate": '"Start"(x)',
                    "Reveal": '"Visible"(x)', "Choose": '"Take"(items)', "Box": '"Keep"(^v.?f[v])'}
    templates = " ".join(f'("{name}" {json.dumps(body)})' for name, body in translations.items())
    collapsed = templates.replace(json.dumps(translations["A"]), json.dumps('"B"()'), 1)
    driver = work / "guarded-maps.metta"
    driver.write_text(f'''{opening}
(= (mapping $target $theory $operators)
   (gslt:check-transform-path-map ({json.dumps(str(module))} "Source") ($target $theory) LNil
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
!(gslt:transport-theory-path-in (mapping {json.dumps(str(longer))} "Target" (operators {templates}))
   {scoped} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(mapping {json.dumps(str(malformed))} "Target" (operators {templates}))
!(gslt:transport-theory-path-in (path-map) {scoped} {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
!(gslt:transport-theory-computation-in (path-map) {equation}
     {relation_atom(supplied)} {relation_atom(received)} "budget=6000")
''')
    readings = run(binary, driver).splitlines()[1:]
    assert len(readings) == 13, [line[:180] for line in readings]
    (opened, member, compound_member, law, denied, quotient, same_member, merged,
     separated, path_needed, no_image, scoped_path, path_law) = readings
    assert all(line.startswith("(Transported ") for line in (opened, member, compound_member, law)), (
        opened, member, compound_member, law)
    assert '"Release" (at 0 0)' in opened and '"Validate"' in opened and '(tuple ("Z"))' in opened, opened
    assert '(scope (sorts "Expr" "Expr")' in opened, opened
    assert '"Select"' in member and '(member-proof 0)' in member, member
    assert '"Select"' in compound_member and '(member-proof 1)' in compound_member, compound_member
    assert '"Expose"' in law and '(tuple ("Z"))' in law and '"Validate"' in law, law
    assert denied.startswith('(gslt:refused "the target does not replay the image of the computation"'), denied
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
    assert path_needed.startswith('(TransportPending raw-premise-step '), path_needed
    assert '"Validate"' in path_needed and '"Confirm"' in path_needed, path_needed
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


if __name__ == "__main__":
    main()
