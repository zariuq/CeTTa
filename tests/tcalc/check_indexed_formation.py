#!/usr/bin/env python3
"""Check dependent constructor formation through the authored Transform route."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def check_dependent_images(binary):
    """The final sort must match the preceding fields, including those under a binder."""
    from guest_derivations import execute
    for width in (1, 2, 7, 8, 12, 24, 32, 63, 64, 65, 127, 128, 257):
        names = [f"x{j}" for j in range(width)]
        body = '(result ("Fibre" ' + " ".join(names) + '))'
        for name in reversed(names):
            body = f'(Pi "Nat" ({name}. {body}))'
        program = f'''(step one)
(native-binder lam)
(result-sort "Zero" "Nat")
(result-sort "One" "Nat")
(telescope "Pack" {body})
'''
        fields = ['("Zero")' if j % 3 else '("One")' for j in range(width)]

        def response(expected, work):
            query = f'(successors ("Fibre" {" ".join(expected)}) ("Pack" {" ".join(fields)}))'
            [line] = execute(binary, program, query, work)
            return line

        assert response(fields, 1).startswith("(successors unfinished ")
        assert response(fields, 100000).startswith("(successors complete ")
        for pos in {0, width // 2, width - 1}:
            changed = fields.copy()
            changed[pos] = '("One")' if fields[pos] == '("Zero")' else '("Zero")'
            assert response(changed, 100000).startswith("(successors refused ")


def check_listing_formation(binary):
    """Only a formed state can have a complete empty set of successors."""
    from guest_derivations import execute
    plain = '''(step one)
(native-binder lam)
(result-sort "Zero" "Nat")
(result-sort "One" "Nat")
(telescope "Mk" (Pi "Nat" (n. (result ("Tag" n)))))
'''
    conditional = '''(mode ok (in $n) (sorts "Nat"))
(infer ZeroOnly --- (ok ("Zero")))
(rewrite Next (at "Nat" ("Zero") ~> ("One") (when (relation "ok" (sorts "Nat") ("Zero")))))
'''
    for program in (plain, plain + conditional):
        for op in ("successors", "outgoing", "derivations", "reachable"):
            def listing(index, work):
                query = f'({op} ("Tag" ("Zero")) ("Mk" ("{index}")))'
                return execute(binary, program, query, work)

            [wrong] = listing("One", 15000)
            assert wrong.startswith(f"({op} refused "), (op, wrong)
            [limited] = listing("Zero", 1)
            assert limited.startswith(f"({op} unfinished "), (op, limited)
            *rows, status = listing("Zero", 15000)
            assert status.startswith(f"({op} complete "), (op, status)
            assert len(rows) == int(op == "reachable"), (op, rows)


def check_receipt_arity(binary):
    """A received proof must use the input and output counts of its judgment."""
    from guest_derivations import execute
    program = '''(step one)
(native-binder lam)
(result-sort "Zero" "Nat")
(mode mark (in $n) (out $v) (sorts "Nat" "Nat"))
(infer Mark --- (mark ("Zero") ("Zero")))
'''
    answers = execute(binary, program, '(derive mark ("Zero"))', 10000)
    [receipt] = [row for row in answers if row.startswith("(derivation ")]

    def replay(proof):
        return execute(binary, program, f"(read-judgment {proof})", 10000)

    [accepted] = replay(receipt)
    assert accepted.startswith("(judgment-proof checked "), accepted
    port = '(arguments ("Zero"))'
    prefix, middle, suffix = receipt.split(port)
    extra = '(arguments ("Zero") ("Zero"))'
    for given, returned in ((port, extra), (extra, port)):
        assert replay(prefix + given + middle + returned + suffix) == ["(judgment-proof invalid)"]


def check_declaration_domains(binary, work, library):
    """Check all declared indices even in the absence of an application."""
    base = Path(__file__).with_name("calculator") / "fixtures" / "inductives_with_sort_params.module"
    original = base.read_text()
    variants = [
        ("ordered", "MkT (n : Nat) : TagV n", "MkT (n : Nat, t : TagV n) : TagV (Succ n)", None),
        ("field", "MkT (n : Nat)", "MkT (n : Nat, t : TagV (Succ n))", None),
        ("shadow", "MkP[X] . x:X |- \"mkp\" x", "MkP[X] . X:X |- \"mkp\" X", None),
        ("different", "MkT (n : Nat) : TagV n", "MkT (n : Nat) : Nat", '("MkT" "TagV"'),
        ("omitted", " : TagV n;", " : TagV;", '("MkT" "TagV"'),
        ("extra", " : TagV n;", " : TagV n n;", '("MkT" "TagV"'),
        ("wrong-sort", " : TagV n;", " : TagV Nat;", '(lbl term "MkT")'),
        ("unknown", " : TagV n;", " : TagV (Unknown n);", '(lbl term "MkT")'),
        ("field-order", "MkT (n : Nat)", "MkT (t : TagV n, n : Nat)", '(lbl term "MkT")'),
        ("bad-field", "MkT (n : Nat)", "MkT (n : Nat, t : TagV Nat)", '(lbl term "MkT")'),
        ("bad-domain", "MkT (n : Nat)", "MkT (n : Nat, t : BoxP Zero)", '(lbl term "MkT")'),
        ("repeated", "Zero () : Nat;", "Zero () : Nat; Zero () : Nat;", '"Zero"'),
        ("unused", "    Rewrites {", "    Judgments { missing[n : Nat, t : TagV]; }\n    Rewrites {",
         '(lbl judgment "missing")'),
    ]
    driver = work / "declaration-domains.metta"
    lines = [f'!(import! &self {json.dumps(str(library))})']
    for name, old, new, _ in variants:
        assert original.count(old) == 1, (name, old)
        path = work / f"declaration-{name}.module"
        path.write_text(original.replace(old, new))
        lines.append(compile_theory(path, "", path.with_suffix(".tcalc")))
    driver.write_text("\n".join(lines) + "\n")
    output = run(binary, driver).splitlines()
    assert output[0] == "true", output
    for (name, _, _, fault), line in zip(variants, output[1:], strict=True):
        if fault is None:
            assert line == '(compiled "" 2 0)', (name, line)
            text = (work / f"declaration-{name}.tcalc").read_text()
            if name == "ordered":
                assert '(result ("TagV_" ("Succ" n)))' in text
            if name == "shadow":
                assert '(X_. (Pi X_ (X. (result ("BoxP" X_))))' in text
        else:
            assert line.startswith("(gslt:invalid ") and fault in line, (name, line)


def check_interface_domains(binary, work, library):
    """In an interface of operations a later domain can name an earlier parameter, also below a binder."""
    page = work / "interfaces.module"
    page.write_text("Module Interfaces {\n" + "".join(
        f"  Theory {name}() {{ Operations {{ Nat () : Type; Vec (n : Nat) : Type; P (n : Nat, v : Vec n) : Type;\n"
        f"    Q (h : [n : Nat, v : Vec n] P {first} v) : Type; }} }}\n" for name, first in (("Right", "n"), ("Wrong", "v"))) + "}\n")
    driver = work / "interfaces.metta"
    driver.write_text("\n".join([f"!(import! &self {json.dumps(str(library))})", *(
        f"""!(case (gslt:read-module-theory {json.dumps(str(page))} "{name}")
  (((gslt:language $_) (accepted "{name}")) ((gslt:invalid $why $_1) (invalid "{name}" $why)) ($other $other)))"""
        for name in ("Right", "Wrong")), ""]))
    output = run(binary, driver).splitlines()
    assert output[1:] == ['(accepted "Right")', '(invalid "Wrong" "incompatible sorts")'], output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path, help="directory containing the GSLT module and examples libraries")
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    check_listing_formation(binary)
    check_dependent_images(binary)
    check_receipt_arity(binary)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    check_declaration_domains(binary, work, library)
    check_interface_domains(binary, work, library)
    module = Path(__file__).with_name("indexed_formation.module").resolve(strict=True)
    compiler = work / "compile-indexed.metta"
    theories = {name: work / f"{name}.tcalc"
                for name in ("Families", "Growing", "Branches", "WithEquality", "Operations")}
    compiler.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(module, name, compiled) for name, compiled in theories.items()), "",
    ]))
    output = run(binary, compiler).splitlines()
    assert output[1:] == ['(compiled "Families" 2 1)', '(compiled "Growing" 3 1)',
                          '(compiled "Branches" 8 1)', '(compiled "WithEquality" 2 1)',
                          '(compiled "Operations" 5 1)'], output
    theory = theories["Families"].read_text()
    growth = theories["Growing"].read_text()
    assert '(telescope "Cons" (Pi "Type" (A. (Pi "Nat" (n. (Pi A (value.' in theory, theory
    assert '(context "Cons" 2)' in theory, theory
    assert '(rewrite "Grow" (at (sorts ("Vector" $A ("Succ" $n)) ("Vector" $A ("Succ" ("Succ" $n))))' in growth

    def observe(name, claim, *, program=theory, witness=None):
        return run(binary, "--lang", "tcalc", write_goal(work, name, program, claim, witness)).splitlines()

    def proof(name, claim, expected, *, program=theory):
        witness, result = observe(name, claim, program=program)
        assert result.startswith('(proof proved ') and expected in witness, (name, witness, result)
        [checked] = observe(f"{name}-replay", claim, program=program, witness=witness)
        assert checked.startswith('(proof checked '), (name, checked)
        return witness

    nat = '("Nat")'
    zero = '("Zero")'
    one = f'("Succ" {zero})'
    empty_sort = f'("Vector" {nat} {zero})'
    one_sort = f'("Vector" {nat} {one})'
    empty = f'("Nil" {nat})'
    single = f'("Cons" {nat} {zero} {zero} {empty})'
    changed = f'("Cons" {nat} {zero} {one} {empty})'
    proof("constructor", f'(prove (sorts {empty_sort} {one_sort}) {empty} ~> {single})', '(rewrite "AddZero" (at)')
    proof("payload", f'(prove {one_sort} {single} ~> {changed})', '(rewrite "Next" (at 2)')
    two_sort = f'("Vector" {nat} ("Succ" {one}))'
    grown = f'("Cons" {nat} {one} {zero} {single})'
    proof("grow", f'(prove (sorts {one_sort} {two_sort}) {single} ~> {grown})', '(rewrite "Grow" (at)', program=growth)
    alias = f'("Cons" {nat} {zero} ("ZeroAlias") {empty})'
    alpha = f'(x. ("Cons" {nat} {one} x {alias}))'
    beta = f'(y. ("Cons" {nat} {one} y {single}))'
    proof("conversion", f'(prove (Arrow "Nat" {two_sort}) {alpha} = {beta})', '(forward "Alias" (at 0 3 2)')
    assert observe("declared-universe", '(prove "Higher" ("Marker") = ("Marker"))')[-1].startswith('(proof proved ')

    branches = theories["Branches"].read_text()
    replies = observe("branching-sorts", '("Seed")', program=branches)
    assert {line for line in replies if line.startswith('(outcome ')} == {
        f'(outcome ("Tag" {v}))' for v in (zero, one)
    }, replies
    assert '(finished true)' in replies[-1], replies
    claims = [f'(prove (sorts "Request" ("TaggedValue" {v})) ("Seed") ~> ("Tag" {v}))' for v in (zero, one)]
    witnesses = [proof(f"choice-{i}", claim, '(rewrite "TagChoice" (at)', program=branches)
                 for i, claim in enumerate(claims)]
    _, _, other_premise = witnesses[0].partition(' (premises ')
    selected, tail, _ = witnesses[1].partition(' (premises ')
    assert other_premise and tail, witnesses
    bad = observe("changed-guard", claims[1], program=branches, witness=selected + tail + other_premise)
    assert bad[-1].startswith('(proof invalid-witness '), bad
    relayed = proof("dependent-premise", claims[1].replace('("Seed")', '("Probe")'), '(rewrite "Relay" (at)', program=branches)
    assert f'(step (sorts "Request" ("TaggedValue" {one})) ("Seed") ("Tag" {one})' in relayed, relayed
    assert '(step (sorts ("TaggedValue" $n) ("TaggedValue" $m)) ("SourceTag" $n) ("Tag" $m))' in branches
    lookup = f'(prove (sorts "Request" ("TaggedValue" {one})) ("Lookup" {one}) ~> ("Tag" {one}))'
    homogeneous = proof("equal-premise-sorts", lookup, '(rewrite "LookupTag" (at)', program=branches)
    assert f'(step ("TaggedValue" {one}) ("SourceTag" {one}) ("Tag" {one})' in homogeneous, homogeneous

    operations = theories["Operations"].read_text()
    tagged_sort = f'("TaggedValue" {zero})'
    marked = f'("Tag" {zero})'
    pick = f'("Pick" {zero} (i. ("Tag" i)))'
    proof("operation-with-dependent-body", f'(prove {tagged_sort} {pick} ~> {marked})',
          '(rewrite "Read" (at)', program=operations)
    wrong_pick = f'("Pick" {zero} (i. {marked}))'
    assert observe("body-uses-outer-index", f'(prove {tagged_sort} {wrong_pick} ~> {marked})',
                   program=operations)[-1].startswith('(proof refused ')
    nested = f'("PickNested" {zero} (i. (v. v)) {marked})'
    nested_claim = f'(prove {tagged_sort} {nested} = {nested})'
    assert observe("dependent-domain-under-two-binders", nested_claim,
                   program=operations)[-1].startswith('(proof proved ')
    both_binders = f'("PickNested" {zero} (i. (v. ("Tag" i))) {marked})'
    for name, value in (("dependent-witness", nested), ("dependent-index", both_binders)):
        proof(name, f'(prove {tagged_sort} {value} ~> {marked})',
              '(rewrite "ReadNested" (at)', program=operations)
    retain = f'("Retain" {one} (i. (v. v)))'
    closed = f'("Close" {one} (v. v))'
    proof("substitute-under-retained-binder", f'(prove ("TaggedValue" {one}) {retain} ~> {closed})',
          '(rewrite "RetainBody" (at)', program=operations)
    wrong_nested = nested.replace('(v. v)', '(v. ("Tag" ("Zero")))')
    assert observe("wrong-nested-fibre", f'(prove {tagged_sort} {wrong_nested} = {wrong_nested})',
                   program=operations)[-1].startswith('(proof refused ')

    function_sort = '(Pi "Nat" (i. (Pi ("TaggedValue" i) (v. ("TaggedValue" i)))))'
    result_sort = f'(Arrow {function_sort} {tagged_sort})'
    neutral = f'(f. (@apply f {zero} {marked}))'
    renamed = f'(g. (@apply (@apply g {zero}) {marked}))'
    for name, value in (("dependent-application", neutral), ("nested-dependent-application", renamed)):
        reflexive = f'(prove {result_sort} {value} = {value})'
        proof(name, reflexive, '(witness)', program=operations)
    wrong_index = f'(f. (@apply f {one} {marked}))'
    assert observe("unformed-dependent-argument", f'(prove {result_sort} {wrong_index} = {wrong_index})',
                   program=operations)[-1].startswith('(proof refused ')
    wrong_result = f'(Arrow {function_sort} ("TaggedValue" {one}))'
    assert observe("unformed-dependent-result", f'(prove {wrong_result} {neutral} = {neutral})',
                   program=operations)[-1].startswith('(proof refused ')

    nested_rule = next(line for line in operations.splitlines() if line.startswith('(rewrite "ReadNested" '))
    correct = '(@apply (x1. (@apply $p x1 x0)) $x)'
    wrong = '(@apply (x1. (@apply $p x1 x0)) ("Tag" ("Succ" $n)))'
    assert correct in nested_rule, nested_rule
    wrong_application = operations.replace(nested_rule, nested_rule.replace(correct, wrong))
    path = write_goal(work, "wrong-nested-application", wrong_application, '')
    refused = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
    assert refused.returncode == 2 and 'incompatible sorts in the contextual template for ReadNested' in refused.stderr, refused

    under_binder = branches + '''
(result-sort "Begin" "Job")
(result-sort "Done" "Job")
(rewrite CheckBody (at "Job" ("Begin") ~> ("Done")
  (when (scope (sorts "Nat") (n. (step ("TaggedValue" n) ("SourceTag" n) ("Tag" n)))))))
'''
    scope_claim = '(prove "Job" ("Begin") ~> ("Done"))'
    scoped = proof("indexed-scope", scope_claim, '(rewrite "CheckBody" (at)', program=under_binder)
    assert '(scope (sorts "Nat") (lam (step ("TaggedValue" ^0)' in scoped, scoped
    wrong_scope = scoped.replace('(scope (sorts "Nat")', '(scope (sorts "Type")', 1)
    bad_scope = observe("changed-scope", scope_claim, program=under_binder, witness=wrong_scope)
    assert bad_scope[-1].startswith('(proof invalid-witness '), bad_scope

    equations = theories["WithEquality"].read_text()
    pad = f'("Pad" {nat} {one})'
    eq = f'(prove {empty_sort} {empty} = {pad})'
    [paired] = observe("reverse-typed-equation", eq, program=equations,
                       witness=f'(witness (reverse "Forget" (at) {pad}))')
    assert paired.startswith('(proof checked '), paired

    for name, value, sort in (
        ("wrong-index", single, empty_sort),
        ("wrong-tail", f'("Cons" {nat} {zero} {zero} {single})', one_sort),
        ("wrong-payload", f'("Cons" {nat} {zero} {empty} {empty})', one_sort),
        ("missing-field", f'("Cons" {nat} {zero} {zero})', one_sort),
        ("wrong-universe", '("Marker")', '"Type"'),
    ):
        # Reflexivity isolates formation from the existence of a rewrite.
        result = observe(name, f'(prove {sort} {value} = {value})')
        assert result[-1].startswith('(proof refused '), (name, result)

    index_context = theory + '(context "Cons" 1)\n'
    outcomes = observe("dependent-frame", single, program=index_context)
    assert {line for line in outcomes if line.startswith('(outcome ')} == {f'(outcome {changed})'}, outcomes
    assert '(finished true)' in outcomes[-1], outcomes

    out_of_scope = '(native-binder lam)\n(telescope C (Pi ^0 (x. (result "Nat"))))\n'
    path = write_goal(work, "unbound-sort", out_of_scope, '')
    refused = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
    assert refused.returncode == 2 and 'bound variable is outside its binder' in refused.stderr, refused

    # The place where a law is used gives the variables of its sort. All others come from the left side or a premise.
    path = write_goal(work, "sort-of-the-place", theory + '(rewrite Empty (at ("Vector" $A ("Zero")) $x ~> ("Nil" $A)))\n', '')
    read = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
    assert read.returncode == 0, read
    for law, reason in (
            ('(rewrite Foreign (at ("Vector" $A ("Zero")) $x ~> ("Nil" $B)))',
             'a rewrite uses only the variables bound by its left side'),
            ('(rewrite Foreign (at (sorts "Nat" ("Vector" ("Nat") $n)) ("Zero") ~> ("Nil" ("Nat"))))',
             "endpoint sorts use the variables of the rewrite's terms and premises"),
            ('(equation Foreign (at "Nat" $x = $y (when (relation "known" (sorts "Type" $A) $A $x))))',
             'a relation premise needs a name and a declared sort for each argument'),
            # A constant has one sort, so no law can hold for it at all of them.
            ('(rewrite Foreign (at $A ("Zero") ~> ("Succ" ("Zero"))))',
             'incompatible sorts in the contextual template for Foreign')):
        path = write_goal(work, "unbound-endpoint", theory + law + '\n', '')
        refused = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
        assert refused.returncode == 2 and reason in refused.stderr, (law, refused)

    if options.gslt_source:
        sources = options.gslt_source.resolve(strict=True)
        imports = f'(LCons {json.dumps(str(sources / "module"))} (LCons {json.dumps(str(sources / "examples"))} LNil))'
        joined = Path(__file__).with_name("indexed_append.module").resolve(strict=True)
        program_file = work / "append-with-signature.tcalc"
        compiler.write_text(f'''!(import! &self {json.dumps(str(library))})
!(case (gslt:compile-inferences {json.dumps(str(joined))} "" {imports})
  (((Compiled $rules $frames $text)
    (let $written (fs:write {json.dumps(str(program_file))} $text) (compiled $rules $frames)))
   ($error $error)))
''')
        lowered = run(binary, compiler).splitlines()
        assert lowered[-1] == '(compiled 4 0)', lowered
        append = program_file.read_text()
        original_index = f'("Add" {one} {zero})'
        tail_index = f'("Add" {zero} {zero})'
        formed_index = f'("Succ" {tail_index})'
        from_sort = f'("Vec" {nat} {original_index})'
        to_sort = f'("Vec" {nat} {formed_index})'
        application = f'("Append" {nat} {one} {zero} {single} {empty})'
        result = f'("Cons" {nat} {tail_index} {zero} ("Append" {nat} {zero} {zero} {empty} {empty}))'
        claim = f'(prove (sorts {from_sort} {to_sort}) {application} ~> {result})'
        proof("authored-append", claim, '(rewrite "AppendCons" (at)', program=append)
        changing = f'(prove "Type" {from_sort} = {to_sort})'
        witness = proof("form-index-by-conversion", changing, '(forward "LengthSucc" (at 1)', program=append)
        wrong_index = f'(prove "Type" {from_sort} = ("Vec" {nat} {zero}))'
        assert observe("changed-conversion-index", wrong_index, program=append,
                       witness=witness)[-1].startswith('(proof invalid-witness ')
        wrong_argument = claim.replace(application, f'("Append" {nat} {one} {zero} {empty} {empty})')
        assert observe("unformed-append", wrong_argument, program=append)[-1].startswith('(proof refused ')

    print("Indexed families and operations preserve dependent formation and proof replay.")


if __name__ == "__main__":
    main()
