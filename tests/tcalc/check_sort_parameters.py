#!/usr/bin/env python3
"""Check inferred sort instances on declarations, closed terms and judgments."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_formation_alternatives import alternatives
from check_schema_transport import check_schemas
from guest_derivations import display, execute, forms
from direct_observations import Probe


CASES = {
    "SortParameters": ("Families", [
        ('(prove "(Fst \\"pr.mk\\"(Atom, Nil))" "~>" "Atom")', "First"),
        ('(prove "(Fst \\"pr.mk\\"(Atom, Nil))" "~>" "Nil")', "refused"),
        ('(prove "(Bind Atom ^x.x)" "~>" "Atom")', "Open"),
        ('(prove "Missing" "~>" "\\"opt.none\\"()")', "Absent"),
        ('(prove "(Both Atom Nil)" "~>" "\\"pr.mk\\"(\\"pr.mk\\"(Atom, Nil), \\"pr.mk\\"(Nil, Atom))")', "Mirror"),
        ('(derivations "(Both Atom Nil)")', "derivations"),
    ]),
    "SortParameterContexts": ("Operations", [
        ('(prove "\\"fn.ap\\"(\\"fn.lam\\"(^x.x), Atom)" "~>" "Atom")', "Apply"),
        ('(prove "\\"entries\\"()" "~>" "[\\"pr.mk\\"(Atom, Nil)]")', "Entries"),
        ('(prove "\\"force\\"(\\"delay\\"(Atom))" "=" "Atom")', "Force"),
        ('(derive "Seen" ("Atom"))', "Distinct"),
        ('(derive "Copy" ("Atom" "Atom"))', "CopySeen"),
        ('(derive "Seen" ("Other"))', "refused"),
    ]),
    "ApplicationSpines": ("Expressions", [
        ('(prove "(Spine Universe Empty)" "~>" "(PairOf Universe Empty)")', "AtUniverse"),
        ('(prove "(Spine (Apply (Apply Universe Variable) Universe) Empty)" "~>" '
         '"(PairOf Universe (Cons Variable (Cons Universe Empty)))")', "Peel"),
        ('(prove "(Spine (Apply (Apply Universe Variable) Universe) Empty)" "~>" '
         '"(PairOf Universe (Cons Universe (Cons Variable Empty)))")', "refused"),
        ('(prove "(Map (Value Variable) ^x.Done)" "~>" "(Value Done)")', "MapValue"),
        ('(prove "\\"Present\\"[Expr](\\"Missing\\"())" "~>" "No")', "HasNone"),
        ('(prove "\\"Present\\"[Exprs](\\"Missing\\"())" "~>" "Yes")', "refused"),
        ('(prove "(Spine Variable Empty)" "~>" "(PairOf Variable Empty)")', "AtVariable"),
        ('(prove "(Spine Universe (Cons Variable Empty))" "~>" '
         '"(PairOf Universe (Cons Variable Empty))")', "AtUniverse"),
        ('(prove "(Spine (Apply (Apply Variable Universe) Variable) Empty)" "~>" '
         '"(PairOf Variable (Cons Universe (Cons Variable Empty)))")', "Peel"),
        ('(prove "(Spine (Apply (Apply Variable Universe) Variable) Empty)" "~>" '
         '"(PairOf Variable (Cons Variable (Cons Universe Empty)))")', "refused"),
        ('(prove "(Map (Value Variable) ^x.(Apply Universe x))" "~>" '
         '"(Value (Apply Universe Variable))")', "MapValue"),
        ('(prove "\\"Map\\"[Expr,Unit](\\"Missing\\"(),^x.Done)" "~>" "\\"Missing\\"[Unit]()")', "MapMissing"),
        ('(prove "(Present (Value Universe))" "~>" "Yes")', "HasValue"),
        ('(prove "\\"Present\\"[Exprs](\\"Missing\\"())" "~>" "No")', "HasNone"),
        ('(prove "\\"Present\\"[Expr](\\"Missing\\"())" "~>" "Yes")', "refused"),
    ]),
    "ImportedSortParameters": ("Client", [
        ('(prove "Initial" "~>" "(Pack \\"pr.mk\\"(\\"nat.z\\"(), Atom))")', "Start"),
        ('(prove "(Unpack (Pack Atom))" "~>" "Atom")', "Unbox"),
        ('(prove "(Read \\"pr.mk\\"(\\"nat.z\\"(), Atom))" "~>*" "\\"nat.z\\"()")', "ReadFirst"),
    ]),
}


def compiler_call(source, theory, cases, destination):
    """Count the linked declarations before compiling the same theory with its claims.

    Each contraction or inference consumes one declaration. Every other
    rewrite must supply at least one context position. The corpus test
    additionally checks the individual context schemas and mixed cases.
    """
    claims = " ".join(query for query, _ in cases)
    return f'''!(case (gslt:read-theory-in {json.dumps(str(source))} "{theory}" LNil)
      (((gslt:theory-document $name $value $blocks)
        (let* (((gvalue $items $_ $_ $_ $_) $value)
               ($expected (+ (gslt:length (gslt:declarations-of-kind rewrite $items))
                             (gslt:length (gslt:declarations-of-kind inference $items)))))
          (case (claim:at-theory declarations $name $value $blocks ({claims}))
            (((Claims (Compiled $rules $frames $text) $goals)
              (if (and (<= $rules $expected) (<= $expected (+ $rules $frames)))
                  (let $written (fs:write {json.dumps(str(destination))} $text) (compiled $rules $frames $goals))
                  (inventory-mismatch $expected $rules $frames)))
             ($error $error)))))
       ($error $error)))'''


def verify(binary, program, goal, label, work=250000):
    result = execute(binary, program, goal, work)
    if label == "refused":
        assert result[-1].startswith(("(proof refused ", "(queried Seen refused)")), result
    elif label == "derivations":
        assert result[-1].startswith("(derivations complete "), result
        assert any('"Mirror"' in item for item in result), result
    elif goal.startswith("(derive "):
        [derivation] = [item for item in result if item.startswith("(derivation ")]
        assert any(f" {label} (parents" in item for item in result), result
        if label == "CopySeen":
            assert "(parents 1 1)" in derivation, result
        check = execute(binary, program, f"(read-judgment {derivation})", work)
        assert check[0].startswith("(judgment-proof checked "), check
    else:
        witness, verdict = result
        assert verdict.startswith("(proof proved ") and json.dumps(label) in witness, result
        checked = execute(binary, program, goal[:-1] + " " + witness + ")", work)
        assert checked[-1].startswith("(proof checked "), checked
        if label == "First":
            # Reverse only the instance in the pair. Keep the two object
            # arguments, their outer projection, and the witness fixed.
            changed = goal.replace('("pr.mk" ("Expr") ("Exprs")', '("pr.mk" ("Exprs") ("Expr")')
            if changed != goal:
                bad = execute(binary, program, changed[:-1] + " " + witness + ")", work)
                assert bad[-1].startswith("(proof invalid-witness "), bad


def unquote(text):
    return json.loads(text) if text.startswith('"') else text


def sort_arity(telescope):
    count = 0
    while telescope[:2] == ("Pi", '"Sort"'):
        count += 1
        telescope = telescope[2][1]
    return count


def sort_code(tree):
    if isinstance(tree, str):
        assert tree.startswith("$"), tree
        return {"param": tree[1:]}
    ctor, *args = tree
    types = list(map(sort_code, args))
    if ctor == "Arrow":
        return {"arrow": types}
    if ctor == "Multi":
        return {"multiBinder": types[0]}
    if ctor in ("HashSet", "HashBag", "Vec"):
        return {"collection": ctor, "element": types[0]}
    return {"head": unquote(ctor), "args": types}


def instances(program):
    """Read the actual ordered arguments at every use of a sort telescope."""
    parsed = forms(program)
    arities = {}
    for item in parsed:
        if item[0] == "telescope":
            arities[item[1]] = sort_arity(item[2])
        elif item[0] == "mode" and item[-1][0] == "telescope":
            arities[item[1]] = sort_arity(item[-1][1])

    def uses(expr):
        if not isinstance(expr, tuple) or not expr:
            return
        n = arities.get(expr[0], 0)
        if n:
            yield {"name": unquote(expr[0]), "sorts": list(map(sort_code, expr[1:n + 1]))}
        for arg in expr[n + 1:] if isinstance(expr[0], str) else expr:
            yield from uses(arg)

    result = {}
    for item in parsed:
        if item[0] in ("rewrite", "equation"):
            at, _, s, _, t, *when = item[2]
            assert at == "at", item
            roots = [*when, s, t]
        elif item[0] == "infer":
            roots = item[2:]
        else:
            continue
        label = unquote(item[1])
        assert label not in result, label
        result[label] = [group for root in roots for group in uses(root)]
    return result


def compare(compiler, reference):
    """The two sides may rename a bound parameter to avoid an object name."""
    def rename(actual, expected, subst):
        if isinstance(expected, dict):
            if actual.keys() != expected.keys():
                return False
            if "param" in expected:
                x, y = expected["param"], actual["param"]
                if x not in subst and y in subst.values():
                    return False
                return subst.setdefault(x, y) == y
            return all(rename(actual[k], v, subst) for k, v in expected.items())
        if isinstance(expected, list):
            return len(actual) == len(expected) and all(rename(x, y, subst) for x, y in zip(actual, expected))
        return actual == expected

    expected = {(x["module"], x["rule"]): x["groups"] for x in reference}
    assert len(reference) == len(expected) and compiler.keys() == expected.keys(), compiler.keys() ^ expected.keys()
    for key, groups in compiler.items():
        assert rename(groups, expected[key], {}), (key, groups, expected[key])
    count = sum(map(len, compiler.values()))
    args = sum(len(use["sorts"]) for groups in compiler.values() for use in groups)
    return f"{len(reference)} declarations, {count} uses, {args} sort arguments"


def controls(binary, compiler, examples, work):
    source = examples / "SortParameters.module"
    theory = "Families"
    calls = [f'!(import! &self {json.dumps(str(compiler))})']
    reasons = []
    changes = [
        ('"pr.mk"[A,B]', '"pr.mk"[A,A]', "duplicate sort parameter"),
        ('a:A, b:B |- "pair"', 'a:A, a:B |- "pair"', "duplicate term parameter"),
        ("Pair(A,B);", "Pair(A,A);", "a sort family needs distinct parameters"),
        ("a b : Pair(A,B);", "a b : Pair(A);", "wrong number of sort arguments"),
        ('b:B |- "pair"', 'b:Unknown |- "pair"', "unknown sort in a scheme"),
        ('(Fst "pr.mk"(A, y))', '(Fst A)', "incompatible sorts"),
        ('"opt.none"();', '"opt.none"();\n      Bad. |- "opt.none"() ~> "opt.none"();', "undetermined sort arguments"),
    ]
    text = source.read_text()
    for i, (old, new, reason) in enumerate(changes):
        altered = work / f"case-{i}.module"
        assert old in text
        altered.write_text(text.replace(old, new, 1))
        calls.append(compile_theory(altered, theory, work / "unexpected.tcalc"))
        reasons.append(reason)
    for goal, reason in [
        (r'(prove "\"opt.none\"[Expr,Exprs]()" "=" "Missing")', "wrong number of explicit sort arguments"),
        (r'(prove "\"pr.mk\"[Exprs,Expr](Atom,Nil)" "=" "\"pr.mk\"(Atom,Nil)")', "incompatible sorts"),
        (r'(at "Opt(Exprs)" (outgoing "\"opt.none\"[Expr]()"))', "incompatible sorts"),
        (r'(over ("Pair(Expr)") (outgoing "\"opt.none\"()"))', "wrong number of sort arguments"),
        ('(prove "(Bind Atom Atom)" "~>" "Atom")', "a binder field needs an abstraction"),
        ('(prove "(Fst Atom)" "~>" "Atom")', "incompatible sorts"),
        ('(derive "Seen" ("Atom" "Nil"))', "extra constructor argument"),
        ('(prove "(Bind Atom ^x.#1)" "~>" "Atom")', "unbound variable"),
    ]:
        calls.append(f'!(gslt:compile-claim {json.dumps(str(source))} "{theory}" LNil {goal})')
        reasons.append(reason)
    # The source sort and a constructor can have the same display name.
    collision = work / "SeparateNamespaces.module"
    collision.write_text(text.replace("Atom.", "Expr.", 1))
    program = work / "SeparateNamespaces.tcalc"
    goal = CASES["SortParameters"][1][0][0].replace("Atom", "Expr")
    calls.append(compiler_call(collision, theory, [(goal, "First")], program))
    driver = work / "controls.metta"
    driver.write_text("\n".join(calls) + "\n")
    ok, *verdicts, accepted = run(binary, driver).splitlines()
    assert ok == "true" and len(verdicts) == len(reasons), (len(reasons), verdicts)
    for verdict, reason in zip(verdicts, reasons):
        assert verdict.startswith(f'(gslt:invalid "{reason}'), (reason, verdict[:300])
    [(_, _, _, (_, claim, _))] = forms(accepted)
    verify(binary, program.read_text(), json.loads(claim), "First")
    return len(reasons) + alternatives(binary, compiler, examples, work)


def instantiation_under_extension(binary, compiler, work):
    """The identities of an old sort and its code survive two new names."""
    source = Path(__file__).with_name("sort_scope.module")
    shifted = work / "SortExtension.module"
    shifted.write_text(source.read_text().replace("  theory Scoped()", """  Theory Later(s:Scoped) {
    s
    Types { Sort; }
    Terms { Item . |- "next" : Item; }
  }
  Theory Image() { Later(Scoped()) }
  theory Scoped()"""))
    script, program = work / "sort-extension.metta", work / "Image.tcalc"
    script.write_text(f'''!(import! &self {json.dumps(str(compiler.with_name("tcalc_gslt_theory_maps.metta")))})
(= (source) {json.dumps(str(shifted))})
!(let* (((Compiled 5 0 $direct) (gslt:compile-inferences (source) "" LNil))
         ((MapTheory $lang $named) (gslt:map-theory (source) "" LNil))
         ((Compiled 5 0 $applied) (gslt:inference-program $lang $named LNil))
         ((gslt:language $entry) (gslt:read-module-in by-sort (source) "" LNil))
         ((CompiledRoute $map $before $after) (gslt:compile-inference-route (source) "" "Later" LNil))
         ((Compiled 5 0 $image) (gslt:compile-inferences (source) "Image" LNil))
         ($saved (fs:write {json.dumps(str(program))} $image))
         ($left ("Map" ("Item") ("Red") (lam ("Id" ("Item") ^0))))
         (($proof (proof proved (work $w))) (gslt:run-stage-goal $direct (prove "Item" $left ~> ("Red")) "")))
   (agreement (== $lang $entry) (== $direct $applied) (== $direct $before) (== $image $after)
     (gslt:transport-transform-proof (CompiledRoute $map $before $after)
       (prove "Item" $left ~> ("Red") $proof) "")))
''')
    rows = forms(run(binary, script))
    assert len(rows) == 2 and rows[0] == "true", rows
    tag, *tests, result = rows[1]
    assert tag == "agreement" and tests == ["true"] * 4 and result[0] == "Transported", rows
    text, goal = program.read_text(), display(result[1])
    assert '(result-sort "Item_" "Sort_")' in text and '(result-sort "Item" "Item_")' in text
    assert goal.count('"Item_"') >= 5 and '(rewrite "Return"' in goal, goal
    assert execute(binary, text, goal, 250000)[-1].startswith("(proof checked ")
    captured = goal.replace('"Item_"', '"Item"')
    assert execute(binary, text, captured, 250000)[-1].startswith("(proof invalid-witness ")


def combined(binary, compiler, work):
    """Instantiation under a fresh binder, a guard, and a bag selection."""
    path = Path(__file__).with_name("sort_scope.module")
    program = work / "Scoped.tcalc"
    cases = [
        ('(prove "(Map Red ^z.(Id z))" "~>" "Red")', "Apply"),
        ('(prove "(Map Red ^z.(Id Red))" "~>" "Red")', "refused"),
        ('(prove "(All {(Value Red), (Value Blue), (Value Red)})" "~>" "Yes")', "Every"),
        ('(prove "(Tagged Red)" "=" "(Id Red)")', "Untag"),
        ('(prove "(Id (Value Blue))" "=" "(Tagged (Value Blue))")', "Untag"),
        ('(derivations "(Any {(Value Red), (Value Blue), (Value Red)})")', "Pick"),
    ]
    driver = work / "scoped.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(path, "Scoped", cases, program) + "\n")
    [ok, (_, count, _, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "5"
    text = program.read_text()
    assert "(@apply (@apply" not in text, text
    for _, name in cases:
        _, value, goals = goals
        goal = json.loads(value)
        if name != "Pick":
            verify(binary, text, goal, name)
        if name in ("Apply", "Every", "Pick"):
            answer = execute(binary, text, goal, 250000)
            if name == "Apply":
                assert "(scope (sorts " in answer[0], answer
                forged = answer[0].replace('(sorts "Item")', '(sorts "Truth")')
                assert forged != answer[0]
                assert execute(binary, text, goal[:-1] + " " + forged + ")", 250000)[-1].startswith(
                    "(proof invalid-witness ")
            elif name == "Every":
                assert answer[0].count('(rewrite "Test"') == 3, answer
            else:
                assert answer[-1].startswith("(derivations complete "), answer
                receipts = [forms(edge)[0][1] for edge in answer[:-1]]
                assert {display(tree[-2]) for tree in receipts} == {'("Red")', '("Blue")'}, answer
                for claim in receipts:
                    assert execute(binary, text, display(claim), 250000)[-1].startswith("(proof checked ")
    assert goals == "LNil"

    # An unbounded equality class still has finite positive evidence.
    growing = text.replace('= ("Id" $A $x) (when', '= $x (when')
    assert growing != text
    verify(binary, growing, '(prove "Item" ("Tagged" ("Item") ("Red")) = ("Red"))', "Untag")
    partial = execute(binary, growing, goal, 25000)
    assert len(partial) > 1 and partial[-1].startswith("(derivations unfinished "), partial


def premise_arguments(binary, compiler, work):
    """The order of arguments at a use is independent of its binding site."""
    source = Path(__file__).with_name("spine_calls.module")
    program = work / "Spines.tcalc"
    cases = []
    for name, rule, accepts in [("Send", "SwapRequest", "y"), ("Read", "SameRequest", "x"),
                                ("Keep", "Later", "y"), ("All {{A, B}, {A}}", "Nested", "y")]:
        for variable in ("x", "y"):
            cases.append((f'(prove "({name} ^x.^y.{variable})" "~>" "A")',
                          rule if variable == accepts else "refused"))
    for source_name, result in [("x", "b"), ("y", "a")]:
        query = f'(Receive ^x.^y.{source_name})'
        for target in ("a", "b"):
            cases.append((f'(prove "{query}" "~>" "(Under ^a.(Under ^b.{target}))")',
                          "SwapReply" if target == result else "refused"))
        cases.append((f'(prove "(Narrow ^x.^y.{source_name})" "~>" "(Under ^a.a)")',
                      "Project" if source_name == "x" else "refused"))
    driver = work / "spines.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Calls", cases, program) + "\n")
    [ok, (_, count, _, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "8"
    text = program.read_text()
    for _, name in cases:
        _, value, goals = goals
        goal = json.loads(value)
        verify(binary, text, goal, name)
        if name in ("Nested", "Later"):
            witness, _ = execute(binary, text, goal, 250000)
            assert witness.count('(rewrite "Agree"') == (3 if name == "Nested" else 1), witness
            forged = witness.replace('("Same" ^1 ^1)', '("Same" ^0 ^0)', 1)
            assert witness != forged
            refused = execute(binary, text, goal[:-1] + " " + forged + ")", 250000)
            assert refused[-1].startswith("(proof invalid-witness "), refused
    assert goals == "LNil"
    return len(cases)


def implicit_renaming(binary, compiler, work):
    """Reuse the two binder slots or transport the complete named permutation."""
    fixture = Path(__file__).parent / "modules/gslt/refused_rewrite_binder_scope.module"
    template = fixture.read_text()
    partial = '"Nu"(^y."Nu"(^z.p))'
    assert template.count(partial) == 1
    total = 0
    for outer, inner, swapped in [("a", "b", False), ("x", "z", False), ("y", "x", True)]:
        source = work / f"Rename-{outer}-{inner}.module"
        source.write_text(template.replace(partial, f'"Nu"(^{outer}."Nu"(^{inner}.p))'))
        cases = []
        for args in ("s t", "t s"):
            query = f'(prove "(Start (Nu ^a.(Nu ^b.(Out a b))))" "~>" "(Result (Nu ^s.(Nu ^t.(Out {args}))))")'
            cases.append((query, "Exchange" if (args == "t s") == swapped else "refused"))
        total += check_examples(binary, compiler, source, "Scope", 1, source.with_suffix(".tcalc"), cases)

    # A premise must obey the same condition as the two sides. Once a
    # dependency has moved we cannot guess the rest from its sort.
    guards = (Path(__file__).parent / "scoped_guards.module").read_text()
    operand = 'mirror(s, (Nu ^x.(Nu ^y.q)), (Nu ^y.(Nu ^x.q)))'
    assert guards.count(operand) == 1
    source = work / "PartialPremise.module"
    source.write_text(guards.replace(operand, operand.replace("^x.q", "^z.q")))
    driver = source.with_suffix(".metta")
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compile_theory(source, "Tests", source.with_suffix(".tcalc")) + "\n")
    ok, refusal = run(binary, driver).splitlines()
    assert ok == "true" and "a premise needs a formed binding occurrence" in refusal, refusal
    return total + 1


def application_arguments(binary, compiler, examples, work):
    """Check the very declarations read by the Lean textual replay test."""
    source = examples / "ContextualArguments.module"
    program = work / "Arguments.tcalc"
    cases = [
        ('(prove "(Send ^z.^w.w)" "~>" "A")', "Exchange"),
        ('(prove "(Send ^z.^w.z)" "~>" "A")', "refused"),
        ('(prove "(Run ^z.^w.w A B)" "~>" "A")', "Choose"),
        ('(prove "(Run ^z.^w.z A B)" "~>" "A")', "refused"),
        ('(prove "(Mix ^r.r ^s.^t.t A B)" "~>" "A")', "Compose"),
        ('(prove "(Mix ^r.r ^s.^t.s A B)" "~>" "A")', "refused"),
        ('(prove "(Mix ^r.B ^s.^t.s A B)" "~>" "A")', "Compose"),
        ('(prove "(Mix ^r.A ^s.^t.t A B)" "~>" "A")', "refused"),
        ('(prove "(Call ^x.(Pair x x) A)" "~>" "(Pair A A)")', "Apply"),
        ('(prove "(Call ^x.(Pair x x) A)" "~>" "(Pair A B)")', "refused"),
        ('(prove "(Bind ^y.(Call ^x.(Bind ^y.(Pair x y)) y))" "~>" "(Bind ^u.(Bind ^v.(Pair u v)))")', "Apply"),
        ('(prove "(Bind ^y.(Call ^x.(Bind ^y.(Pair x y)) y))" "~>" "(Bind ^u.(Bind ^v.(Pair v v)))")', "refused"),
        ('(prove "(Bind ^y.(Call ^x.y B))" "~>" "(Bind ^z.z)")', "Apply"),
    ]
    driver = work / "arguments.metta"
    for theory in ("Calls", "Full"):
        driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                          + compiler_call(source, theory, cases, program) + "\n")
        [ok, (_, count, frames, goals)] = forms(run(binary, driver))
        assert ok == "true" and count == "5" and int(frames) == (theory == "Full")
        text = program.read_text()
        for value, name in cases:
            _, claim, goals = goals
            under = value.startswith('(prove "(Bind ')
            expected = "refused" if under and theory == "Calls" else name
            verify(binary, text, json.loads(claim), expected)
        assert goals == "LNil"
    # Compatible closure changes only the outer observation. All generated
    # claims are still checked against the same source declarations.
    extended = [f"(compatible {q})" for q, _ in cases if q.startswith('(prove "(Bind ')]
    extended.append('(compatible (derivations "(Call ^x.x (Call ^y.y A))"))')
    compatible = [(q, "") for q in extended]
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Calls", compatible, program) + "\n")
    [ok, (_, count, frames, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "5" and frames == "0"
    text = program.read_text()
    for expected in [True, False, True]:
        _, claim, goals = goals
        q = json.loads(claim)
        result = execute(binary, text, q, 250000)
        if not expected:
            assert result[-1].startswith("(compatible-proof refused "), result
            continue
        proof, verdict = result
        assert verdict.startswith("(compatible-proof proved "), verdict
        receipt = q[:-2] + " " + proof + "))"
        assert execute(binary, text, receipt, 250000)[-1].startswith("(compatible-proof checked ")
        ordinary = receipt[len("(compatible "):-1]
        assert execute(binary, text, ordinary, 250000)[-1].startswith("(proof invalid-witness ")
    _, claim, goals = goals
    assert goals == "LNil"
    answers = execute(binary, text, json.loads(claim), 250000)
    assert answers[-1].startswith("(compatible-derivations complete "), answers
    assert len(answers) == 3 and answers[0] != answers[1], answers
    for edge in answers[:-1]:
        assert edge.startswith("(edge (compatible (prove "), edge
        proof = edge[len("(edge "):-1]
        checked = execute(binary, text, f"(check-proof {proof})", 250000)
        assert checked[-1].startswith("(compatible-proof checked "), checked
    return 2 * len(cases) + len(extended)


def repeated_captures(binary, compiler, examples, work):
    """Permutations, shadowing, and repeated bindings in different parts of a proof."""
    source = examples / "ScopedInteractions.module"
    program = work / "Captures.tcalc"
    cases = [
        ('(prove "(Bind ^z.(Pair z (Bind ^w.z)))" "~>" "Done")', "Again"),
        ('(prove "(Bind ^z.(Pair z (Bind ^w.w)))" "~>" "Done")', "refused"),
        ('(prove "(Bind ^z.(Pair z (Bind ^z.z)))" "~>" "Done")', "refused"),
        ('(prove "(Same (Bind ^x.x) (Bind ^y.y))" "~>" "(Bind ^z.z)")', "Diagonal"),
        ('(prove "(Same (Bind ^x.(Bind ^y.x)) (Bind ^x.(Bind ^y.y)))" "~>" "(Bind ^a.(Bind ^b.a))")', "refused"),
        ('(prove "(Same (Bind ^a.(Pair a c)) (Bind ^b.(Pair b c)))" "~>" "(Bind ^y.(Pair y c))")', "Diagonal"),
        ('(prove "(Same (Bind ^a.(Pair a c)) (Bind ^b.(Pair b d)))" "~>" "(Bind ^y.(Pair y c))")', "refused"),
        ('(prove "(Compare (Bind ^x.x) (Bind ^y.y))" "~>" "(Bind ^a.a)")', "Reply"),
        ('(prove "(Compare (Bind ^x.(Bind ^x.x)) (Bind ^y.(Bind ^a.y)))" "~>" "(Bind ^a.(Bind ^b.b))")', "refused"),
        ('(prove "(Collect {(Bind ^x.x), (Bind ^y.y)})" "~>" "(Bind ^a.a)")', "Duplicate"),
        ('(prove "(Collect {(Bind ^x.x), (Bind ^y.A)})" "~>" "(Bind ^a.a)")', "refused"),
        ('(prove "(Start ^a.(Pack (Use a) ^u.(Bind ^b.(Pair u (Use b)))))" "~>" "(Bind ^x.(Bind ^y.(Pair (Use x) (Use y))))")', "Apply"),
        ('(prove "(Start ^a.(Pack (Use a) ^u.(Bind ^b.(Pair u (Use b)))))" "~>" "(Bind ^x.(Bind ^y.(Pair (Use y) (Use y))))")', "refused"),
    ]
    return check_examples(binary, compiler, source, "Tests", 6, program, cases)


def returning_arguments(binary, compiler, examples, work):
    """Check known functions with constant, repeated or mixed arguments."""
    cases = [
        ('(prove "(Check ^x.x A A)" "~>" "A")', "Applied"),
        ('(prove "(Check ^x.x A B)" "~>" "A")', "refused"),
        ('(prove "(Check ^x.B A B)" "~>" "A")', "Applied"),
        ('(prove "(Project ^x.^y.y)" "~>" "A")', "Diagonal"),
        ('(prove "(Project ^x.^y.x)" "~>" "A")', "Diagonal"),
        ('(prove "(Project ^x.^y.A)" "~>" "A")', "refused"),
        ('(prove "(CheckBoth ^x.x A A)" "~>" "A")', "Mixed"),
        ('(prove "(CheckBoth ^x.x A B)" "~>" "A")', "refused"),
        ('(prove "(CheckBoth ^x.x A A)" "~>" "B")', "refused"),
        ('(prove "(CheckBoth ^x.B A B)" "~>" "A")', "Mixed"),
    ]
    return check_examples(binary, compiler, examples / "ReturnArguments.module",
                          "Calls", 4, work / "Return.tcalc", cases)


def check_examples(binary, compiler, source, theory, rules, program, cases):
    driver = program.with_suffix(".metta")
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, theory, cases, program) + "\n")
    [ok, (_, count, frames, goals)] = forms(run(binary, driver))
    assert ok == "true" and int(count) == rules and frames == "0"
    text = program.read_text()
    for _, name in cases:
        _, value, goals = goals
        verify(binary, text, json.loads(value), name)
    assert goals == "LNil"
    return len(cases)


def contextual_laws(binary, compiler, examples, work):
    """Use a function supplied by a premise, including under another binder."""
    source = examples / "ContextualLaws.module"
    program = work / "Laws.tcalc"
    driver = program.with_suffix(".metta")
    cases = []
    for label, left, right, changed_left, changed_right in [
            ("Apply", "(Run ^x.x A)", "(Result A)", "(Run ^x.x A)", "(Result B)"),
            ("Apply", "(Run ^x.(Pair x x) B)", "(Result (Pair B B))",
             "(Run ^x.(Pair x x) B)", "(Result (Pair B A))"),
            ("Capture", "(Fetch A)", "(Result (Pair A A))", "(Fetch B)", "(Result (Pair A A))"),
            ("Capture", "(Fetch B)", "(Result (Pair B B))", "(Fetch A)", "(Result (Pair B B))"),
            ("Check", "(Guard ^x.x A)", "(Accepted A)", "(Guard ^x.B A)", "(Accepted A)"),
            ("Together", "(Under ^u.(Gather ^v.(Pair v u) A))", "(Under ^z.(Result (Pair A z)))",
             "(Under ^u.(Gather ^v.(Pair v u) A))", "(Under ^z.(Result (Pair A A)))")]:
        for first, last, bad_first, bad_last in [(left, right, changed_left, changed_right),
                                                  (right, left, changed_right, changed_left)]:
            cases.append((f'(prove "{first}" "=" "{last}")', label))
            cases.append((f'(prove "{bad_first}" "=" "{bad_last}")', None))
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Laws", cases, program) + "\n")
    [ok, (_, count, frames, goals)] = forms(run(binary, driver))
    assert (ok, count, frames) == ("true", "1", "0")
    text = program.read_text()
    assert text.count("(equation ") == 4 and text.count("(rewrite ") == 1
    for _, label in cases:
        _, value, goals = goals
        goal = json.loads(value)
        result = execute(binary, text, goal, 250000)
        if label:
            witness, verdict = result
            assert verdict.startswith("(proof proved ") and json.dumps(label) in witness, result
            if label != "Apply":
                assert '(rewrite "Return"' in witness, witness
            expected = "(proof checked "
        else:
            # Search can stay open in the reverse direction. The supplied
            # proof still has a definite verdict at the altered endpoints.
            assert result[-1].startswith(("(proof unfinished ", "(proof refused ")), result
            expected = "(proof invalid-witness "
        replay = execute(binary, text, goal[:-1] + " " + witness + ")", 250000)
        assert replay[-1].startswith(expected), (goal, replay)
    assert goals == "LNil"
    return len(cases)


def bilateral_laws(binary, compiler, examples, work):
    """Exchange every equation in the source. Its premises keep the same scopes."""
    original = examples / "BilateralScopes.module"
    header, laws = original.read_text().split("    Equations {\n")
    lines, tail = laws.split("\n    }", 1)
    reversed_laws = []
    for line in lines.splitlines():
        context, statement = line.split(" |- ")
        left, right = statement.removesuffix(";").split(" = ")
        reversed_laws.append(f"{context} |- {right} = {left};")
    reversed_source = work / "Exchanged.module"
    reversed_source.write_text(header + "    Equations {\n" + "\n".join(reversed_laws) + "\n    }" + tail)
    cases = []
    for left, right, name in [
            ("(Before ^x.(Echo (Echo x)))", "(After ^y.y)", "Chain"),
            ("(Under ^u.(Gather ^v.(Result v) (Wrap u)))", "(Under ^z.(Result (Wrap z)))", "Supply"),
            ("(Under ^w.(Under ^u.(Gather ^v.(Result v) (Wrap (Pair u w)))))", "(Under ^w.(Under ^z.(Result (Wrap (Pair z w)))))", "Supply"),
            ("(Pair (Under ^w.A) (Take ^x.(Pair x B) A))", "(Send (Pair A B))", "Across"),
            ("(Under ^z.(Pair (Under ^w.z) (Take ^x.(Pair x z) z)))", "(Under ^z.(Send (Pair z z)))", "Across"),
            ("(Under ^u.(Compare ^x.(Pair x u) A))", "(Under ^z.(Send (Pair A z)))", "Local"),
            ("(Under ^u.(Compare ^x.(Pair x u) u))", "(Under ^z.(Send (Pair z z)))", "Local"),
            ("(Hold (Bag {A,B,A}) (Under ^u.A))", "(Read ^z.A)", "Every"),
            ("(Under ^w.(Hold (Bag {w}) (Under ^u.w)))", "(Under ^w.(Read ^z.w))", "Every"),
            ("(Safe ^x.(Pair n A))", "(Safe ^z.(Pair A n))", "Fresh")]:
        for first, last in [(left, right), (right, left)]:
            cases.append((f'(prove "{first}" "=" "{last}")', name))
    emitted = []
    for source in (original, reversed_source):
        destination = work / (source.stem + ".tcalc")
        check_examples(binary, compiler, source, "Laws", 2, destination, cases)
        program = destination.read_text()
        rules = {law[1]: law[2] for law in forms(program) if law[0] == "equation"}
        assert len(rules) == len(reversed_laws)
        emitted.append(rules)
        # A constructor cannot play the free name in a freshness test.
        # An application beneath another binder cannot silently capture it.
        for term, other in [
                ('("Safe" (x. ("Pair" ("A") ("B"))))', '("Safe" (x. ("Pair" ("B") ("A"))))'),
                ('("Safe" (x. ("Pair" ((Free "T") "n") ("Pair" ((Free "T") "n") ("B")))))',
                 '("Safe" (x. ("Pair" ("Pair" ((Free "T") "n") ("B")) ((Free "T") "n"))))'),
                ('("Under" (x. ("Gather" (y. ("Result" x)) ("Wrap" x))))',
                 '("Under" (x. ("Result" ("Wrap" x))))')]:
            result = execute(binary, program, f'(prove "T" {term} = {other})', 250000)
            assert result[-1].startswith(("(proof refused ", "(proof unfinished ")), result
    for name, old in emitted[0].items():
        new = emitted[1][name]
        assert old[:2] == new[:2] and old[2] == new[4] and old[4] == new[2], (name, old, new)
        assert old[5:] == new[5:], (name, old, new)
    return 2 * len(cases) + 6


def repeated_equations(binary, compiler, work):
    """The three comparison sites are the law, its abstract bodies, and its premise."""
    source = Path(__file__).with_name("scoped_equations.module")
    program = work / "Equations.tcalc"
    cases = []
    for second, accepts in [("y", True), ("A", False)]:
        parameters = f"(Bind ^x.x) (Bind ^y.{second})"
        for label, a, b in [
                ("Diagonal", f"(Twice {parameters})", "(Once (Bind ^z.z))"),
                ("Bodies", f"(Both ^u.(Bind ^x.x) ^v.(Bind ^y.{second}))", "(One ^w.(Bind ^z.z))"),
                ("Permitted", f"(Guard {parameters})", f"(Mark {parameters})")]:
            for s, t in [(a, b), (b, a)]:
                cases.append((f'(prove "{s}" "=" "{t}")', label if accepts else "refused"))
    for first, last, name in [("Two", "First", "After"), ("Other", "Second", "Before")]:
        for right, accepts in [("z", True), ("A", False)]:
            main = "^x.^y.(Pair x y)"
            repeated = f"^z.(Pair z {right})"
            fields = f"{main} {repeated}" if first == "Two" else f"{repeated} {main}"
            a, b = f"({first} {fields})", f"({last} ^u.^v.(Pair v u))"
            for s, t in [(a, b), (b, a)]:
                cases.append((f'(prove "{s}" "=" "{t}")', name if accepts else "refused"))
    for term, answer in [("a", "AcrossDepth"), ("b", "refused")]:
        a, b = f"(Bind ^a.(Across a ^b.{term}))", "(Bind ^z.(Single z))"
        for s, t in [(a, b), (b, a)]:
            cases.append((f'(prove "{s}" "=" "{t}")', answer))
    driver = work / "equations.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Tests", cases, program) + "\n")
    [ok, (_, count, frames, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "1" and frames == "0"
    text = program.read_text()
    for _, name in cases:
        _, value, goals = goals
        verify(binary, text, json.loads(value), name)
    assert goals == "LNil"
    return len(cases)


def binder_blocks(binary, compiler, examples, work):
    """One variadic field admits arbitrary telescope lengths, including zero."""
    source = examples / "MultipleBinders.module"
    program = work / "MultipleBinders.tcalc"
    cases = [
        ('(prove "(Many ^[].Nil)" "~>" "Nil")', "EmptyBlock"),
        ('(prove "(Many ^[u,v].(Pair u v))" "~>" "(Fixed ^[a,b].(Pair a b))")', "Two"),
        ('(prove "(Block ^[3].(Pair #2 #0))" "~>" "(Many ^[a,b,c].(Pair a c))")', "Three"),
        ('(prove "(Many ^[u,v].(Pair u v))" "~>" "(Block ^[a,b].(Pair b a))")', "Swap"),
        ('(prove "(Many ^[u,v].(Pair u v))" "~>" "(Block ^[a,b].(Pair a b))")', "refused"),
        ('(derivations "(Many ^[u,v].(Pair u v))")', "alternatives"),
    ]
    driver = work / "blocks.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Expressions", cases, program) + "\n")
    [ok, (_, count, _, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "4"
    text = program.read_text()
    for _, name in cases:
        _, value, goals = goals
        goal = json.loads(value)
        if name != "alternatives":
            verify(binary, text, goal, name)
            continue
        first, second, result = execute(binary, text, goal, 250000)
        assert result.startswith("(derivations complete "), result
        assert {forms(entry)[0][1][-1][1][1] for entry in (first, second)} == {'"Two"', '"Swap"'}
        for entry in (first, second):
            claim = display(forms(entry)[0][1])
            assert execute(binary, text, claim, 250000)[-1].startswith("(proof checked ")
    assert goals == "LNil"
    for field in ('("Nil")', '(x. ("Nil"))', '(@bind 1 (x. (y. ("Nil"))))',
                  '(@bind 2 (x. ("Nil")))', '(@bind -1 ("Nil"))', '(@bind 1 (x. ("Pair" x ("Nil"))))'):
        result = execute(binary, text, f'(canonical "Expr" ("Many" {field}))', 2000)
        assert result[-1].startswith("(canonical refused "), (field, result)
    text += ('\n(context "Many" 0 (body (Multi "Key")))\n'
             '(rewrite "Flip" (at "Expr" ("Pair" $x $y) ~> ("Pair" $y $x)))\n')
    triple = '("Many" (@bind 3 (a. (b. (c. ("Pair" a c))))))'
    target = triple.replace(" a c", " c a")
    verify(binary, text, f'(prove "Expr" {triple} ~> {target})', "Flip")
    wrong = target.replace(" c a", " c b")
    verify(binary, text, f'(prove "Expr" {triple} ~> {wrong})', "refused")


def scoped_guards(binary, compiler, work):
    """A later column may depend on the result of an earlier one."""
    source = Path(__file__).with_name("scoped_guards.module")
    program = work / "Guards.tcalc"
    cases = [
        ('(prove "(Read A)" "~>" "(Nu ^x.(Nu ^y.(Pair y x)))")', "ReadBody"),
        ('(prove "(Read A)" "~>" "(Nu ^x.(Nu ^y.(Pair x y)))")', "refused"),
        ('(prove "(Twice A)" "~>" "(Nu ^x.(Nu ^y.(Pair x y)))")', "CheckBoth"),
        ('(prove "(Twice A)" "~>" "(Nu ^x.(Nu ^y.(Pair y x)))")', "refused"),
        ('(prove "(Chain A)" "~>" "(Send ^a.^b.(Pair b a))")', "Forward"),
        ('(prove "(Chain A)" "~>" "(Send ^a.^b.(Pair a b))")', "refused"),
        ('(prove "(Mix ^x.^y.(Pair x y))" "~>" "(Send ^a.^b.(Pair b a))")', "Mixed"),
        ('(prove "(Mix ^x.^y.(Pair x A))" "~>" "(Send ^a.^b.(Pair b a))")', "refused"),
        ('(prove "(Close n ^x.A)" "~>" "Yes")', "Closed"),
        # A local variable is fresh for the external parameter n.
        ('(prove "(Close n ^x.x)" "~>" "Yes")', "Closed"),
        ('(prove "(Close n ^x.n)" "~>" "Yes")', "refused"),
        ('(prove "(Avoid n m ^x.^y.x)" "~>" "Yes")', "Applied"),
        ('(prove "(Avoid n m ^x.^y.y)" "~>" "Yes")', "refused"),
        ('(prove "(Every ^x.(Bag {A}))" "~>" "Yes")', "Local"),
        ('(prove "(Every ^x.(Bag {x}))" "~>" "Yes")', "refused"),
        ('(prove "(Fresh n ^x.(Bag {x}))" "~>" "Yes")', "Absent"),
        ('(prove "(Fresh n ^x.(Bag {n}))" "~>" "Yes")', "refused"),
        ('(prove "(F ^x.x)" "=" "(G ^y.y)")', "Under"),
        ('(prove "(G ^x.x)" "=" "(F ^z.z)")', "Under"),
        ('(prove "(F ^x.x)" "=" "(G ^z.A)")', "refused"),
    ]
    tables = """
(relation-table "pick" (sorts "T" "T") (tuple ("A") ("Nu" (a. ("Nu" (b. ("Pair" a b)))))))
(relation-table "mirror" (sorts "T" "T" "T") (tuple ("A") ("Nu" (a. ("Nu" (b. ("Pair" a b))))) ("Nu" (j. ("Nu" (k. ("Pair" k j)))))))
(relation-table "get" (sorts "T" "T") (tuple ("A") ("Send" (u. (v. ("Pair" u v))))))
(relation-table "ok" (sorts "T") (tuple ("Send" (u. (v. ("Pair" v u))))))
(relation-table "both" (sorts "T") (tuple ("Pair" ("Nu" (u. ("Pair" u u))) ("Send" (v. (w. ("Pair" v w)))))))
(relation-table "test" (sorts "T") (tuple ("Nu" (x. ("A")))) (tuple ("Nu" (y. y))))
"""
    driver = work / "guards.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n'
                      + compiler_call(source, "Tests", cases, program) + "\n")
    [ok, (_, count, _, goals)] = forms(run(binary, driver))
    assert ok == "true" and count == "9"
    text = program.read_text() + tables
    assert "(@apply (@apply" not in text
    for _, name in cases:
        _, value, goals = goals
        goal = json.loads(value)
        verify(binary, text, goal, name)
        if name == "CheckBoth":
            swapped = text.replace('("Pair" k j)', '("Pair" j k)')
            assert text != swapped
            verify(binary, swapped, goal, "refused")
            witness, _ = execute(binary, text, goal, 250000)
            result = execute(binary, swapped, goal[:-1] + " " + witness + ")", 250000)
            assert result[-1].startswith("(proof invalid-witness "), result
    assert goals == "LNil"
    return len(cases)


def sort_arguments(binary):
    # Sort schemes can choose a fresh universe name. A quoted label at
    # an object sort is still distinct from a nullary application.
    for declaration in ('(result-sort "N" "Level")', '(telescope "N" (result "Level"))'):
        signature = f"""(step one)
(native-binder lam)
(result-sort Arrow "Level")
(congruence Arrow 0 "Level")
(congruence Arrow 1 "Level")
{declaration}
(telescope "Zero" (result "N"))
(telescope "Take" (Pi "Level" (X. (Pi X (x. (result X))))))
(rewrite "Drop" (at $X ("Take" $X $x) ~> $x))
(result-sort "a" "Sort")
"""
        steps = execute(binary, signature, '(successors "N" ("Take" "N" ("Zero")))', 3000)
        assert steps[0].startswith('(successor ("Zero") ') and steps[-1].startswith("(successors complete "), steps
        wrong = execute(binary, signature, '(successors "Sort" "a")', 3000)
        assert wrong[-1].startswith("(successors refused "), wrong


def formation_order(binary):
    base = '(step one)\n(native-binder lam)\n(result-sort "a" "T")\n(result-sort "Box" "T")\n'
    goal = '(canonical "T" ("Box" ("a")))'
    field = '(congruence "Box" 0 "T")'
    for port in ("0", "each"):
        same = f'(congruence "Box" {port} "T")'
        body = f'(congruence "Box" {port} (Arrow "T" "T") (body "T"))'
        for a, b in ((field, same), (same, field)):
            assert execute(binary, base + a + "\n" + b, goal, 1000)[-1].startswith("(canonical checked ")
        for a, b in ((field, body), (body, field)):
            result = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"],
                                    text=True, input=base + a + "\n" + b + "\n" + goal,
                                    capture_output=True)
            assert result.returncode and "conflicting frame formations" in result.stderr, result


def check_application_spines(binary, compiler, source, work):
    """Run both sets of spine claims and the imported path at their inferred instances."""
    for name, folder, count in (("ApplicationSpines", "module", (11, 4)),
                                ("ImportedSortParameters", "examples", (3, 0))):
        check_claim_image(binary, compiler, source / folder / f"{name}.module", work, count)


def check_claim_image(binary, compiler, page, work, count):
    entry, cases = CASES[page.stem]
    observations = " ".join(query for query, _ in cases)
    programs = []
    for host in ("petta", "he"):
        target = work / f"{page.stem}-{host}.tcalc"
        target.unlink(missing_ok=True)
        driver = f'''!(import! &self {json.dumps(str(compiler))})
!(import! &self fs)
!(println! (case (gslt:compile-claims {json.dumps(str(page))} "{entry}" LNil ({observations}))
  (((Claims (Compiled $rules $frames $text) $goals)
    (let () (fs:write {json.dumps(str(target))} $text) (compiled $rules $frames $goals)))
   ($problem $problem))))'''
        result = subprocess.run([binary, "--lang", host, "--profile", "extended", "--no-results", "-e", driver],
                                timeout=120, text=True, capture_output=True)
        assert not result.returncode and not result.stderr, (host, result.stderr[-300:])
        [reply] = forms(result.stdout)
        assert len(reply) == 4, (host, page, result.stdout[:300])
        tag, rules, frames, goals = reply
        assert tag == "compiled" and target.is_file(), (host, result.stdout[:200])
        program = target.read_text()
        emitted = [row[1] for row in forms(program) if row[0] == "transform"]
        assert len(set(emitted)) == len(emitted) == int(rules) + int(frames)
        assert {json.dumps(label) for _, label in cases if label != "refused"} <= set(emitted)
        programs.append((program, goals))
    assert programs[0] == programs[1], "the two readers produced different spine programs or claims"
    program, goals = programs[0]
    hits = 0
    for number, (statement, label) in enumerate(cases):
        cons, text, goals = goals
        assert cons == "LCons", (statement, cons)
        request = json.loads(text)
        probe = Probe(binary, work / f"{page.stem}-{number}", 1000000, 25, None, label)
        if label == "refused":
            probe.require("absent", program, request, False)
            continue
        result = probe.witness("proof", program, request, None)
        assert result.used[label], (statement, result.steps)
        if label == "Peel":
            assert result.used[label] == 2, result.steps
        changed = result.steps.replace(json.dumps(label), '"Changed"', 1)
        probe.invalid("wrong-rule", program, request, changed)
        hits += 1
    assert goals == "LNil" and (hits, len(cases) - hits) == count
    print(f"{page.stem} agreed in both dialects. Replayed {hits} witnesses, rejected each altered "
          f"citation and exhausted {len(cases) - hits} negative claims.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("source", type=Path, help="Mettapedia/metta/gslt")
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-groups", type=Path, help="output of scripts/ExportSortArguments.lean")
    parser.add_argument("--require-complete", action="store_true", help="also read the compiled Lean declarations")
    parser.add_argument("--spines-only", action="store_true", help="check the paired ApplicationSpines and imported sort claims")
    args = parser.parse_args()
    if args.spines_only and (args.require_complete or args.lean_groups):
        parser.error("--spines-only and a full declaration comparison are separate checks")
    binary, source = args.cetta.resolve(strict=True), args.source.resolve(strict=True)
    examples, work = source / "examples", args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    check_application_spines(binary, compiler, source, work)
    if args.spines_only:
        return
    instantiation_under_extension(binary, compiler, work)
    driver = work / "claims.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(compiler))})',
        *(compiler_call((source / "module" if name == "ApplicationSpines" else examples) / f"{name}.module",
                        theory, cases, work / f"{name}.tcalc")
          for name, (theory, cases) in CASES.items()),
        "",
    ]))
    ok, *replies = run(binary, driver).splitlines()
    assert ok == "true" and len(replies) == len(CASES), replies
    all_groups = {}
    for reply, (name, (_, cases)) in zip(replies, CASES.items()):
        [(tag, rules, frames, goals)] = forms(reply)
        assert (tag, frames) == ("compiled", "0"), reply[:300]
        program = (work / f"{name}.tcalc").read_text()
        emitted = sum(line.startswith(("(rewrite ", "(infer ")) for line in program.splitlines())
        assert emitted == int(rules), (name, emitted, rules)
        for _, label in cases:
            cons, claim, goals = goals
            assert cons == "LCons", goals
            verify(binary, program, json.loads(claim), label,
                   work=1_000_000 if name == "ApplicationSpines" else 250000)
        assert goals == "LNil", goals
        for rule, groups in instances(program).items():
            all_groups[name, rule] = groups

    if args.lean_groups:
        reference = json.loads(args.lean_groups.read_text())
    elif args.require_complete:
        reference = json.loads(subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/ExportSortArguments.lean"],
            cwd=source.parents[1] / "lean/mettapedia", text=True, capture_output=True, check=True).stdout)
    else:
        reference = None
    if reference is not None:
        print("Lean and CeTTa agree on", compare(all_groups, reference))
        changed = dict(all_groups)
        changed["SortParameters", "Mirror"] = changed["SortParameters", "Mirror"][:-1]
        try:
            compare(changed, reference)
        except AssertionError:
            pass
        else:
            raise AssertionError("a lost nested occurrence was accepted")
    check_schemas(binary, source, work)
    combined(binary, compiler, work)
    spines = premise_arguments(binary, compiler, work)
    spines += scoped_guards(binary, compiler, work)
    spines += repeated_equations(binary, compiler, work)
    spines += implicit_renaming(binary, compiler, work)
    spines += application_arguments(binary, compiler, examples, work)
    spines += repeated_captures(binary, compiler, examples, work)
    spines += returning_arguments(binary, compiler, examples, work)
    spines += contextual_laws(binary, compiler, examples, work)
    spines += bilateral_laws(binary, compiler, examples, work)
    binder_blocks(binary, compiler, examples, work)
    sort_arguments(binary)
    formation_order(binary)
    n = controls(binary, compiler, examples, work)
    print(f"Checked {sum(len(cases) for _, cases in CASES.values())} source claims, six combined cases, "
          f"{spines} contextual calls, {n} formation refusals, variable telescopes, name separation and port order")


if __name__ == "__main__":
    main()
