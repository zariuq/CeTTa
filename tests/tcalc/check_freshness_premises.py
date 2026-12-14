#!/usr/bin/env python3
"""Check authored freshness and replay it on the instantiated subject."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


CASES = (
    ("shadowed", '"Pair"(a,"Lam"(^a."Var"(a)))', '"Ok"', "Apart"),
    ("free", '"Pair"(a,"Lam"(^b."Var"(a)))', '"Ok"', ""),
    ("different", '"Pair"(a,"Var"(b))', '"Ok"', "Apart"),
    ("constant", '"Pair"("Constant","Var"(b))', '"Ok"', ""),
    ("bound-name", '"Lam"(^a."Pair"(a,"Var"(b)))', '"Lam"(^a."Ok")', "Apart"),
    ("bound-occurs", '"Lam"(^a."Pair"(a,"Var"(a)))', '"Lam"(^a."Ok")', ""),
    ("bound-shadow", '"Lam"(^a."Pair"(a,"Lam"(^a."Var"(a))))', '"Lam"(^a."Ok")', "Apart"),
    ("bound-under", '"Lam"(^a."Pair"(a,"Lam"(^b."Var"(a))))', '"Lam"(^a."Ok")', ""),
    ("sibling", '"Lam"(^a."Lam"(^b."Pair"(a,"Var"(b))))', '"Lam"(^a."Lam"(^b."Ok"))', "Apart"),
    ("literal", '"Check"("Var"(b))', '"Ok"', "Literal"),
    ("literal-occurs", '"Check"("Var"(a))', '"Ok"', ""),
    ("each-fresh", '"CheckAll"(a,{"Lam"(^a."Var"(a)),"Var"(b)})', '"Ok"', "AllApart"),
    ("each-occurs", '"CheckAll"(a,{"Lam"(^a."Var"(a)),"Var"(a)})', '"Ok"', ""),
)


def check_application_roles(binary, work, library):
    """The object constructor, a formal application and an opened body can coexist."""
    from check_authored_judgments import compile_theory
    from guest_derivations import execute

    original = Path(__file__).with_name("application_roles.module").read_text()
    commands = [f'!(import! &self {json.dumps(str(library))})']
    names = ("$eval", "invoke", "open-body", "@apply", "$map", "$zip")
    for i, label in enumerate(names):
        source = work / f"operator-{i}.module"
        source.write_text(original.replace("$eval", label).replace("^a.", "^other.").replace("?f[a]", "?f[other]"))
        commands.append(compile_theory(source, "Operators", work / f"operator-{i}.tcalc"))
    # A constructor may bear the same spelling as a primitive. Only
    # quoted constructor names are eligible for notation expansion.
    source = Path(__file__).with_name("application_roles.module").resolve()
    for role in ("invoke", "open-body"):
        for head in (role, json.dumps(role)):
            notation = f'((definition {head} ("f" "x") "x"))'
            commands.append(f'!(case (gslt:compile-transform-using-notation {json.dumps(str(source))} '
                            f'"Operators" LNil {notation}) '
                            '(((Compiled $n $k $text) (ok $n $k)) ($error $error)))')
    driver = work / "applications.metta"
    driver.write_text("\n".join(commands) + "\n")
    answers = run(binary, driver).splitlines()
    expected = ["true", *['(compiled "Operators" 6 0)'] * len(names)]
    for role in ("invoke", "open-body"):
        expected.extend([f'(gslt:refused "a notation head must be a constructor name" {role})', '(ok 6 0)'])
    assert answers == expected, answers

    def prove(program, left, actual, wrong, label):
        statement = f'(prove "Term" {left} ~> {actual})'
        witness, result = execute(binary, program, statement, 100000)
        assert f'(rewrite "{label}" ' in witness and result.startswith("(proof proved "), result
        [checked] = execute(binary, program, f"{statement[:-1]} {witness})", 100000)
        assert checked.startswith("(proof checked "), checked
        changed = f'(prove "Term" {left} ~> {wrong}'
        [rejected] = execute(binary, program, changed + ")", 100000)
        assert rejected.startswith("(proof refused "), rejected
        [invalid] = execute(binary, program, f"{changed} {witness})", 100000)
        assert invalid.startswith("(proof invalid-witness "), invalid

    for i, head in enumerate(names):
        program = (work / f"operator-{i}.tcalc").read_text()
        a, b = '("Var" ("A"))', '("Var" ("B"))'
        pair = f'("{head}" {a} ("B"))'
        prove(program, f'("Read" {pair})', a, b, "Literal")
        prove(program, f'("Write" {a} ("B"))', pair, b, "Emit")
        for form, step in (("Run", "Apply"), ("Send", "Substitute"), ("Bare", "Implicit"), ("Body", "Explicit")):
            left = f'("{form}" ("Lam" (x. ("Var" x))) ("B"))'
            prove(program, left, b, a, step)
            # Substitution must respect the inner binder even when the
            # argument was one of the source constructor's actual fields.
            nested = f'("{form}" ("Lam" (x. ("Lam" (y. ("{head}" ("Var" x) y))))) ("B"))'
            target = f'("Lam" (z. ("{head}" {b} z)))'
            capture = f'("Lam" (z. ("{head}" ("Var" z) z)))'
            prove(program, nested, target, capture, step)


def check_scope_rules(binary, work, library):
    """Distinguish a free parameter, a local binder and a literal with the same spelling."""
    from check_authored_judgments import compile_theory
    from guest_derivations import execute

    original = Path(__file__).with_name("freshness_scopes.module").resolve()
    calls = [f'!(import! &self {json.dumps(str(library))})']
    for entry in ("Use", "Lexical", "Contradiction", "LostName", "Functions"):
        calls.append(compile_theory(original, entry, work / f"{entry}.tcalc"))
    renamed = work / "fresh-renamed.module"
    renamed.write_text(original.read_text().replace("^a.", "^other."))
    calls.append(compile_theory(renamed, "Use", work / "renamed.tcalc"))
    driver = work / "check-lexical.metta"
    driver.write_text("\n".join(calls) + "\n")
    output = run(binary, driver).splitlines()
    assert output[:3] == ["true", '(compiled "Use" 2 0)', '(compiled "Lexical" 3 0)'], output
    assert output[3].startswith('(gslt:refused "a local freshness subject contains '), output
    assert output[4].startswith('(gslt:refused "a binder argument disagrees with '), output
    assert output[5:] == ['(compiled "Functions" 2 0)', '(compiled "Use" 2 0)'], output

    def prove(program, left, right, succeeds, op="~>"):
        statement = f'(prove "Term" {left} {op} {right})'
        result = execute(binary, program, statement, 100000)
        verdict = "proved" if succeeds else "refused"
        assert result[-1].startswith(f"(proof {verdict} "), (statement, result)
        if succeeds:
            [read] = execute(binary, program, f"{statement[:-1]} {result[0]})", 100000)
            assert read.startswith("(proof checked "), (statement, read)
        return result[0]

    for path in ("Use", "renamed"):
        program = (work / f"{path}.tcalc").read_text()
        assert program.count('(fresh "Term" $a $p)') == 2, program
        a, b = ('((Free "Name") "a")', '((Free "Name") "b")')
        for name, other in ((a, b), (b, a)):
            for x in (name, other):
                body = f'("Var" {x})'
                prove(program, f'("Free" {name} {body})', f'("Lam" (u. {body}))', x != name)
                sibling = '("Lam" (u. ("Var" u)))'
                prove(program, f'("Triple" {name} {body} {sibling})',
                      f'("Pair" {body} {sibling})', x != name)

    # A written spine has already supplied the function arguments.
    # Swapping the spine interchanges the two bound choices only.
    program = (work / "Functions.tcalc").read_text()
    assert "(@apply (@apply" not in program and program.count('(literal-name "a")') == 2, program
    for head, kept in (("Choose", "left"), ("TestBoth", "right")):
        for x in ("left", "right", a, b):
            function = f'(left. (right. ("Var" {x})))'
            prove(program, f'("{head}" {a} {b} {function})', '("Ok")', x in (kept, b))

    program = (work / "Lexical.tcalc").read_text()
    def guard(body):
        return f'("Guard" (x. (y. {body})))'

    for term in ("x", "y", '("A")'):
        prove(program, guard(f'("Pair" {term} ("Pair" x y))'), guard(term), True)
        result = "y" if term == "x" else term
        prove(program, guard(f'("Pair" {term} x)'), f'("Keep" (y. {result}))', term != "x")
        prove(program, guard(f'("Pair" ("Pair" {term} x) y)'),
              guard(f'("Pair" x {term})'), term != "x")

    # Renaming the two relevant abstractions together must not
    # rename a free literal or change the list of legal contractions.
    alpha = work / "fresh-local-names.module"
    alpha.write_text(original.read_text().replace("^a.", "^other.")
                     .replace('^other."Var"(a)', '^other."Var"(other)')
                     .replace('      Split . p:Term, q:Term | a #', '      Split . p:Term, q:Term | other #'))
    modules = [original, alpha]
    # Change only the inner binder, leaving the capture and guard fixed.
    for inner in ("c", "b"):
        variant = work / f"guard-inner-{inner}.module"
        variant.write_text(original.read_text().replace('a # "Pair"("Lam"(^a.p),q)',
                                                        f'a # "Pair"("Lam"(^{inner}.p),q)'))
        modules.append(variant)
    variants = []
    calls = [f'!(import! &self {json.dumps(str(library))})']
    for i, module in enumerate(modules):
        movement = work / f"literals-{i}.tcalc"
        equation = work / f"exchange-{i}.tcalc"
        variants.append((movement, equation))
        calls.extend((compile_theory(module, "Literals", movement), compile_theory(module, "Exchange", equation)))
    driver.write_text("\n".join(calls) + "\n")
    compiled = run(binary, driver).splitlines()
    assert compiled == ["true", *['(compiled "Literals" 9 0)', '(compiled "Exchange" 0 0)'] * len(modules)], compiled

    def var(name):
        return f'("Var" ((Free "Name") "{name}"))'

    def lam(body):
        return f'("Lam" (u. {body}))'

    tied = lam('("Var" u)')
    for movement, equation in variants:
        program = movement.read_text()
        assert program.count('(literal-name "a")') == 6, program
        for atom in ("a", "b"):
            body = var(atom)
            for left, right in (
                (f'("Pair" {body} {tied})', '("Ok")'),
                (f'("Check" {body})', lam(body)),
                (f'("Test" {body})', '("Ok")'),
                (f'("Batch" {body} ("Many" {body}))', '("Ok")'),
                (f'("Other" {lam(body)} {tied})', lam(body)),
            ):
                prove(program, left, right, atom != "a")
            left, right = f'("Pair" {body} {tied})', f'("Pair" {tied} {body})'
            for start, finish in ((left, right), (right, left)):
                prove(equation.read_text(), start, finish, atom != "a", op="=")
        prove(program, f'("Other" {tied} {tied})', tied, True)

        for p in (var("a"), var("b"), '("Var" u)'):
            for q in (var("a"), var("b")):
                after = f'("Pair" {lam(p)} {q})'
                # The local binder restricts p. Weakening already
                # makes q independent of the introduced name.
                prove(program, f'("Cases" {lam(p)} {q})', after, p != '("Var" u)')
                # The binder inside the subject hides the only local anchor.
                prove(program, f'("Cases" {lam(p)} {q})', '("Ok")', var("a") not in (p, q))
                # A declared parameter is one name in the whole subject.
                for name in ("a", "b"):
                    left = f'("Triple" ((Free "Name") "{name}") {lam(p)} {q})'
                    prove(program, left, after, var(name) not in (p, q))


def check_dependencies(binary, work, library, example):
    """Compare local freshness in both argument orders, including through a theory application."""
    from check_authored_judgments import compile_theory
    from guest_derivations import execute

    written = example.read_text()
    programs = []
    calls = [f'!(import! &self {json.dumps(str(library))})']
    for order, names in enumerate((("A", "B"), ("B", "A"), ("u", "v"), ("v", "u"))):
        a, b = names
        other = b if a in ("A", "u") else a
        excluded = a if a in ("A", "u") else b
        source = example
        if order:
            source = work / f"display-{order}.module"
            layout = f"^[{a},{b}]"
            # The quoted constructor A stays data even when A is also a binder.
            clauses = written.replace('^[A,B]."Pair"(p,"Pair"(A,B))',
                                      f'{layout}."Pair"(p,"Pair"({excluded},{other}))')
            clauses = clauses.replace("A # p", f"{excluded} # p").replace('^B.p', f'^{other}.p')
            source.write_text(clauses.replace('  theory Reading()', '''  Theory Again(base:Reading) { base }
  Theory Use() { Again(Reading()) }
  theory Use()'''))
        output = work / f"dependencies-{order}.tcalc"
        programs.append((output, a, b, excluded, other))
        calls.append(compile_theory(source, "", output))

    # Removing a middle argument cannot be represented by choosing a
    # shorter prefix of the telescope. The two retained slots also move.
    equation = work / "equation.module"
    equation.write_text('''Module DependencyCases {
  Theory Logic() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Pair . u:T, v:T |- "pair" u v : T;
      Guard . ^[A,B,C].body:[T -> T -> T -> T] |- "guard" body : T;
      Keep . ^[C,A].body:[T -> T -> T] |- "keep" body : T;
    }
    Equations {
      Retain . p:T | B # p |- "Guard"(^[A,B,C].p) = "Keep"(^[C,A].p);
    }
  }
  Theory Hidden(base:Logic) { base }
  Theory Reading() { Hidden(Logic()) }
  theory Reading()
}
''')
    law = work / "equation.tcalc"
    calls.append(compile_theory(equation, "", law))
    driver = work / "dependency-conditions.metta"
    driver.write_text("\n".join(calls) + "\n")
    compiled = run(binary, driver).splitlines()
    assert compiled == ["true", *['(compiled "" 3 0)'] * len(programs), '(compiled "" 0 0)'], compiled

    def prove(program, left, relation, right, *, succeeds):
        statement = f'(prove "T" {left} {relation} {right})'
        result = execute(binary, program, statement, 100000)
        if not succeeds:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (statement, result)
            return
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (statement, result)
        [read] = execute(binary, program, f"{statement[:-1]} {result[0]})", 100000)
        assert read.startswith("(proof checked "), (statement, read)
        return result[0]

    for path, a, b, x, y in programs:
        program = path.read_text()
        assert "(fresh " not in program and f"(@apply $p {y})" in program
        for head in ("Guard", "Probe"):
            def source(body):
                return f'("{head}" ({a}. ({b}. ("Pair" {body} ("Pair" {x} {y})))))'

            def target(body):
                return f'("Keep" ({y}. {body}))'

            for body in (y, f'("Pair" {y} {y})', '("A")', '("B")'):
                witness = prove(program, source(body), "~>", target(body), succeeds=True)
                assert ("(premises (step " in witness) == (head == "Probe"), witness
                forbidden = source(x)
                [tampered] = execute(binary, program,
                                     f'(prove "T" {forbidden} ~> {target(body)} {witness})', 100000)
                assert tampered.startswith("(proof invalid-witness "), (forbidden, tampered)
            prove(program, source(x), "~>", target(y), succeeds=False)
            prove(program, source(y), "~>", target('("A")'), succeeds=False)

    program = law.read_text()
    assert "(fresh " not in program and program.count('(@apply $p A C)') == 2
    for body in ("A", "C", '("A")', '("Pair" A C)', '("Pair" C A)', "B"):
        left = f'("Guard" (A. (B. (C. {body}))))'
        right = f'("Keep" (C. (A. {body if body != "B" else "C"})))'
        for s, t in ((left, right), (right, left)):
            prove(program, s, "=", t, succeeds=body != "B")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path, help="directory with the authored DisplayScopes example")
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    check_scope_rules(binary, work, lib / "tcalc_gslt_transform.metta")
    check_application_roles(binary, work, lib / "tcalc_gslt_transform.metta")
    if options.gslt_source:
        check_dependencies(binary, work, lib / "tcalc_gslt_transform.metta",
                           options.gslt_source.resolve(strict=True) / "examples/DisplayScopes.module")
    module = Path(__file__).with_name("freshness_premises.module").resolve(strict=True)
    paths = {name: work / f"{name}.tcalc" for name, *_ in CASES}
    driver = work / "lower-freshness.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    goals = [Goal(name, "FreshnessPremises", "~>", source, target, 0, (label,), sort="Term")
             for name, source, target, label in CASES]
    driver.write_text("\n".join(imports + [lower_goal(goal, modules, paths[goal.name], module_path=module)
                                          for goal in goals]) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{name}")' for name, *_ in CASES
    ], output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    witnesses = {}
    for name, _, _, label in CASES:
        declarations, statement = paths[name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == 3 and declarations.count("(fresh ") == 3, declarations
        result = observe(paths[name]).splitlines()
        if not label:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (name, result)
            continue
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (name, result)
        assert f'"{label}" (at' in result[0] and "(fresh-proof)" in result[0], result[0]
        replay = write_goal(work, f"{name}-replay", declarations, statement, result[0])
        assert observe(replay).startswith("(proof checked "), (name, result[0])
        witnesses[name] = result[0]

    for invalid, valid in (("free", "shadowed"), ("constant", "different"), ("literal-occurs", "literal"),
                           ("each-occurs", "each-fresh"), ("bound-occurs", "bound-name"),
                           ("bound-under", "bound-shadow")):
        declarations, statement = paths[invalid].read_text().rstrip().rsplit("\n", 1)
        forged = write_goal(work, f"{invalid}-forged", declarations, statement, witnesses[valid])
        assert observe(forged).startswith("(proof invalid-witness "), invalid

    print("Freshness checks free and opened names, distinguishes shadowing and is rechecked on replay.")


if __name__ == "__main__":
    main()
