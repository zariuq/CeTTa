#!/usr/bin/env python3
"""Check partial substitution under binders, equations and sort parameters."""

import argparse
import itertools
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import execute


def language(poly, clause, *, export=False, equation=False):
    """The binder sort and the result index differ in every polymorphic instance."""
    sort, var, params = ("Term(a)", "Term(Color)", "[a]") if poly else ("Term", "Term", "")
    sorts = "Name; Color; Term(a);" if poly else "Name; Term;"
    primary = "Base" if export else "Operators"
    publish = 'Theory Operators() { Base() Exports { Term => Syntax; Name => a; } }' if export else ""
    section = "Equations" if equation else "Rewrites"
    return f"""Module ApplicationScopes {{
  Theory {primary}() {{
    Types {{ {sorts} }}
    Terms {{
      B . |- "b" : Name;
      Var . x:Name |- "var" x : {var};
      Lam{params} . ^x.p:[Name -> {sort}] |- "lam" p : {sort};
      "$eval"{params} . f:{sort}, n:Name |- "pair" f n : {sort};
      Wrap{params} . l:{sort}, n:Name |- "wrap" l n : {sort};
      Dup{params} . u:{sort}, v:{sort}, n:Name |- "dup" u v n : {sort};
    }}
    {section} {{
      Reduce{params} . p:{sort}, n:Name |- {clause};
    }}
  }}
  {publish}
  theory Operators()
}}
"""


def check_rewrite(binary, name, program, poly, exported):
    # The body uses both variables. Substituting B may only change the inner occurrence.
    sort = '"Term"'
    if poly:
        sort = '("Syntax" ("Color"))' if exported else '("Term" ("Color"))'
    index = ' ("Color")' if poly else ""
    lam, pair = f'"Lam"{index}', f'"$eval"{index}'
    redex = f'("Wrap"{index} ({lam} (u. ({lam} (v. ({pair} ("Var" u) v))))) ("B"))'
    reduct = f'({lam} (w. ({pair} ("Var" w) ("B"))))'
    captured = f'({lam} (w. ({pair} ("Var" w) w)))'
    swapped = f'({lam} (w. ({pair} ("Var" ("B")) w)))'
    goal = f'(prove {sort} {redex} ~> '
    witness, proved = execute(binary, program, goal + reduct + ")", 100000)
    assert '(rewrite "Reduce" ' in witness and proved.startswith("(proof proved "), (name, witness, proved)
    [checked] = execute(binary, program, goal + reduct + " " + witness + ")", 100000)
    assert checked.startswith("(proof checked "), (name, checked)
    for wrong in captured, swapped:
        [rejected] = execute(binary, program, goal + wrong + ")", 100000)
        assert rejected.startswith("(proof refused "), (name, wrong, rejected)
        [invalid] = execute(binary, program, goal + wrong + " " + witness + ")", 100000)
        assert invalid.startswith("(proof invalid-witness "), (name, wrong, invalid)


def check_equation(binary, program, direction):
    left, right = '("Wrap" ("Lam" (w. ("Var" w))) ("B"))', '("Var" ("B"))'
    for a, b in ((left, right), (right, left)):
        goal = f'(prove "Term" {a} = {b}'
        witness, result = execute(binary, program, goal + ")", 100000)
        assert f'({direction} "Reduce" ' in witness and result.startswith("(proof proved "), (direction, result)
        [checked] = execute(binary, program, f"{goal} {witness})", 100000)
        assert checked.startswith("(proof checked "), (direction, checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(strict=True), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    commands = [f'!(import! &self {json.dumps(str(lib))})']
    jobs = {}

    def add(name, source, check):
        module, program = work / f"{name}.module", work / f"{name}.tcalc"
        module.write_text(source)
        commands.append(compile_theory(module, "Operators", program))
        jobs[name] = program, check

    for p, outer, kind in itertools.product(("p", "^x.p"), ("s", "renamed"), ("mono", "poly", "export")):
        poly, export = kind != "mono", kind == "export"
        # A global renamed to 'a' must stay distinct from the parameter [a].
        lam = '"Lam"[a]' if export else '"Lam"'
        clause = f'"Wrap"({lam}(^s.{lam}({p})),n) ~> {lam}(^{outer}.(subst p n))'
        group = "bare" if p == "p" else "named"
        add(f"{group}-{outer}-{kind}", language(poly, clause, export=export), (poly, export))
    for direction, sides in (("forward", ('"Wrap"("Lam"(^x.p),n)', "(subst p n)")),
                             ("reverse", ("(subst p n)", '"Wrap"("Lam"(^x.p),n)'))):
        add(direction, language(False, " = ".join(sides), equation=True), direction)
    for i, pair in enumerate(('"Lam"(^x.p),p', 'p,"Lam"(^x.p)')):
        add(f"dup-{i}", language(False, f'"Dup"({pair},n) ~> (subst p n)'), "application needs a function type")
    # The slot may open a body but never turns p : Term into a function.
    for poly, reason in ((False, "application needs a function type"), (True, "incompatible sorts")):
        add(f"non-function-{poly}", language(poly, '"Wrap"("Lam"(p),n) ~> ?p[n]'), reason)
    add("operand", language(True, '"Wrap"("Lam"(^x.p),n) ~> (subst p "Var"(n))'),
        "a rewrite binder argument has the wrong sort")

    driver = work / "application-scopes.metta"
    driver.write_text("\n".join(commands) + "\n")
    answers = run(binary, driver).splitlines()
    assert len(answers) == 1 + len(jobs) and answers[0] == "true", answers
    for (name, (output, check)), line in zip(jobs.items(), answers[1:], strict=True):
        if isinstance(check, tuple):
            assert line == '(compiled "Operators" 1 0)', (name, line)
            check_rewrite(binary, name, output.read_text(), *check)
        elif check in ("forward", "reverse"):
            assert line == '(compiled "Operators" 0 0)', (name, line)
            check_equation(binary, output.read_text(), check)
        else:
            assert line.startswith(f'(gslt:refused "{check}" '), (name, line)
    print("Substitution preserves outer scope across binder spellings, equation orientations and renamed families.")


if __name__ == "__main__":
    main()
