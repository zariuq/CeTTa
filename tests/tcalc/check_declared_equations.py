#!/usr/bin/env python3
"""Search and replay typed equation witnesses from authored GSLT modules."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

from check_contextual_gslt import run


@dataclass(frozen=True)
class Goal:
    name: str
    module: str
    relation: str
    source: str
    target: str
    equations: int
    labels: tuple[str, ...]
    sort: str = "Proc"
    target_sort: str = ""


GOALS = (
    Goal("exchange", "Pi", "=",
         '"PiRep"("PiNu"(^x."PiNu"(^y."PiOut"(x,y))))',
         '"PiRep"("PiNu"(^y."PiNu"(^x."PiOut"(x,y))))',
         8, ("RestrictionExchange",)),
    Goal("extrusion", "Pi", "~>",
         '{"PiNu"(^y."PiInp"(a, ^x."PiOut"(x,y))), "PiOut"(a,b)}',
         '"PiNu"(^y."PiOut"(b,y))',
         8, ("ScopeExtrusion", "Comm")),
    Goal("replication", "Pi", "~>",
         '{"PiRep"("PiInp"(a, ^x."PiOut"(x,a))), "PiOut"(a,b)}',
         '{"PiRep"("PiInp"(a, ^x."PiOut"(x,a))), "PiOut"(b,a)}',
         8, ("ReplicationUnfold", "Comm")),
    Goal("ambient", "AmbientNu", "~>",
         '{"AAmb"(a,"ANu"(^y."AIn"(b,"AZero"))), "AAmb"(b,"AZero")}',
         '"ANu"(^y."AAmb"(b,"AAmb"(a,"AZero")))',
         9, ("AmbientBoundary", "ScopeExtrusion", "In")),
    Goal("ccs", "CCS", "~>",
         '{"CNu"(^y."CSum"({"CAct"(a,"CSum"({"CTau"("CNil")}))})), "CSum"({"CCoAct"(a,"CNil")})}',
         '"CNu"(^y."CSum"({"CTau"("CNil")}))',
         4, ("ScopeExtrusion", "React")),
    Goal("alias", "Aliased", "~>", '"A"', '"C"', 1, ("Alias", "Fire"), sort="Term"),
)


def lower_goal(goal, modules, output, *, module_path=None, theory="",
               free='(LCons ("a" (tbase "Name")) (LCons ("b" (tbase "Name")) LNil))'):
    module, library, source, target, destination, entry = map(json.dumps, (
        str(module_path or modules / f"{goal.module}.module"), str(modules), goal.source, goal.target, str(output), theory,
    ))
    sort = json.dumps(goal.sort)
    target_sort = json.dumps(goal.target_sort or goal.sort)
    written_sort = json.dumps(sort if sort == target_sort else f"(sorts {sort} {target_sort})")
    return f'''!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {module} {entry} (LCons {library} LNil)))
   ((Compiled $rules $frames $text) (gslt:transform-language $lang))
   ($free {free})
   ($reader (gslt:pattern-reader))
   ($source (gslt:transform-object-at $lang (tbase {sort}) $free (gslt:read-term $reader $lang {source})))
   ($target (gslt:transform-object-at $lang (tbase {target_sort}) $free (gslt:read-term $reader $lang {target})))
   ($written (fs:write {destination} (format-args "{{}}(prove {{}} {{}} {goal.relation} {{}})\\n" ($text {written_sort} $source $target)))))
  (lowered {json.dumps(goal.name)}))'''


def write_goal(work, name, declarations, goal, witness=None):
    result = work / f"{name}.tcalc"
    statement = goal if witness is None else f"{goal[:-1]} {witness})"
    result.write_text(f"{declarations}\n{statement}\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    driver = work / "lower-goals.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    extension = work / "pi-equation-extension.tcalc"
    growth = Path(__file__).with_name("carrier_growth.module").resolve(strict=True)
    original = next(goal for goal in GOALS if goal.name == "extrusion")
    extended = Goal("extended", original.module, original.relation, original.source,
                    original.target, original.equations + 1, original.labels)
    commands = [lower_goal(goal, modules, paths[goal.name]) for goal in GOALS]
    commands.append(lower_goal(extended, modules, extension, module_path=growth, theory="PiEquations"))
    wrong_scope = work / "BinderSorts.module"
    wrong_scope.write_text("""Module BinderSorts {
  Theory BinderSorts() {
    Types { A; B; Term; }
    Terms {
      KeepA . ^p:[A -> Term] |- "a" p : Term;
      KeepB . ^p:[B -> Term] |- "b" p : Term;
    }
    Equations {
      Wrong . P:Term |- "KeepA"(^x.P) = "KeepB"(^x.P);
    }
  }
  theory BinderSorts()
}
""")
    commands.append(f'!(gslt:compile-transform {json.dumps(str(wrong_scope))} "" LNil)')
    driver.write_text("\n".join(imports + commands) + "\n")
    observed = run(binary, driver).splitlines()
    assert [line for line in observed if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in (*GOALS, extended)
    ], observed
    assert observed[-1] == (
        '(gslt:refused "an equation binder argument has the wrong sort" ("Wrong" ("P" right (LCons 0 (LCons 0 LNil)))))'
    ), observed[-1]
    witnesses = {}
    for goal in GOALS:
        program = paths[goal.name].read_text().splitlines()
        assert sum(line.startswith("(equation ") for line in program) == goal.equations
        result = run(binary, "--lang", "tcalc", "--profile", "budget=1000000", paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert result[0].count("(rewrite ") == int(goal.relation == "~>"), result
        assert all(f'"{label}" (at' in result[0] for label in goal.labels), result
        declarations, statement = "\n".join(program[:-1]), program[-1]
        path = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert run(binary, "--lang", "tcalc", path).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    original_pi, original_goal, original_witness = witnesses["extrusion"]
    added_pi, added_goal = extension.read_text().rstrip().rsplit("\n", 1)
    assert original_goal == added_goal and set(original_pi.splitlines()).issubset(added_pi.splitlines())
    path = write_goal(work, "extended-replay", added_pi, added_goal, original_witness)
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
    path = write_goal(work, "wrong-sort-law", added_pi, added_goal,
                      original_witness.replace('"ScopeExtrusion"', '"Notes"', 1))
    assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")

    pi, statement, witness = witnesses["exchange"]
    for name, goal, altered in (
        ("wrong-place", statement, witness.replace("(at 0)", "(at)", 1)),
        ("wrong-binding", statement, witness.replace("^0 ^1", "^0 ^0", 1)),
        ("missing-rewrite", statement.replace(" = ", " ~> ", 1), witness),
    ):
        path = write_goal(work, name, pi, goal, altered)
        assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness "), name

    source = '("PiNu" (lam ("PiPar" ("PiInp" ((Free "Name") "a") (lam ("PiOut" ^0 ^1))) '
    source += '("PiOut" ^0 ((Free "Name") "b")))))'
    target = '("PiPar" ("PiNu" (lam ("PiInp" ((Free "Name") "a") (lam ("PiOut" ^0 ^1))))) '
    target += '("PiOut" ((Free "Name") "y") ((Free "Name") "b")))'
    path = write_goal(work, "escaped-name", pi, f'(prove "Proc" {source} = {target})',
                      f'(witness (reverse "ScopeExtrusion" (at) {target}))')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")

    ill_formed = '("PiRep" ((Free "Name") "a"))'
    path = write_goal(work, "ill-formed", pi, f'(prove "Proc" {ill_formed} = {ill_formed})')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof refused ")

    path = write_goal(work, "lambda", '(native-binder lam)\n(result-sort A Value)\n(result-sort B Value)\n'
                      '(equation Swap (at Value (A) = (B)))', '(prove (Arrow Value Value) (x. (A)) = (y. (B)))')
    result = run(binary, "--lang", "tcalc", path).splitlines()
    assert len(result) == 2 and result[-1].startswith("(proof proved ") and '"Swap" (at 0)' in result[0], result

    generative = ('(result-sort Z Value)\n(result-sort Box Value)\n(result-sort Wrap Value)\n'
                  '(congruence Box 0 Value)\n(congruence Wrap 0 Value)\n'
                  '(equation Add (at Value (Z) = (Wrap $extra)))')
    statement = '(prove Value (Box (Z)) = (Box (Wrap (Wrap (Z)))))'
    path = write_goal(work, "generative", generative, statement)
    result = run(binary, "--lang", "tcalc", path).splitlines()
    assert result[-1].startswith("(proof proved ") and "(symmetry " in result[0], result
    no_step = write_goal(work, "step-free-proof", generative, '(prove Value (Z) ~> (Wrap (Z)))')
    assert run(binary, "--lang", "tcalc", "--profile", "budget=100", no_step).startswith('(proof refused ')
    no_successors = write_goal(work, "step-free-successors", generative, '(successors Value (Z))')
    assert run(binary, "--lang", "tcalc", "--profile", "budget=100", no_successors).startswith('(successors complete ')
    directed = generative + '\n(rewrite Grow (at Value (Z) ~> (Wrap (Z))))'
    one_step = write_goal(work, "with-directed-rule", directed, '(prove Value (Z) ~> (Wrap (Z)))')
    step_result = run(binary, "--lang", "tcalc", one_step).splitlines()
    assert '(rewrite "Grow" (at)' in step_result[0] and step_result[-1].startswith('(proof proved '), step_result
    path = write_goal(work, "generative-proved", generative, statement, result[0])
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
    path = write_goal(work, "generative-replay", generative, statement,
                      '(witness (forward "Add" (at 0) (Box (Wrap (Wrap (Z))))))')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")

    aliases, _, _ = witnesses["alias"]
    path = write_goal(work, "alias-outcomes", aliases, '("A")')
    output = run(binary, "--lang", "tcalc", path).splitlines()
    assert '(outcome ("C"))' in output and "(finished true) (cycle false)" in output[-1], output
    equations_only = "\n".join(line for line in aliases.splitlines() if not line.startswith("(rewrite "))
    path = write_goal(work, "alias-class", equations_only, '("B")')
    output = run(binary, "--lang", "tcalc", path).splitlines()
    assert '(outcome ("A"))' in output and "(finished true) (cycle false)" in output[-1], output

    open_class = '''(result-sort A T)
(result-sort B T)
(result-sort Wrap T)
(congruence Wrap 0 T)
(context Wrap 0)
(equation Grow (at T (A) = (Wrap (A))))
(rewrite Fire (at T (A) ~> (B)))
'''
    path = write_goal(work, "witnessed-open-class", open_class, "(successors T (A))")
    output = run(binary, "--lang", "tcalc", "--profile", "budget=300", path).splitlines()
    assert output[-1].startswith("(successors unfinished "), output
    assert any(line.startswith("(successor (B) ") for line in output[:-1]), output
    for i, line in enumerate(output[:-1]):
        value, sep, witness = line.removeprefix("(successor ").removesuffix(")").partition(" (witness ")
        assert sep, line
        replay = write_goal(work, f"open-class-{i}-replay", open_class, f"(prove T (A) ~> {value})", "(witness " + witness)
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")

    assert run(binary, "--lang", "tcalc", "--profile", "budget=3000", paths["ambient"]).startswith("(proof unfinished ")
    print("Authored equation search, replay, formation, freshness and unfinished-search controls passed.")


if __name__ == "__main__":
    main()
