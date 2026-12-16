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


def collection_fillings(binary, work):
    """The target can forget the position and even the value chosen at a hole."""
    cases = (
        ("set", "HashSet", "", '("C" ("K"))', '("K")'),
        ("bag", "HashBag", "", '("C" ("A") ("K"))', '("A")'),
        ("bag", "HashBag", ' flatten (unit ("E"))', '("K")', '("E")'),
        ("bag", "HashBag", ' flatten (unit ("E"))', '("C" ("A") ("A") ("K"))', '("C" ("A") ("A"))'),
    )
    for n, (kind, carrier, laws, target, choice) in enumerate(cases):
        for direction, sides in (("forward", '("U" $x) = $y'), ("reverse", '$y = ("U" $x)')):
            program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "E" "T")
(result-sort "K" "T")
(result-sort "Z" "V")
(result-sort "U" "T")
(congruence "U" 0 "V")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T"){laws})
(equation "Pick" (at "T" {sides}))"""
            for bound in (False, True):
                def wrap(value):
                    return f"(lam {value})" if bound else value

                sort, place = ('(Arrow "T" "T")', "0 1") if bound else ('"T"', "1")
                # The replacement can mention the enclosing binder.
                end = target.replace('("A")', '^0') if bound else target
                picked = choice.replace('("A")', '^0') if bound else choice
                key = f"fill-{n}-{direction}-{int(bound)}"
                source = wrap('("C" ("K") ("U" ("Z")))')
                goal = f"(prove {sort} {source} = {wrap(end)})"
                path = write_goal(work, key, program, goal)
                lines = run(binary, "--lang", "tcalc", "--profile", "budget=30000", path).splitlines()
                expected = wrap(f'("C" ("K") {picked})')
                prefix = f'(witness ({direction} "Pick" (at {place}) '
                assert len(lines) == 2 and lines[1].startswith("(proof proved "), (key, lines)
                assert lines[0] == prefix + expected + "))", (key, lines)
                for label, proof in (("found", lines[0]), ("compact", prefix + wrap(end) + "))")):
                    path = write_goal(work, key + "-" + label, program, goal, proof)
                    result = run(binary, "--lang", "tcalc", path)
                    assert result.startswith("(proof checked "), (key, label, result)
                # Change the untouched member in both the goal and its certificate.
                forged = wrap(end.replace('("K")', '("A")'))
                path = write_goal(work, key + "-changed", program, f"(prove {sort} {source} = {forged})",
                                  prefix + forged + "))")
                result = run(binary, "--lang", "tcalc", path)
                assert result.startswith("(proof invalid-witness "), (key, result)

    # A proper part of a flattened collection uses the same filling law.
    for kind, carrier, cut in (("vec", "Vec", "segment 0 2"),
                               ("bag", "HashBag", "cut 0 1"), ("set", "HashSet", "cut 0 1")):
        program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "D" "T")
(result-sort "K" "T")
(result-sort "E" "T")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T") flatten (unit ("E")))
(equation "Pick" (at "T" ("C" ("A") ("B")) = $y))"""
        key = f"fill-{kind}-cut"
        source = '("C" ("A") ("B") ("K"))'
        target = '("C" ("D") ("K"))'
        goal = f'(prove "T" {source} = {target})'
        path = write_goal(work, key, program, goal)
        proof, verdict = run(binary, "--lang", "tcalc", "--profile", "budget=30000", path).splitlines()
        assert verdict.startswith("(proof proved ") and f"(at ({cut}))" in proof, (proof, verdict)
        path = write_goal(work, key + "-replay", program, goal, proof)
        assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
        wrong = target.replace('("K")', '("A")')
        path = write_goal(work, key + "-changed", program, goal.replace(target, wrong), proof.replace(target, wrong))
        assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")
        if kind == "set":
            overlap = '("C" ("A") ("D") ("K"))'
            proof = f'(witness (forward "Pick" (at (cut (keep 0) 1)) {overlap}))'
            path = write_goal(work, key + "-keep", program, goal.replace(target, overlap), proof)
            assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")


def scoped_fillings(binary, work):
    """Match the enclosing collection before choosing a value inside each binder."""
    grammar = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "K" "T")
(result-sort "U" "T")
(congruence "U" 0 "T")
(result-sort "V" "T")
(congruence "V" 0 "T")
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(result-sort "Box" "T")
(congruence "Box" 0 (Arrow "T" "T") (body "T"))
(result-sort "C" "T")
(collection "C" bag (rest (HashBag "T")) (sort "T"))
(result-sort "D" "T")
(collection "D" set (rest (HashSet "T")) (sort "T"))
(result-sort "S" "T")
(collection "S" set (rest (HashSet "T")) (sort "T") flatten)
"""

    def trial(name, start, end, ports, rhs="$y", *, index=None, changed=None):
        program = grammar + f'(equation "Pick" (at "T" ("U" $x) = {rhs}))'
        goal = f'(prove "T" {start} = {end})'

        def run_goal(label, witness=None, request=goal):
            path = write_goal(work, name + "-" + label, program, request, witness)
            return run(binary, "--lang", "tcalc", "--profile", "budget=60000", path).splitlines()

        prefix = f'(witness (forward "Pick" (at {ports}) '
        proof, verdict = run_goal("search")
        assert verdict.startswith("(proof proved ") and proof.startswith(prefix), (name, proof, verdict)
        if index is not None:
            marker = f"(lam ^{index})"
            assert marker in proof, proof
            wrong = proof.replace(marker, f"(lam ^{1 - index})")
            assert run_goal("swapped", wrong)[-1].startswith("(proof invalid-witness "), wrong
        for label, witness in (("printed", proof), ("compact", prefix + end + "))")):
            reading, verdict = run_goal(label, witness, goal.replace("(prove ", "(read-proof "))
            assert verdict.startswith("(proof checked "), (name, label, reading, verdict)
            if index is not None:
                assert marker in reading, (label, reading)
        if changed:
            wrong = prefix + changed + "))"
            result = run_goal("changed", wrong, f'(prove "T" {start} = {changed})')
            assert result[-1].startswith("(proof invalid-witness "), (name, result)
        return run_goal

    keep = '("Box" (x. ("K")))'
    hole = '("Box" (x. ("U" x)))'
    trial("member", f'("C" {keep} {hole})', f'("C" ("Box" (z. z)) {keep})',
          "1 0 0", changed='("C" ("Box" (z. z)) ("Box" (x. ("A"))))')
    fixed = f'("Box" (u. ("D" {keep})))'
    start = f'("C" {fixed} ("Box" (w. ("D" {keep} {hole}))))'
    for index, value in enumerate(("v", "w")):
        end = f'("C" ("Box" (w. ("D" ("Box" (v. {value})) {keep}))) {fixed})'
        trial(f"nested-{index}", start, end, "1 0 0 1 0 0", index=index)

    # After deduplication either member can be selected. The unchanged
    # argument of Pair determines which of those choices can work.
    pair = '("Pair" ("A") ("A")) ("Pair" ("K") ("K"))'
    trial("shared", f'("D" {pair} ("Pair" ("A") ("U" ("A"))))', f'("D" {pair})', "1 1")

    # A flattened filling can overlap the context even at equal arity.
    start, end = '("S" ("K") ("U" ("A")))', '("S" ("K") ("V" ("A")))'
    trial("overlap", start, end, "1", '("S" ("K") ("V" $y))')
    check = trial("explicit", start, end, "1")
    actual = f'(witness (forward "Pick" (at 1) ("S" ("K") {end})))'
    reading, verdict = check("retained", actual, f'(read-proof "T" {start} = {end})')
    assert verdict.startswith("(proof checked ") and actual in reading, reading


def retained_member_addresses(binary, work):
    """Two parallel rules at one member give two proofs for each disposition."""
    program = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "C" "T")
(result-sort "X" "T")
(collection "C" set (rest (HashSet "T")) (sort "T") flatten)
(context "C" each)"""
    source = '("C" ("A") ("B"))'
    retained = '("C" ("A") ("B") ("X"))'
    for index, (member, other) in enumerate((("A", "B"), ("B", "A"))):
        rules = ("First", "Second")
        declarations = program + "".join(
            f'\n(rewrite "{rule}" (at "T" ("{member}") ~> ("X")))' for rule in rules)
        key = f"member-address-{index}"
        path = write_goal(work, key, declarations, f'(derivations "T" {source})')
        *edges, status = run(binary, "--lang", "tcalc", path).splitlines()
        assert status.startswith("(derivations complete "), status
        for port, target in ((str(index), f'("C" ("{other}") ("X"))'), (f"(keep {index})", retained)):
            goal = f'(prove "T" {source} ~> {target})'
            for rule in rules:
                proof = f'(witness (rewrite "{rule}" (at {port}) {target}))'
                edge = f'(edge {goal[:-1]} {proof}))'
                assert edge in edges, (key, edge, edges)
                edges.remove(edge)
            proof = f'(witness (rewrite "First" (at (cut {port})) {target}))'
            path = write_goal(work, key + ("-keep" if target == retained else "-consume"),
                              declarations, goal, proof)
            verdict = run(binary, "--lang", "tcalc", path)
            assert verdict.startswith("(proof invalid-witness "), (key, verdict)
        assert not edges, (key, edges)


def nested_carriers(binary, work):
    """A second constructor may erase its singleton or share the outer unit."""
    for kind, carrier in (("vec", "Vec"), ("bag", "HashBag"), ("set", "HashSet")):
        program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "E" "T")
(result-sort "K" "T")
(result-sort "X" "T")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T") flatten (unit ("E")))
(context "C" each)
(result-sort "D" "T")
"""
        inner = '(collection "D" bag (rest (HashBag "T")) (sort "T")'
        start = '("C" ("A") ("B") ("K"))'
        result = '("C" ("X") ("K"))'
        cases = (
            ("cut", '("D" ("C" ("A") ("B")))', result),
            ("root", '("C" ("D" ("C" ("A") ("B"))) ("K"))', '("X")'),
            ("unit", '("C" ("D") ("A") ("B"))', result),
        )
        for name, pattern, target in cases:
            key = f"nested-{kind}-{name}"
            law = ' (unit ("E"))' if name == "unit" else " flatten"
            rule = f'\n(rewrite "Pick" (at "T" {pattern} ~> ("X")))'
            declarations = program + inner + law + ")" + rule
            goal = f'(prove "T" {start} ~> {target})'
            path = write_goal(work, key, declarations, goal)
            lines = run(binary, "--lang", "tcalc", "--profile", "budget=250000", path).splitlines()
            assert len(lines) == 2 and lines[-1].startswith("(proof proved "), (key, lines)
            cut = "(at (segment 0 2))" if kind == "vec" else "(at (cut 0 1))"
            place = "(at)" if name == "root" else cut
            assert place in lines[0], (key, lines)
            rigid = program + inner + ")" + rule
            for tag, text, expect in (("replay", declarations, "checked"), ("rigid", rigid, "invalid-witness")):
                path = write_goal(work, f"{key}-{tag}", text, goal, lines[0])
                status = run(binary, "--lang", "tcalc", "--profile", "budget=250000", path)
                assert status.startswith(f"(proof {expect} "), (key, tag, status)

        if kind == "bag":
            # The inner D can take the shared unit, one element, or the
            # two remaining elements. Single selections keep their own
            # addresses when the other choices become available.
            rule = '(rewrite "Pick" (at "T" ("C" ("D" $x) ("B")) ~> ("X")))'
            declarations = program + inner + ' flatten (unit ("E")))\n' + rule
            path = write_goal(work, "nested-group", declarations, f'(derivations "T" {start})')
            *proofs, status = run(binary, "--lang", "tcalc", path).splitlines()
            assert status.startswith("(derivations complete ") and len(proofs) == 4, (proofs, status)
            assert any("(cut 1 2) (choose 1 1)" in p for p in proofs), proofs
            assert any("(cut 0 1) (choose 0 1)" in p for p in proofs), proofs
            targets = set()
            for i, row in enumerate(proofs):
                assert row.startswith("(edge ") and row.endswith(")"), row
                claim = row[len("(edge "):-1]
                targets.add(claim.split(" ~> ")[1].split(" (witness ")[0])
                path = write_goal(work, f"nested-group-{i}", declarations, f"(check-proof {claim})")
                assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
            assert targets == {'("X")', '("C" ("A") ("X"))', '("C" ("K") ("X"))',
                               '("C" ("A") ("K") ("X"))'}, targets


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
    collection_fillings(binary, work)
    scoped_fillings(binary, work)
    retained_member_addresses(binary, work)
    nested_carriers(binary, work)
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

    # Ordinary outcome search and a request for a proof start from the
    # same typed operand, including a redex above the outer constructor.
    machine = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "F" "T")
(result-sort "V" "U")
(congruence "F" 0 "T")
(rewrite "Next" (at "T" ("A") ~> ("B")))
(context "F" 0)
"""
    for i, (start, answer) in enumerate((
        ('(@apply (x. x) ("A"))', '("B")'),
        ('(@apply (x. ("F" x)) ("A"))', '("F" ("B"))'),
        ('("F" (@apply (x. x) ("A")))', '("F" ("B"))'),
        ('(@apply (x. ("A")) ("F" ("V")))', None),
    )):
        path = write_goal(work, f"initial-application-{i}", machine, start)
        lines = run(binary, "--lang", "tcalc", path).splitlines()
        values = [line for line in lines if line.startswith("(outcome ")]
        assert values == ([] if answer is None else [f"(outcome {answer})"]), lines
        assert ("(finished true)" in lines[-1]) == (answer is not None), lines

    generative = ('(result-sort Z Value)\n(result-sort Box Value)\n(result-sort Wrap Value)\n'
                  '(congruence Box 0 Value)\n(congruence Wrap 0 Value)\n'
                  '(equation Add (at Value (Z) = (Wrap $extra)))')
    statement = '(prove Value (Box (Z)) = (Box (Wrap (Wrap (Z)))))'
    path = write_goal(work, "generative", generative, statement)
    result = run(binary, "--lang", "tcalc", path).splitlines()
    assert result[-1].startswith("(proof proved ") and '(forward "Add" (at 0)' in result[0], result

    # The target can supply the extra parameter directly. Hide it under
    # a different head to exercise the search from the opposite side.
    hidden = generative + ('\n(result-sort Hide Value)\n'
                           '(equation Reveal (at Value (Hide) = (Wrap (Wrap (Z)))))')
    indirect = '(prove Value (Box (Z)) = (Box (Hide)))'
    path = write_goal(work, "hidden", hidden, indirect)
    back = run(binary, "--lang", "tcalc", path).splitlines()
    assert back[-1].startswith("(proof proved ") and "(symmetry " in back[0], back
    path = write_goal(work, "hidden-replay", hidden, indirect, back[0])
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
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
