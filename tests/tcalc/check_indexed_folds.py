#!/usr/bin/env python3
"""Compile the original indexed folds in their authored interpretation."""

import argparse
from itertools import permutations
import json
from pathlib import Path

from check_contextual_gslt import run
from check_declared_equations import write_goal
from guest_derivations import forms


def term(head, *fields):
    return "(" + " ".join((json.dumps(head), *fields)) + ")"


def check_methods(binary, work, fixtures, opening, imports, notation, vector):
    """The branch consumes length, children and results in that order."""
    def method(t, head):
        names = []
        for _ in range(3):
            binder, t = t
            assert binder.endswith("."), binder
            names.append(binder[:-1])
        assert t == ("@apply", head, *names), (t, names)

    def verify(text):
        clauses = {r[1]: r[2] for r in forms(text) if r[0] in ("equation", "rewrite")}
        _, _, left, _, right = clauses['"FoldBranch"']
        assert left[2] == "$S" and right[:4] == ("@apply", "$B", "$arity", "$children"), (left, right)
        method(left[3], "$B")
        method(right[4][3], "$B")
        _, _, before, _, after = clauses['"AllFoldBody"']
        method(before[3], "$node")
        child, fold = after[4]
        assert fold[2] == "$leaf" and fold[4] + "." == child, after
        method(fold[3], "$node")

    verify(vector)
    source = (fixtures / "indexed_folds.module").read_text()
    program = work / "explicit-method.tcalc"
    library = f'(LCons {json.dumps(str(fixtures))} {imports})'
    code = [opening]
    for i, args in enumerate(permutations(("n", "children", "results"))):
        path = work / f"traversal-{i}.module"
        branch = "^[n,children,results].?node[" + ",".join(args) + "]"
        path.write_text(source.replace("(Fold P leaf node child)", f"(Fold P leaf {branch} child)"))
        code.append(f'''!(case (gslt:compile-transform-using-notation {json.dumps(str(path))} "VectorTree" {library} {notation})
   (((Compiled $rules $frames $text)
     (let $saved (fs:write {json.dumps(str(program))} $text) (accepted {i})))
    ($refusal $refusal)))''')
    driver = work / "method-orders.metta"
    driver.write_text("\n".join(code) + "\n")
    _, accepted, *rejected = run(binary, driver).splitlines()
    assert accepted == "(accepted 0)" and len(rejected) == 5, (accepted, rejected)
    assert all(r == '(gslt:invalid "the sorts in this equation do not fit, or a name in it has none" "AllFoldBody")'
               for r in rejected), rejected
    verify(program.read_text())


def check_map_notation(binary, work, library, fixture, imports, application, delay, programs):
    # The stage, the two sides of the interpretation, and the standalone
    # compiler must use exactly the same declared notation.
    driver = work / "maps-with-notation.metta"
    module = json.dumps(str(library.with_name("tcalc_gslt_stage_search.metta")))
    commands = [f'!(import! &self {module})']
    for name in programs:
        notation = delay if name == "Notation" else application
        entry = f'(using "{name}" {notation})'
        commands.append(f'''!(let* (($entry {entry})
                 ((Ok (StageProgram $_ $_ $p)) (gslt:compile-probe-stage (stage {fixture} $entry) {imports}))
                 ((TheoryMapWitnesses (MapSource $_ $first $_ $_ $_) $last $_ $_)
                  (gslt:check-transform-map ({fixture} $entry) ({fixture} $entry) {imports}
                     (interpret (sorts) (operators) (judgments)) "budget=26000")))
            (same "{name}" (== $p $first) (== $first $last)
              (fs:write {json.dumps(str(work / (name + "-stage.tcalc")))} $p)))''')
    commands.append(f'''!(gslt:compile-probe-stage
       (stage {fixture} (using "Notation" ((definition "Delay" ("t") "^x.missing")))) {imports})''')
    driver.write_text("\n".join(commands) + "\n")
    loaded, *matches, changed = run(binary, driver).splitlines()
    assert loaded == "true" and len(matches) == len(programs)
    for (name, original), answer in zip(programs.items(), matches, strict=True):
        assert answer.startswith(f'(same "{name}" true true '), answer
        assert original.read_bytes() == (work / (name + "-stage.tcalc")).read_bytes(), name
    assert changed.startswith('(gslt:invalid "a notation name needs a formal"'), changed
    print("Three indexed stages and both sides of their maps match standalone compilation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("gslt_source", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    source = options.gslt_source.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    fixtures = Path(__file__).parent.resolve()
    library = fixtures.parents[1] / "lib/tcalc_gslt_transform.metta"
    fixture = json.dumps(str(fixtures / "indexed_folds.module"))
    imports = f'(LCons {json.dumps(str(source / "module"))} (LCons {json.dumps(str(source / "examples"))} LNil))'
    application = ('((definition "Apply" ("f" "x") "?f[x]") '
                   '(definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))')
    delay = '((definition "Delay" ("t") "^x.t"))'
    driver = work / "compile-folds.metta"
    programs = {name: work / f"{name}.tcalc" for name in ("Search", "VectorTree", "Notation")}
    code = [f'!(import! &self {json.dumps(str(library))})']
    for name, output in programs.items():
        notation = delay if name == "Notation" else application
        code.append(f'''!(case (gslt:compile-transform-using-notation {fixture} "{name}" {imports} {notation})
   (((Compiled $rules $frames $text)
     (let $saved (fs:write {json.dumps(str(output))} $text) (compiled "{name}" $rules $frames)))
    ($refusal $refusal)))''')
    code.extend((
        f'!(gslt:compile-transform-using-notation {fixture} "Notation" {imports} '
        '((definition "Delay" ("t") "^x.missing")))',
        f'!(gslt:compile-transform-using-notation {fixture} "Notation" {imports} '
        '((definition "Hold" ("t") "t")))',
        f'!(gslt:compile-transform-using-notation {fixture} "WrongIndex" {imports} {application})',
        f'!(gslt:compile-transform {json.dumps(str(fixtures / "indexed_traversal.module"))} "Independent" LNil)',
    ))
    driver.write_text("\n".join(code) + "\n")
    observed = run(binary, driver).splitlines()
    assert observed[1:4] == ['(compiled "Search" 4 2)', '(compiled "VectorTree" 4 2)',
                              '(compiled "Notation" 1 0)'], observed
    assert observed[4].startswith('(gslt:invalid "a notation name needs a formal"'), observed
    assert observed[5].startswith('(gslt:invalid "notation cannot replace a declared head"'), observed
    assert observed[6].startswith('(gslt:invalid ') and '"WrongAllFoldBody"' in observed[6], observed
    assert observed[7].startswith('(gslt:invalid "a join of declarations that collide"'), observed

    check_map_notation(binary, work, library, fixture, imports, application, delay, programs)
    search, vector, syntax = (programs[name].read_text() for name in programs)
    check_methods(binary, work, fixtures, code[0], imports, application, vector)
    for program in (search, vector):
        assert program.count('(rewrite "Fold') == 2, program
        assert '("Apply"' not in program and '("Apply3"' not in program, program

    def observe(name, program, claim, witness=None):
        path = write_goal(work, name, program, claim, witness)
        return run(binary, "--lang", "tcalc", path).splitlines()

    def prove(name, program, sort, left, relation, right, cited):
        claim = f'(prove {sort} {left} {relation} {right})'
        witness, result = observe(name, program, claim)
        assert result.startswith('(proof proved ') and cited in witness, (name, witness, result)
        assert observe(f"{name}-replay", program, claim, witness)[0].startswith('(proof checked '), name
        return witness

    answer, yes, no = term("Answer"), term("Yes"), term("No")
    leaf = '(x. x)'
    list_sort = term("List", answer)
    node = f'((Free (Arrow {list_sort} {answer})) "node")'
    leaf_value = term("solved", answer, yes)
    search_tree = term("SearchTree", answer)
    opaque = f'((Free {search_tree}) "opaque")'
    tail = term("lcons", search_tree, opaque, term("lnil", search_tree))
    children = term("lcons", search_tree, leaf_value, tail)
    folded = term("Fold", answer, answer, leaf, node, term("branch", answer, children))
    mapped = term("MapFold", answer, answer, leaf, node, children)
    step = prove("search-branch", search, '"Answer"', folded, "~>", f'(@apply {node} {mapped})',
                 '(rewrite "FoldBranch" (at)')
    assert step.count('(rewrite ') == 1, step
    # A function value can be open. Demanding an abstraction here loses this step.
    slot = '("Fold" $A $B $leaf $node ("branch"'
    assert search.count(slot) == 1, search
    expanded = search.replace(slot, '("Fold" $A $B $leaf (z. (@apply $node z)) ("branch"')
    claim = f'(prove "Answer" {folded} ~> (@apply {node} {mapped}))'
    assert observe("search-expanded-slot", expanded, claim)[-1].startswith('(proof refused ')
    constant_node = f'(xs. {no})'
    ignored = term("Fold", answer, answer, leaf, constant_node, term("branch", answer, children))
    prove("search-ignores-opaque-child", search, '"Answer"', ignored, "~>", no, '"FoldBranch"')
    mapper = f'(child. {term("Fold", answer, answer, leaf, node, "child")})'
    map_list = term("MapList", search_tree, answer, mapper, children)
    prove("search-traversal-equation", search, list_sort, mapped, "=", map_list, '"MapFoldBody"')
    tail_map = term("MapList", search_tree, answer, mapper, tail)
    first = term("Fold", answer, answer, leaf, node, leaf_value)
    cons = term("lcons", answer, first, tail_map)
    prove("search-map-cons", search, list_sort, map_list, "~>", cons, '"MapListCons"')
    prove("search-leaf-in-list", search, list_sort, cons, "~>", term("lcons", answer, yes, tail_map),
          '"FoldSolved" (at 1)')

    zero, tree = term("Zero"), term("VectorTree")
    one = term("Succ", zero)
    vector_sort = term("Vector", one, answer)
    method_type = f'(Pi ("Nat") (n. (Arrow ("Vector" n {tree}) (Arrow ("Vector" n {answer}) {answer}))))'
    method = f'((Free {method_type}) "node")'
    vector_node = f'(i. (cs. (rs. (@apply {method} i cs rs))))'
    solved = term("solved", yes)
    small_children = term("vcons", zero, tree, solved, term("vnil", tree))
    folded = term("Fold", answer, leaf, vector_node, term("branch", one, small_children))
    lifted = term("AllFold", answer, leaf, vector_node, one, small_children)
    target = f'(@apply {method} {one} {small_children} {lifted})'
    prove("vector-branch", vector, '"Answer"', folded, "~>", target, '"FoldBranch"')
    vector_mapper = f'(child. {term("Fold", answer, leaf, vector_node, "child")})'
    map_vector = term("MapVector", one, tree, answer, vector_mapper, small_children)
    prove("vector-traversal-equation", vector, vector_sort, lifted, "=", map_vector, '"AllFoldBody"')
    remaining = term("MapVector", zero, tree, answer, vector_mapper, term("vnil", tree))
    child_fold = term("Fold", answer, leaf, vector_node, solved)
    first = term("vcons", zero, answer, child_fold, remaining)
    prove("vector-map-cons", vector, vector_sort, map_vector, "~>", first, '"MapVectorCons"')
    prove("vector-leaf-in-vector", vector, vector_sort, first, "~>", term("vcons", zero, answer, yes, remaining),
          '"FoldSolved" (at 2)')
    wrong = term("Fold", answer, leaf, vector_node, term("branch", zero, small_children))
    assert observe("vector-wrong-length", vector, f'(prove "Answer" {wrong} ~> {target})')[-1].startswith('(proof refused ')

    prove("notation-keeps-outer-binder", syntax, '"Answer"', term("Start"), "~>",
          term("Hold", '(x. (y. x))'), '"KeepOuter"')
    captured = f'(prove "Answer" {term("Start")} ~> {term("Hold", "(x. (y. y))")})'
    assert observe("notation-would-capture", syntax, captured)[-1].startswith('(proof refused ')
    print("Authored folds, deferred traversal, dependent applications and notation hygiene passed.")


if __name__ == "__main__":
    main()
