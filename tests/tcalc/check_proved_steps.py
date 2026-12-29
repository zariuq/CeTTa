#!/usr/bin/env python3
"""Discover typed step trees, then check intact and altered evidence."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from check_scoped_hypotheses import ask
from check_transform_steps import alpha
from transform_program import ROOT, check_program, trees

PAGE = Path(__file__).with_name("compatible_observations.module").resolve()


def display(value):
    return "(" + " ".join(map(display, value)) + ")" if isinstance(value, list) else value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def shortest(code, request):
        p = subprocess.run([runner, "shortest=answer,budget=150000", "/dev/stdin"],
                           text=True, capture_output=True, timeout=15, input=code + "\n" + request)
        assert not p.returncode and not p.stderr, (p.returncode, p.stderr)
        _, row, log = trees(p.stdout)
        assert row[0] == "selected" and row[1][0] == "answer" and log[0] == "explored", row
        return row[1][1]

    def compile_page(theory, source, compatible=False, dialect="petta", page=PAGE, literal=False):
        entry = f'(internal presentation "{theory}")' if literal else json.dumps(theory)
        target = work / f"{theory}-{dialect}{'-literal' if literal else ''}.tcalc"
        target.unlink(missing_ok=True)
        claim = f"(derivations {json.dumps(source)})"
        if compatible:
            claim = f"(compatible {claim})"
        script = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(case (gslt:compile-claim {json.dumps(str(page))} {entry} LNil {claim})
    (((Compiled $rules $n $text) (fs:write {json.dumps(str(target))} $text)) ($other $other)))'''
        p = subprocess.run([binary, "--lang", dialect, "--profile", "extended", "-e", script],
                           capture_output=True, text=True, timeout=40, cwd=ROOT)
        assert p.returncode == 0 and not p.stderr and target.is_file(), (p.stderr, p.stdout)
        program, request = target.read_text().rstrip().rsplit("\n", 1)
        check_program(program, page, theory)
        assert request.startswith("(record-step ")
        return program, request

    def replay(code, edge, ok=True):
        got = ask(runner, code, f"(read-step {display(edge)})")
        assert got == (["checked"] if ok else []), (edge, got)

    def discover(theory, source, results, compatible=False, sort='"T"'):
        code, request = compile_page(theory, source, compatible)
        edges = ask(runner, code, request)
        assert sorted(alpha(e[5]) for e in edges) == sorted(alpha(trees(v)[0]) for v in results), edges
        for edge in edges:
            assert edge[:3] == ["edge", "compatible" if compatible else "ordinary", sort]
            assert edge[4] == sort and len(edge) == 7
            replay(code, edge)
            for position, replacement in [(3, ['"B"']), (4, '"WrongSort"'), (5, ['"A"'] if edge[5] != ['"A"'] else ['"B"']),
                                          (6, ['"proof:Proof_rule_Known"'])]:
                bad = deepcopy(edge)
                bad[position] = replacement
                assert edge != bad
                replay(code, bad, False)
            if compatible:
                replay(code, [edge[0], "ordinary", *edge[2:]], False)
        return code, edges

    discover("Proofs", '"Gate"("B"())', [])
    discover("Proofs", '"Gate"("A"())', ['("A")'])
    code, [under] = discover("Proofs", '"Lam"(^x."Gate"("Again"(x)))', ['("Lam" (y. ("Again" y)))'])
    # One binder for x and one for the local proof of given(x).
    root, (binder, (guard, (rule, value, (h, (check, given))))) = under[6]
    assert (root, guard, rule, check) == ('"proof:Proof_edge_step_Under"', '"proof:Proof_edge_step_Pass"',
                                          '"proof:Proof_rule_Local"', '"proof:Proof_rule_Check"')
    assert binder == value + "." and h == given + "."
    forged = deepcopy(under)
    forged[6][1][1][1][2][1][1] = ['"proof:Proof_rule_Known"']
    replay(code, forged, False)
    other, req = compile_page("Proofs", '"Lam"(^x."Gate"("Again"(x)))', dialect="he")
    [copy] = ask(runner, other, req)
    assert alpha(copy) == alpha(under)
    replay(other, under)
    replay(other, forged, False)
    discover("Proofs", '"Box"("Gate"("Again"("A"())))', ['("Box" ("Again" ("A")))'])
    discover("Main", '"Box"("A"())', [])
    discover("Main", '"Box"("A"())', ['("Box" ("B"))'], True)
    discover("Main", '"Focus"("A"())', ['("C")', '("Focus" ("B"))'], True)
    discover("Main", '"Focus"("C"())', [], True)
    discover("Main", '"Lam"(^x."A"())', ['("Lam" (x. ("B")))'], True)
    discover("Main", '"Values"(["C","A"])', ['("Values" ("C") ("B"))'], True, '"Tape"')
    code, [observed] = discover("Observed", '"Run"("A")', ['("B")'])
    assert observed[6][2][1] == ['"proof:Proof_edge_step_Act"']
    failed_test = deepcopy(observed)
    failed_test[6][1][2] = ['"B"']
    replay(code, failed_test, False)
    discover("Observed", '"Run"("B")', [])
    # The same change can be observed through a field of an indexed
    # object. The index occurs in both tags and in the captured fields.
    value = '"Cons"("Nat"(),"Zero"(),"Zero"(),"Nil"("Nat"()))'
    for literal in (True, False):
        code, req = compile_page("Families", value, page=PAGE.with_name("indexed_formation.module"),
                                 literal=literal)
        if literal:
            # At the unconverted redex, exhaust all the immediate firings.
            [edge] = ask(runner, code, req.replace("record-step ordinary", "record-step redex"))
        else:
            # Each crossing of Alias and its inverse gives another proof.
            # Select and replay a witness without asserting exhaustion.
            edge = shortest(code, req)
        assert edge[2] == edge[4] == trees('("Vector" ("Nat") ("Succ" ("Zero")))')[0]
        assert edge[5] == trees('("Cons" ("Nat") ("Zero") ("Succ" ("Zero")) ("Nil" ("Nat")))')[0]
        replay(code, edge)
        bad = deepcopy(edge)
        bad[2] = bad[4] = trees('("Vector" ("Nat") ("Succ" ("Succ" ("Zero"))))')[0]
        replay(code, bad, False)

    # The choice of internal relation is shared by ordinary execution
    # and recording. The same proof is invalid under a literal reading.
    calls = PAGE.with_name("internal_conversion.module")
    code, req = compile_page("Calls", '"Ask"()', page=calls)
    edge = shortest(code, req)
    assert edge[5] == ['"Done"'] and 'forward_Alias' in display(edge)
    replay(code, edge)
    raw, raw_req = compile_page("Calls", '"Ask"()', page=calls, literal=True)
    assert not ask(runner, raw, raw_req)
    replay(raw, edge, False)
    code, req = compile_page("Open", '"Cold"()', page=PAGE.with_name("conditional_conversion.module"))
    edge = shortest(code, req)
    assert edge[5] == ['"Done"'] and 'forward_Activate' in display(edge)
    replay(code, edge)
    # A recursive permit needs its own conversion witness.
    bad = trees(display(edge).replace("proof:Proof_rule_Key", "proof:Proof_rule_Again"))[0]
    assert bad != edge
    replay(code, bad, False)
    previous = edge[6][1]
    nested = deepcopy(edge)
    nested[6][1][1][1] = ['"proof:Proof_rule_Again"', previous]
    replay(code, nested)
    nested[6][1][1][1][1][1][0] = '"proof:Proof_edge_reverse_Activate"'
    replay(code, nested, False)

    code, req = compile_page("FullLambda", '"Lam"(^v."App"("Lam"(^x.x),v))',
                             page=PAGE.parent / "modules/gslt/FullLambda.module")
    [edge] = ask(runner, code, req)
    assert alpha(edge[5]) == alpha(trees('("Lam" (u. u))')[0])
    replay(code, edge)

    code, req = compile_page("FreshnessPremises", '"CheckAll"(a,{"Var"(b),"Var"(c)})',
                             page=PAGE.with_name("freshness_premises.module"))
    [edge] = ask(runner, code, req)
    replay(code, edge)
    # Change both the recorded assignment and its source consistently.
    # The only reason to reject the changed edge is the test on members.
    forged = trees(display(edge).replace('"b"', '"a"'))[0]
    assert forged[3] != edge[3] and forged[6] != edge[6]
    replay(code, forged, False)
    a = '((Free "Name") "a")'
    assert not ask(runner, code, f'(record-step ordinary "Term" {display(forged[3])})')
    [empty] = ask(runner, code, f'(record-step ordinary "Term" ("CheckAll" {a} ("Bag")))')
    replay(code, empty)

    def deep(value):
        body = f'("Pair" {a} ("Var" {value}))'
        for binder in ("z", "y", "x"):
            body = f'("Lam" ({binder}. {body}))'
        return body

    for leaf in ["x", "y", "z", '((Free "Name") "b")']:
        [nested] = ask(runner, code, f'(record-step ordinary "Term" {deep(leaf)})')
        replay(code, nested)
        if leaf.startswith("("):
            replay(code, trees(display(nested).replace('"b"', '"a"'))[0], False)
    assert not ask(runner, code, f'(record-step ordinary "Term" {deep(a)})')
    for leaf in ("x", "y"):
        bag = f'("Bag" ("Var" {leaf}) ("Var" ((Free "Name") "b")))'
        subject = f'("Lam" (x. ("Lam" (y. ("CheckAll" {a} {bag})))))'
        [selected] = ask(runner, code, f'(record-step ordinary "Term" {subject})')
        replay(code, selected)
        replay(code, trees(display(selected).replace('"b"', '"a"'))[0], False)
        forbidden = subject.replace('"b"', '"a"')
        assert not ask(runner, code, f'(record-step ordinary "Term" {forbidden})')

    code, req = compile_page("Selection", '"Permit"(a,b)', page=PAGE.with_name("reply_matching.module"))
    choices = ask(runner, code, '(record-step ordinary "Term" ("Choose"))')
    assert sorted(e[5] for e in choices) == trees('("A") ("B")')
    for selected in choices:
        replay(code, selected)
    [eligible] = ask(runner, code, '(record-step ordinary "Term" ("Eligible"))')
    assert eligible[5] == ['"B"']
    replay(code, eligible)
    changed = deepcopy(eligible)
    changed[6][1] = trees('((HashBag "Term") ("B"))')[0]
    assert eligible != changed
    replay(code, changed, False)

    def licensed(value):
        return code + f'\n(row "allowed" (sorts "Term") (e. (tuple ("{value}"))))'

    assert not ask(runner, code, req)
    for present, absent in (("A", "B"), ("B", "A")):
        [selected] = ask(runner, licensed(present), req)
        assert selected[5] == trees(f'("Result" ("{present}"))')[0]
        replay(licensed(present), selected)
        replay(licensed(absent), selected, False)
        replay(code, selected, False)
    print("Both readers recorded and checked typed higher-order step evidence and rejected altered trees")


if __name__ == "__main__":
    main()
