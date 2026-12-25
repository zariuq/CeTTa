#!/usr/bin/env python3
"""Check authored typed judgments that use declared equations and rewrites."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def check_conversion_frontiers(binary):
    """Equality can collapse a set. A path can cite the same edge backwards."""
    from guest_derivations import execute

    base = '''(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "U" "T")
(congruence "U" 0 "T")
(result-sort "C" "T")
(collection "C" set (rest (HashSet "T")) (sort "T"))
(equation Identify (at "T" ("A") = ("B")))
'''
    flat = base.replace('(sort "T"))', '(sort "T") flatten)')
    growing = '(equation Expand (at "T" ("U" $x) = ("A") (when (step "T" $x ("A")))))\n'
    typed = '''(mode ok (in $v) (sorts "T"))
(rewrite Conditional (at "T" ("U" $x) ~> ("A") (when (relation "ok" (sorts "T") $x))))
'''
    step = base + growing + '''(mode ok (in $v) (sorts "T"))
(infer Known --- (ok ("A")))
(rewrite All (at "T" ("U" ("C" (@rest $xs))) ~> ("A") (when (each (HashSet "T") $xs (x. (relation "ok" (sorts "T") x))))))
(rewrite Change (at "T" ("B") ~> ("A")))
(rewrite Replace (at "T" ("C" ("B") (@rest $r)) ~> ("C" ("A") (@rest $r))))
'''

    def check(program, question):
        for limit in (15000, 60000):
            proof, verdict = execute(binary, program, question, limit)
            assert verdict.startswith("(proof proved "), (question, verdict)
            claim = question[:-1] + " " + proof + ")"
            [checked] = execute(binary, program, f"(check-proof {claim})", limit)
            assert checked.startswith("(proof checked "), claim

    for program in (flat, flat + growing, flat + growing + typed):
        for op in ("=", "~>*"):
            check(program, f'(prove "T" ("A") {op} ("C" ("A") ("B")))')
            check(program, f'(prove "T" ("C" ("A") ("B")) {op} ("A"))')
    # Bare symbols in singleton applications must survive the judgment
    # table and the separate replay of a computed proof.
    symbols = (flat + growing + typed).replace('"A"', 'A').replace('"B"', 'B')
    check(symbols, '(prove "T" (A) ~>* ("C" (A) (B)))')
    # A conversion which forgets its argument cannot reconstruct it
    # by matching. The destination itself supplies that argument.
    erasing = base + '''(result-sort "D" "T")
(equation Forget (at "T" ("U" $x) = ("D")))
(rewrite Reduce (at "T" ("B") ~> ("D")))
'''
    for op in ("=", "~>*"):
        check(erasing, f'(prove "T" ("D") {op} ("U" ("A")))')
    for op in ("~>", "~>*"):
        check(erasing, f'(prove "T" ("A") {op} ("U" ("B")))')
    # The premise reads constants by judgment syntax, while the
    # enclosing step retains the argument shape of the rewrite.
    by_symbol = step.replace('"A"', 'A').replace('"B"', 'B')
    check(by_symbol, '(prove "T" ("U" ("C" (A) (B))) ~> (A))')
    # Pure conversions use zero rewrites. A directed step cannot be reversed.
    for program, query in ((flat, '(prove "T" ("A") ~> ("C" ("A") ("B")))'),
                           (flat + '(rewrite Direct (at "T" ("U" ("A")) ~> ("A")))', '(prove "T" ("A") ~>* ("U" ("A")))')):
        [refused] = execute(binary, program, query, 15000)
        assert refused.startswith("(proof refused "), refused
    for op in ("~>", "~>*"):
        check(step, f'(prove "T" ("U" ("C" ("A") ("B"))) {op} ("A"))')
    *answers, status = execute(binary, step, '(successors "T" ("U" ("C" ("A") ("B"))))', 60000)
    assert status.startswith("(successors unfinished "), status
    assert any(line.startswith('(successor ("A") ') for line in answers), answers

    # A collapsing equation can hide an intermediate set. The caller
    # supplies neither the set nor its position in these four queries.
    intermediate = flat + '''(result-sort "Start" "T")
(result-sort "End" "T")
(rewrite Begin (at "T" ("Start") ~> ("A")))
(rewrite Finish (at "T" ("C" ("A") ("B")) ~> ("End")))
(result-sort "Q" "Box")
(congruence "Q" 0 "T")
(result-sort "Out" "Box")
(rewrite Exit (at "Box" ("Q" ("C" ("A") ("B"))) ~> ("Out")))
(result-sort "L" "Box")
(congruence "L" 0 (Arrow "T" "T") (body "T"))
(rewrite Under (at "Box" ("L" (x. ("C" ("A") ("B")))) ~> ("Out")))
'''
    for goal in ('(prove "T" ("A") ~> ("End"))', '(prove "T" ("Start") ~>* ("End"))',
                 '(prove "Box" ("Q" ("A")) ~> ("Out"))', '(prove "Box" ("L" (y. ("A"))) ~> ("Out"))'):
        proof, verdict = execute(binary, intermediate, goal, 30000)
        assert verdict.startswith("(proof proved ") and '(keep 0)' in proof, (goal, proof, verdict)
        claim = f"{goal[:-1]} {proof})"
        [checked] = execute(binary, intermediate, f"(check-proof {claim})", 30000)
        assert checked.startswith("(proof checked "), claim
        changed = claim.replace("(keep 0)", "0")
        [invalid] = execute(binary, intermediate, f"(check-proof {changed})", 30000)
        assert invalid.startswith("(proof invalid-witness "), changed
    for op, source, expected in (("reachable", "Start", '"End"'), ("outgoing", "A", '"End"'),
                                 ("outgoing", "Start", '"C" ("A") ("B")')):
        *claims, status = execute(binary, intermediate, f'({op} "T" ("{source}"))', 30000)
        assert status.startswith(f"({op} complete "), status
        assert any(f' ({expected}) (witness ' in claim for claim in claims), claims
        for line in claims:
            proof = line.split(" ", 1)[1][:-1]
            [checked] = execute(binary, intermediate, f"(check-proof {proof})", 30000)
            assert checked.startswith("(proof checked "), proof


def check_collection_conditions(binary, work, library):
    """The same closed premise is usable in a judgment, step or conversion."""
    from guest_derivations import execute

    source = Path(__file__).with_name("collection_conditions.module").resolve()
    driver = work / "collection-conditions.metta"
    base, extended = (work / f"Collection{entry}.tcalc" for entry in ("Rules", "Open"))
    driver.write_text("\n".join([f'!(import! &self {json.dumps(str(library))})',
                                 compile_theory(source, "Rules", base),
                                 compile_theory(source, "Open", extended), ""]))
    trace = run(binary, driver)
    assert trace.count("(compiled ") == 2, trace
    rules, opened = base.read_text(), extended.read_text()
    budget = 30000

    def witness(program, question):
        [short] = execute(binary, program, question, 2)
        assert short.startswith("(proof unfinished "), short
        for limit in (5000, budget):
            proof, verdict = execute(binary, program, question, limit)
            assert verdict.startswith("(proof proved ") and '(judgment 1)' in proof, (question, proof, verdict)
            claim = f"{question[:-1]} {proof})"
            [checked] = execute(binary, program, f"(check-proof {claim})", budget)
            assert checked.startswith("(proof checked "), claim

    for program in (rules, opened):
        for op in ("Take", "Flip", "Insert", "Cons"):
            witness(program, f'(prove "T" ("{op}" ("A")) ~> ("Done"))')
        witness(program, '(prove "T" ("Start") ~> ("Done"))')
    for op, arg in (("Take", "B"), ("Flip", "B"), ("Insert", "B"), ("Snoc", "A")):
        [denied] = execute(binary, rules, f'(prove "T" ("{op}" ("{arg}")) ~> ("Done"))', budget)
        assert denied.startswith("(proof refused "), (op, denied)

    # Reading Alias(x) = Done backwards leaves x open. Its unbounded
    # search must yield to any ready witness, in either direction.
    witness(opened, '(prove "T" ("Alias" ("A")) = ("Done"))')
    witness(opened, '(prove "T" ("Done") = ("Alias" ("A")))')
    witness(opened, '(prove "T" ("Flip" ("A")) ~>* ("Done"))')

    # Start has an existential input inside the cited judgment. Listing
    # its successors has to discover the very same call as a fixed goal.
    # A list that ends before the budget has to be the whole one.
    for request in ("outgoing", "derivations"):
        for program, targets in ((rules, {'("Done")'}), (opened, {'("Done")', '("Alias" ("A"))'})):
            previous = set()
            for limit in (18000, budget):
                *edges, end = execute(binary, program, f'({request} "T" ("Start"))', limit)
                complete = end.startswith(f"({request} complete ")
                assert complete or end.startswith(f"({request} unfinished "), end
                assert not complete or len(edges) == len(targets), (end, edges)
                assert previous <= set(edges) and len(edges) == len(set(edges)), edges
                previous = set(edges)
                for edge in edges:
                    claim = edge.removeprefix("(edge ")[:-1]
                    [checked] = execute(binary, program, f"(check-proof {claim})", budget)
                    assert checked.startswith("(proof checked "), claim
            assert len(previous) == len(targets), previous
            for target in targets:
                assert any(f' ~> {target} (derivation ' in edge for edge in previous), (target, previous)


def check_conditional_closure(binary, work, library):
    """The equation cannot supply the permit needed for its own proof."""
    from guest_derivations import execute

    source = Path(__file__).with_name("conditional_conversion.module").resolve()
    driver = work / "conditional-conversion.metta"
    driver.write_text("\n".join([f'!(import! &self {json.dumps(str(library))})', *(
        compile_theory(source, entry, work / f"{entry}.tcalc") for entry in ("Cycle", "Open")
    ), ""]))
    assert run(binary, driver).splitlines() == ['true', '(compiled "Cycle" 2 0)', '(compiled "Open" 3 0)']
    closed, opened = ((work / f"{entry}.tcalc").read_text() for entry in ("Cycle", "Open"))
    budget = 30000
    for op, end in (("=", "Ready"), ("~>", "Done"), ("~>*", "Done")):
        question = f'(prove "T" ("Cold") {op} ("{end}"))'
        [denied] = execute(binary, closed, question, budget)
        assert denied.startswith("(proof refused "), denied
        proof, result = execute(binary, opened, question, budget)
        assert result.startswith("(proof proved ") and '(judgment 1)' in proof, (proof, result)
        claim = f"{question[:-1]} {proof})"
        assert execute(binary, opened, claim, budget)[-1].startswith("(proof checked ")
        assert execute(binary, closed, claim, budget)[-1].startswith("(proof invalid-witness ")

    # One result and infinitely many finite derivations. More work must
    # produce further checked proofs. The earlier finite trees persist.
    observed = set()
    for allowance in (3000, 17000):
        *edges, end = execute(binary, opened, '(derivations "T" ("Cold"))', allowance)
        assert end.startswith("(derivations unfinished "), end
        assert observed < set(edges) and len(set(edges)) == len(edges), edges
        observed.update(edges)
        for edge in edges:
            statement = edge.removeprefix("(edge ")[:-1]
            [status] = execute(binary, opened, f"(check-proof {statement})", budget)
            assert status.startswith("(proof checked "), (statement, status)
    [one, finish] = execute(binary, opened, '(outgoing "T" ("Cold"))', budget)
    assert ' ~> ("Done") ' in one and finish.startswith("(outgoing complete "), (one, finish)


def check_indexed_members(binary, work, examples):
    """Combine dependency, local hypotheses and independent choices on one carrier."""
    from guest_derivations import compile_source, execute, forms
    from itertools import product

    program = compile_source(binary, examples / "IndexedMembers.module", work)
    budget = 250000

    def request(text, limit=budget):
        return execute(binary, program, text, limit)

    def verify(goal, proof):
        claim = f"{goal[:-1]} {proof})"
        for read in (claim, f"(check-proof {claim})", f"(read-proof {claim})"):
            assert request(read)[-1].startswith("(proof checked "), read
        assert request(f"(read-judgment {proof} (conclusion {goal}))")[-1].startswith("(judgment-proof checked ")
        wrong = claim.replace('("Done")', '("C")', 1)
        assert request(wrong)[-1].startswith("(proof invalid-witness "), wrong

    def choices(proof):
        [(kind, *nodes)] = forms(proof)
        assert kind == "derivation" and nodes[-1][0] == "computed"
        if len(nodes) == 1:
            return ()
        ports = nodes[-1][-1]
        assert ports[0] == "parents"
        selected = []
        for parent in ports[1:]:
            mark = nodes[int(parent) - 1]
            assert mark[0] == "inference" and mark[2] == "3"
            _, ticket, scope = mark[4]
            assert nodes[int(scope) - 1][0] == "assumption"
            selected.append(int(nodes[int(ticket) - 1][2]))
        return tuple(selected)

    for name, carrier, order in (("Collect", "Bunch", "AAB"), ("Distinguish", "Group", "AB"),
                                 ("Visit", "Sequence", "ABA")):
        for batch, members in (("", ""), ("A", "A"), ("ABA", order), ("AC", None)):
            cells = "".join(f' ("{x}")' for x in batch)
            goal = f'(prove "Answer" ("{name}" ("{carrier}"{cells})) ~> ("Done"))'
            assert request(goal, 3)[-1].startswith("(proof unfinished ")
            result = request(goal)
            all_proofs = request(f"(derive {goal} (proofs 6))")
            if members is None:
                assert result[-1].startswith("(proof refused "), result
                assert all_proofs[-1] == "(queried prove refused)", all_proofs
                continue
            assert result[-1].startswith("(proof proved "), result
            verify(goal, result[0])
            expected = set(product(*((0, 1) if p == "A" else (2,) for p in members)))
            trees = [line for line in all_proofs if line.startswith("(derivation ")]
            assert f"(proofs prove complete (rank 6) (count {len(expected)}))" in all_proofs, all_proofs
            assert choices(result[0]) in expected
            assert {choices(tree) for tree in trees} == expected
            for tree in trees:
                verify(goal, tree)
                if members:
                    changed = tree.replace('(judgment 1)', '(judgment 0)', 1)
                    assert request(f"(read-judgment {changed})") == ["(judgment-proof invalid)"]

    # Each endpoint is an independently replayable exact question.
    # Projection can identify its results without identifying its proofs.
    subject = '("Collect" ("Bunch" ("A") ("B") ("A")))'
    for compatible in (False, True):
        for command, count in (("successors", 1), ("outgoing", 1), ("derivations", 4), ("reachable", 2)):
            goal = f'({command} "Answer" {subject})'
            tag = f"compatible-{command}" if compatible else command
            if compatible:
                goal = f"(compatible {goal})"
            *items, end = request(goal)
            assert end.startswith(f"({tag} complete ") and len(items) == count, (goal, items, end)
            assert len(set(items)) == count, items
            assert request(goal, 3)[-1].startswith(f"({tag} unfinished ")
            for item in items:
                if command == "successors":
                    assert item.startswith('(compatible-successor ' if compatible else '(successor ')
                    tree = item[item.index("(derivation "):-1]
                    claim = f'(prove "Answer" {subject} ~> ("Done") {tree})'
                    if compatible:
                        claim = f"(compatible {claim})"
                else:
                    claim = item.split(" ", 1)[1][:-1]
                replay = request(f"(check-proof {claim})")
                prefix = "compatible-" if compatible else ""
                assert replay[-1].startswith(f"({prefix}proof checked "), (claim, replay)
                if compatible:
                    plain = claim.removeprefix("(compatible ")[:-1]
                    assert request(f"(check-proof {plain})")[-1].startswith("(proof invalid-witness "), plain
        for op in ("successors", "outgoing", "derivations"):
            absent = subject.replace('("B")', '("C")')
            goal = f'({op} "Answer" {absent})'
            if compatible:
                goal = f"(compatible {goal})"
            [end] = request(goal)
            assert " complete " in end, end


def check_reordered_calls(binary, work, library):
    """A set reorders the *uses*, while inference nodes keep their identities."""
    from guest_derivations import execute

    source = Path(__file__).with_name("guarded_transport.module").resolve()
    transport = library.with_name("tcalc_gslt_transport.metta")
    driver = work / "exchange.metta"
    include = f'!(import! &self {json.dumps(str(transport))})'
    driver.write_text("\n".join([include, *(
        compile_theory(source, entry, work / f"{entry}.tcalc") for entry in ("Source", "Target")
    ), ""]))
    assert run(binary, driver).splitlines() == ['true', '(compiled "Source" 6 0)', '(compiled "Target" 6 0)']
    before, after = ((work / f"{entry}.tcalc").read_text() for entry in ("Source", "Target"))
    budget = 500000
    for goal, uses in (("checked", 1), ("nested", 2)):
        def derive(program):
            trace = execute(binary, program, f"(derive {goal})", budget)
            assert trace[-1] == f"(queried {goal} answered)", trace
            [tree] = [line for line in trace if line.startswith("(derivation ")]
            return tree

        tree = derive(before)
        ordered = '("Items" ("A") ("B"))'
        swapped = tree.replace(ordered, '("Items" ("B") ("A"))')
        assert swapped != tree and execute(binary, before, f"(read-judgment {swapped})", budget)[0].startswith(
            "(judgment-proof checked ")
        for wrong in (
            swapped.replace("(parents" + " 1 2" * uses + ")", "(parents" + " 2 1" * uses + ")"),
            swapped.replace('("Items" ("B") ("A"))', '("Items" ("A") ("A"))'),
            swapped.replace(' ~> ', ' ~>* '),
        ):
            assert wrong != swapped and execute(binary, before, f"(read-judgment {wrong})", budget) == [
                "(judgment-proof invalid)"]
        independent = derive(after)
        # An unrelated inference on open sets must not move the positions
        # cited by a computation in its written representative.
        extended = after + '''
(mode inspect (in $v))
(infer Inspect --- (inspect ("Items" $x $y)))
'''
        also = derive(extended)
        assert '("Items" ("Z") ("B"))' in also, also
        assert execute(binary, extended, f"(read-judgment {also})", budget)[0].startswith("(judgment-proof checked ")
        original = "(parents" + " 1 2" * uses + ")"
        moved = "(parents" + " 2 1" * uses + ")"
        assert original in tree and original in independent, (tree, independent)
        assert independent.index('("B")') < independent.index('("Z")'), independent
        driver.write_text(f'''{include}
!(let $route (gslt:compile-transform-route {json.dumps(str(source))} "Source" "Exchange" LNil)
   (gslt:transport-transform-proof $route (parse {json.dumps(tree)}) "budget={budget}"))
''')
        image = tree.replace('("A")', '("Z")').replace(original, moved)
        assert run(binary, driver).splitlines() == ["true", f"(Transported {image})"]
        for wrong in (image.replace(moved, original), image.replace("(judgment 2)", "(judgment 1)")):
            assert execute(binary, after, f"(read-judgment {wrong})", budget) == ["(judgment-proof invalid)"]


def check_mapped_calls(binary, work, library):
    """Check arbitrary proof images as well as structural renaming."""
    from guest_derivations import execute

    source = Path(__file__).with_name("guarded_transport.module").resolve()
    maps = library.with_name("tcalc_gslt_theory_maps.metta")
    driver = work / "maps.metta"
    include = f'!(import! &self {json.dumps(str(maps))})'
    driver.write_text("\n".join([include, *(
        compile_theory(source, entry, work / f"{entry}.tcalc") for entry in ("Local", "Share")
    ), ""]))
    assert run(binary, driver).splitlines() == ['true', '(compiled "Local" 3 0)', '(compiled "Share" 4 0)']
    location = json.dumps(str(source))
    budget = 500000

    def carry(before, after, spec, goal, conclusion):
        program = (work / f"{before}.tcalc").read_text()
        target = (work / f"{after}.tcalc").read_text()
        trace = execute(binary, program, f"(derive {goal})", budget)
        [proof] = [line for line in trace if line.startswith("(derivation ")]
        driver.write_text(f'''{include}
!(let $map (gslt:check-transform-map ({location} "{before}") ({location} "{after}") LNil
             (interpret (sorts) {spec}) "budget={budget}")
   (gslt:transport-theory-proof $map (parse {json.dumps(proof)}) "budget={budget}"))
''')
        [_, result] = run(binary, driver).splitlines()
        assert result.startswith("(Transported (derivation "), result
        image = result.removeprefix("(Transported ")[:-1]

        def replay(tree):
            return execute(binary, target, f"(read-judgment {tree} (conclusion ({conclusion})))", budget)

        assert replay(image)[-1].startswith("(judgment-proof checked "), image
        return image, replay

    replacement = json.dumps('"Z"()')
    swapped, check = carry("Source", "Target", f'(operators ("A" {replacement})) (judgments)', "nested", "nested")
    assert "(parents 2 1 2 1)" in swapped, swapped
    assert check(swapped.replace("(parents 2 1 2 1)", "(parents 1 2 1 2)")) == ["(judgment-proof invalid)"]

    # A conditional step needs the actual assumption at the use site.
    # The target uses the resulting derivation twice and shares the body.
    opened, check = carry("Local", "Share", '(operators) (judgments ("scoped" "shared"))', "scoped", "shared")
    assert opened.count("(computed ") == 1 and "(parents 3 3)" in opened, opened
    assert opened.count("(assumption ") == 1 and "(parents 2)" in opened, opened
    for changed in (opened.replace("(parents 2)", "(parents 1)"), opened.replace("(parents 3 3)", "(parents 3)"),
                    opened.replace('(binding @0 "Term")', "")):
        assert check(changed) == ["(judgment-proof invalid)"], changed


def check_nested_calls(binary, work, library, examples):
    """Use a derivation both as a path condition and as an equation condition."""
    from guest_derivations import execute

    original = examples / "IndexedRoutes.module"
    later = work / "Later.module"
    # Change every kind of index used by the receipt, as well as the
    # input constructor. All original rules must still be traceable.
    later.write_text(original.read_text().replace("  theory Main()", r"""  Theory Extra() {
    Types { Notice; }
    Terms { Seen . |- "seen" : Notice; }
    Judgments { localNotice(Notice); acknowledged(Notice); }
    Inferences {
      Acknowledge . x:Notice | with localNotice(x) in {localNotice(x)} |- acknowledged(x);
    }
  }
  Theory Later(base:Main) {
    (Extra() \/ base)
    Exports { Input => Request; Output => Reply; }
    Replacements { Begin => Start . n:Nat |- "start" n : Request; }
  }
  Theory Receiving() { Later(Main()) }
  theory Main()"""))
    driver = work / "compile-routes.metta"
    entries = [(examples / "BinderClash.module", "Test"), (original, "Main"),
               (later, "Receiving"), (original, "Bad")]
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(path, entry, work / f"{entry}.tcalc") for path, entry in entries), "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[:-1] == ["true", '(compiled "Test" 1 0)', '(compiled "Main" 6 0)',
                             '(compiled "Receiving" 7 0)'], compiled
    assert compiled[-1].startswith('(gslt:refused "a judgment argument has the wrong sort" '), compiled

    # A under the binder names its parameter. Outside, A names a constructor.
    clash = (work / "Test.tcalc").read_text()
    assert clash.count('("Abs" (A. A))') == 2, clash
    for op in ("~>", "="):
        for body, verdict in (("x", "proved"), ('("A")', "refused")):
            goal = f'(prove "Term" ("Abs" (x. {body})) {op} ("A"))'
            result = execute(binary, clash, goal, 100000)
            assert result[-1].startswith(f"(proof {verdict} "), (goal, result)

    budget = 1600000

    def derive(program, goal):
        trace = execute(binary, program, f"(derive {goal})", budget)
        assert trace[-1] == "(queried scoped answered)", trace
        [tree] = [line for line in trace if line.startswith("(derivation ")]
        read = execute(binary, program, f"(read-judgment {tree} (conclusion (scoped)))", budget)
        assert read == ["(judgment-proof checked (scoped arguments arguments))"], read
        return tree

    source = (work / "Main.tcalc").read_text()
    target = (work / "Receiving.tcalc").read_text()
    proof = derive(source, "scoped")
    assert proof == derive(source, "(scoped)")
    assert proof.count("(assumption ") == 1 and proof.count("(judgment 1)") == 2
    assert '(reverse "Represent"' in proof and '(parents 1 1)' in proof
    expected = derive(target, "scoped")
    assert '("Start" @0)' in expected and '(hypothesis 1 2 ' in expected, expected
    for old, new in (("(parents 1 1)", "(parents 1)"), ("(parents 1 1)", "(parents 1 1 1)"),
                     ("(parents 1 1)", "(parents 1 4)"), (" (parents 1 1)", ""),
                     ("(judgment 2)", "(judgment 1)"), (' (binding @0 "Nat")', "")):
        assert old in proof
        changed = proof.replace(old, new, 1)
        read = execute(binary, source, f"(read-judgment {changed})", budget)
        assert read == ["(judgment-proof invalid)"], (changed, read)

    route = work / "transport-routes.metta"
    transport = library.with_name("tcalc_gslt_transport.metta")
    route.write_text("\n".join([
        f'!(import! &self {json.dumps(str(transport))})',
        f'!(let $route (gslt:compile-transform-route {json.dumps(str(later))} "Main" "Later" LNil)',
        f'   (gslt:transport-transform-proof $route (parse {json.dumps(proof)}) "budget={budget}"))', "",
    ]))
    transported = run(binary, route).splitlines()
    assert transported == ["true", f"(Transported {expected})"], transported


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path, help="also read the dependent route and binder examples")
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]
    source = root / "tests/tcalc/logical_framework/dependent.module"
    library = root / "lib/tcalc_gslt_transform.metta"
    check_conditional_closure(binary, work, library)
    check_collection_conditions(binary, work, library)
    check_conversion_frontiers(binary)
    check_reordered_calls(binary, work, library)
    check_mapped_calls(binary, work, library)
    if options.gslt_source:
        examples = options.gslt_source.resolve(strict=True) / "examples"
        check_nested_calls(binary, work, library, examples)
        check_indexed_members(binary, work, examples)
    theories = ("ComputingLF", "ComputingRenamed")
    wrong = work / "wrong-computation-sort.module"
    wrong.write_text(source.read_text().replace("[Level, Expr] a ~> b", "[Level] a ~> b"))
    guarded = work / "guarded-computation.module"
    guarded.write_text(source.read_text().replace(
        'UnfoldAlias . n:Expr |-',
        'UnfoldAlias . n:Expr | scopedStep([],Expr,"Mark"(n),"AliasFamily"(n)) |-'))
    driver = work / "compile-computation.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(source, theory, work / f"{theory}.tcalc") for theory in theories),
        compile_theory(guarded, "ComputingLF", work / "guarded.tcalc"),
        compile_theory(wrong, "ComputingLF", work / "bad.tcalc"),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[1:-1] == [f'(compiled "{theory}" 23 0)' for theory in (*theories, "ComputingLF")], compiled
    assert compiled[-1].startswith('(gslt:refused "a judgment argument has the wrong sort" '), compiled
    program = (work / "ComputingLF.tcalc").read_text()
    assert len(re.findall(r"^\(infer ", program, re.MULTILINE)) == 21
    assert len(re.findall(r"^\(rewrite ", program, re.MULTILINE)) == 2
    assert len(re.findall(r"^\(equation ", program, re.MULTILINE)) == 1

    nat = '("Const" ("Nat"))'
    family = '("Const" ("Family"))'
    zero = '("Const" ("Zero"))'
    one = '("Const" ("One"))'
    member = '("Const" ("Member"))'
    before = f'("Pi" {nat} (a. ("AliasFamily" a)))'
    after = f'("Pi" {nat} (b. ("App" {family} b)))'
    different = f'("Pi" {nat} (b. ("App" {family} {one})))'
    opened = f'(query productConversion {before} {after})'
    marked = f'("Mark" {zero})'
    value = f'("App" {family} {zero})'
    ill = '("Sort" ("Type"))'
    verdicts, trace = query(binary, work, "conversion", program,
                            opened, f'(query productConversion {before} {different})',
                            f'(query typeViaConversion {member} ("AliasFamily" {zero}))',
                            f'(query typeViaConversion {member} ("AliasFamily" {one}))',
                            f'(query convertible {marked} {value})',
                            f'(query convertible ("AliasFamily" {ill}) ("App" {family} {ill}))',
                            f'(query convertible {value} {value})',
                            f'(query computes {marked} {value})', f'(query computes {value} {marked})',
                            f'(query readsPayload ("Payload" {zero}) {zero})',
                            f'(query readsPayload ("Payload" {zero}) {one})')
    assert verdicts == [
        '(queried productConversion answered)', '(queried productConversion refused)',
        '(queried typeViaConversion answered)', '(queried typeViaConversion refused)',
        '(queried convertible refused)', '(queried convertible refused)', '(queried convertible answered)',
        '(queried computes answered)', '(queried computes refused)',
        '(queried readsPayload answered)', '(queried readsPayload refused)',
    ], trace

    def claims_in(lines):
        return [match[1] for line in lines if (match := re.fullmatch(r"\(evidence \d+ prove \(parents\) \(proof (.+)\)\)", line))]

    def replay(name, presentation, claim, status="checked"):
        path = work / f"read-{name}.tcalc"
        path.write_text(presentation + f"\n(read-proof {claim})\n")
        result = run(binary, "--lang", "tcalc", path)
        assert result.splitlines()[-1].startswith(f"(proof {status} "), (name, result)

    claims = claims_in(trace)
    assert len(claims) == 5, claims
    assert claims[0].startswith('(scope (sorts "Expr") (lam (prove "Expr" '), claims[0]
    assert '(witness)' in claims[2]
    assert '(rewrite "Expose" (at)' in claims[3] and '(symmetry ' in claims[3]
    assert '(prove (sorts "Level" "Expr")' in claims[4]
    for i, claim in enumerate(claims):
        replay(str(i), program, claim)
    replay("missing-claim", program, "Missing", "invalid-witness")
    replay("short-claim", program, '(prove "Expr")', "invalid-witness")

    for name, old, new in (
        ("wrong-binder-sort", '(sorts "Expr")', '(sorts "Level")'),
        ("wrong-rule", '"UnfoldAlias"', '"Expose"'),
        ("wrong-endpoint", f'("App" {family} ^0) (witness', f'("App" {family} {one}) (witness'),
        ("wrong-relation", ' = ', ' ~> '),
    ):
        changed = claims[0].replace(old, new, 1)
        assert changed != claims[0]
        replay(name, program, changed, "invalid-witness")

    nested_before = f'("Pi" {nat} (a. ("Pi" {nat} (b. ("AliasFamily" a)))))'
    nested_after = f'("Pi" {nat} (a. ("Pi" {nat} (b. ("App" {family} a)))))'
    captured = f'("Pi" {nat} (a. ("Pi" {nat} (b. ("App" {family} b)))))'
    verdicts, trace = query(binary, work, "nested-computation", program,
                            f'(query productConversion {nested_before} {nested_after})',
                            f'(query productConversion {nested_before} {captured})')
    assert verdicts == ['(queried productConversion answered)', '(queried productConversion refused)'], trace
    nested_claim, = claims_in(trace)
    assert '(at 1 0)' in nested_claim and '^1' in nested_claim, nested_claim
    replay("nested", program, nested_claim)
    replay("nested-wrong-place", program, nested_claim.replace('(at 1 0)', '(at 0 1)'), "invalid-witness")

    renamed = (work / "ComputingRenamed.tcalc").read_text()
    verdicts, trace = query(binary, work, "renamed-computation", renamed, opened.replace('"Family"', '"Fibre"'))
    assert verdicts == ['(queried productConversion answered)'], trace
    renamed_claim, = claims_in(trace)
    assert renamed_claim.startswith('(scope (sorts "Term") (lam (prove "Term" '), renamed_claim
    replay("renamed", renamed, renamed_claim)

    guarded_program = (work / "guarded.tcalc").read_text()
    verdicts, trace = query(binary, work, "guarded-computation", guarded_program, opened)
    assert verdicts == ['(queried productConversion answered)'], trace
    guarded_claim, = claims_in(trace)
    assert '(premises (scope (sorts "Expr") (lam (step "Expr"' in guarded_claim, guarded_claim
    replay("guarded", guarded_program, guarded_claim)

    transport = work / "transport-computation.metta"
    routes = [f'!(import! &self {json.dumps(str(library.with_name("tcalc_gslt_transport.metta")))})']
    wrong_scope = claims[0].replace('(sorts "Expr")', '(sorts "Level")', 1)
    for path, claim in ((source, claims[0]), (guarded, guarded_claim), (source, wrong_scope)):
        file, evidence = map(json.dumps, (str(path), claim))
        routes.append(f'''!(let $route (gslt:compile-transform-route {file} "ComputingLF" "RenamedComputation" LNil)
          (gslt:transport-transform-proof $route (parse {evidence}) ""))''')
    transport.write_text("\n".join(routes) + "\n")
    transported = [line for line in run(binary, transport).splitlines() if line != "true"]
    assert len(transported) == 3, transported
    assert transported[0] == f"(Transported {renamed_claim})", transported
    assert transported[1].startswith('(Transported (scope (sorts "Term") (lam (prove "Term" '), transported
    assert '(premises (scope (sorts "Term") (lam (step "Term"' in transported[1], transported
    assert transported[2].startswith('(gslt:refused "the source proof does not replay" '), transported

    pending = run(binary, "--lang", "tcalc", "--profile", "budget=60", work / "guarded-computation-queries.tcalc")
    assert '(queried productConversion incomplete)' in pending, pending
    print("Authored judgments read typed equations and steps, with scoped witnesses that replay independently.")


if __name__ == "__main__":
    main()
