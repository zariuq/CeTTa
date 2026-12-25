#!/usr/bin/env python3
"""Exercise distinct source and target sorts on the direct authored step."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


GOALS = (
    Goal("heads", "Coins", "~>", '"Toss"', '"H"', 0, ("TossH",), sort="Coin", target_sort="Side"),
    Goal("tails", "Coins", "~>", '"Toss"', '"T"', 0, ("TossT",), sort="Coin", target_sort="Side"),
    Goal("reveal", "Coins", "~>", '"Show"("H")', '"H"', 0, ("Reveal",), sort="Coin", target_sort="Side"),
    Goal("convert", "EndpointSorts", "~>", '"Nickname"', '"HeadsAlias"', 2,
         ("SameCoin", "TossH", "SameSide"), sort="Coin", target_sort="Side"),
    Goal("call", "EndpointSorts", "~>", '"Read"("Toss")', '"Reply"("T")', 2,
         ("ReadSide", "TossT"), sort="Request"),
)
KEEP = Goal("keep", "DeepKeep", "~>", '#{"Box"("A"),"Outside"}',
            '#{"Box"("A"),"Box"("B"),"Outside"}', 0, ("Change",), sort="Item")
NESTED = Goal("nested-keep", "DeepKeep", "~>", '#{"Box"(#{"Box"("A"),"Outside"}),"Outside"}',
              '#{"Box"(#{"Box"("A"),"Outside"}),"Box"(#{"Box"("A"),"Box"("B"),"Outside"}),"Outside"}',
              0, ("Change",), sort="Item")
BAG = Goal("bag", "DeepKeep", "~>", '{"Box"("A"),"Outside"}',
           '{"Box"("A"),"Box"("B"),"Outside"}', 0, (), sort="Item")
CUTS = (
    Goal("bag-cut", "DeepKeep", "~>", '{"A","A","B","Outside"}', '{"A","Finish","Outside"}',
         0, ("JoinBag",), sort="Item"),
    Goal("set-cut", "DeepKeep", "~>", '#{"A","B","Outside"}', '#{"A","Finish","Outside"}',
         0, ("JoinSet",), sort="Item"),
    Goal("vector-cut", "DeepKeep", "~>", '["Outside","A","B","Last"]', '["Outside","Finish","Last"]',
         0, ("JoinVector",), sort="Item"),
    Goal("scoped-cut", "DeepKeep", "~>", '"Under"(^x."Under"(^y.{"A","Tag"(x),"Tag"(y)}))',
         '"Under"(^x."Under"(^y.{"Finish","Tag"(y)}))', 0, ("CollectTag",), sort="Item"),
)


def sort_spellings(binary, work):
    """Sort constructors have two spellings. Indices remain object terms."""
    def query(name, declarations, goal, succeeds):
        path = write_goal(work, name, declarations, goal)
        lines = run(binary, "--lang", "tcalc", path).splitlines()
        if not succeeds:
            assert len(lines) == 1 and lines[0].startswith("(proof refused "), (name, lines)
            return
        assert len(lines) == 2 and lines[1].startswith("(proof proved "), (name, lines)
        proof = write_goal(work, name + "-proof", declarations, goal, lines[0])
        assert run(binary, "--lang", "tcalc", proof).startswith("(proof checked "), name

    for name, written, asked, same in [
        ("type", '"T"', '("T")', True),
        ("collection", '(HashSet "T")', '(HashSet ("T"))', True),
        ("nested", '(HashSet (Vec "T"))', '(HashSet (Vec ("T")))', True),
        ("index", '("At" ("Z"))', '("At" "Z")', False),
        ("changed", '("At" ("Z"))', '("At" ("Y"))', False),
    ]:
        for i, (src, dst) in enumerate(((written, asked), (asked, written))):
            for decl, op in (("equation", "="), ("rewrite", "~>")):
                rules = f'''(step one)
(native-binder lam)
(result-sort "a" {src})
(result-sort "b" {src})
({decl} "go" (at {src} ("a") {op} ("b")))
(object-signature)'''
                query(f"sort-{name}-{i}-{decl}", rules, f'(prove {dst} ("a") {op} ("b"))', same)
                if not same:
                    query(f"sort-{name}-{i}-{decl}-control", rules, f'(prove {src} ("a") {op} ("b"))', True)

    rules = '''(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "c" "T")
(result-sort "wrap" "T")
(congruence "wrap" 0 ("T"))
(context "wrap" 0)
(equation "law" (at (sorts "T" ("T")) ("a") = ("b")))
(rewrite "go" (at "T" ("b") ~> ("c")))
(object-signature)'''
    query("sort-sides", rules, '(prove "T" ("a") = ("b"))', True)
    query("sort-inside", rules, '(prove ("T") ("wrap" ("b")) ~> ("wrap" ("c")))', True)
    query("sort-through", rules, '(prove (sorts ("T") "T") ("a") ~>* ("c"))', True)
    functions = '''(step one)
(native-binder lam)
(telescope "N" (result "Type"))
(telescope "Z" (result "N"))
(telescope "At" (Pi "N" (n. (result "Type"))))
(telescope "Mark" (Pi "N" (n. (result ("At" n)))))
(rewrite "read" (at (sorts (Pi ("N") (n. ("At" n))) "N") (x. ("Mark" x)) ~> ("Z")))
(object-signature)'''
    query("sort-function", functions, '(prove (sorts (Pi "N" (x. ("At" x))) ("N")) (y. ("Mark" y)) ~> ("Z"))', True)

    facts = '''(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "bag" "Members")
(collection "bag" bag (rest (HashBag "T")) (sort "Members"))
(rewrite "go" (at (sorts "Members" "T") ("bag" (@rest $xs)) ~> ("b")
  (when (each (HashBag ("T")) $xs (z. (relation "ok" (sorts ("T")) z))))))
(object-signature)
(relation-table "ok" (sorts "T") (tuple ("a")))'''
    goal = '(prove (sorts "Members" "T") ("bag" ("a")) ~> ("b"))'
    query("sort-relation", facts, goal, True)
    proof = (work / "sort-relation-proof.tcalc").read_text().splitlines()[-1]
    plain, applied = '(fact "ok" (sorts "T")', '(fact "ok" (sorts ("T"))'
    assert plain in proof or applied in proof, proof
    alternate = proof.replace(applied, plain) if applied in proof else proof.replace(plain, applied)
    wrong = alternate.replace(applied, plain).replace(plain, '(fact "ok" (sorts "Members")')
    for name, actual, verdict in [("alias", alternate, "checked"), ("other", wrong, "invalid-witness")]:
        case = write_goal(work, "sort-fact-" + name, facts, actual)
        assert run(binary, "--lang", "tcalc", case).startswith(f"(proof {verdict} "), actual
    query("sort-absent", facts, goal.replace('("a")', '("b")'), False)

    names = '''(step one)
(native-binder lam)
(result-sort "hold" "State")
(congruence "hold" 0 (Vec "T"))
(rewrite "carry" (at "State" ("hold" $x) ~> ("hold" $x)))
(object-signature)'''
    query("sort-free", names, '(prove "State" ("hold" ((Free (Vec ("T"))) "x")) ~> ("hold" ((Free (Vec "T")) "x")))', True)
    query("sort-other-free", names, '(prove "State" ("hold" ((Free (Vec "T")) "x")) ~> ("hold" ((Free (Vec ("T"))) "y")))', False)


def open_sorts(binary, work):
    """A rule can learn its guard's sort only after matching an argument."""
    prefix = '''(step one)
(native-binder lam)
(result-sort "a" "P")
(result-sort "b" "P")
(result-sort "T" "Kind")
(result-sort "argument" "P")
(congruence "argument" 0 "Kind")
'''
    goal = '(prove "P" ("argument" ("T")) ~> ("b"))'
    for name, guard in [
        ("inhabited", '(inhabited SORT)'),
        ("fresh-literal", '(fresh SORT (literal-name "z") ((Free "T") "z"))'),
        ("fresh", '(fresh SORT ((Free "T") "z") ((Free "T") "z"))'),
    ]:
        for i, (src, dst) in enumerate([('"T"', '("T")'), ('("T")', '"T"'), ('$type', '"T"')]):
            pattern = guard.replace("SORT", src)
            if src == '$type':
                pattern = pattern.replace('(Free "T")', '(Free $type)')
            rule = f'(rewrite "go" (at "P" ("argument" $type) ~> ("b") (when {pattern})))'
            declarations = prefix + rule + '\n(object-signature)'
            def under(sort, q):
                return f'(under (premises {guard.replace("SORT", sort)}) {q})'
            def ask(tag, sort, q):
                path = write_goal(work, f"guard-{name}-{i}-{tag}", declarations, under(sort, q))
                return run(binary, "--lang", "tcalc", path).splitlines()
            witness, result = ask("query", dst, goal)
            assert result.startswith("(conditional-proof proved ") and '(hypothesis 1)' in witness, (name, witness)
            proved = f"{goal[:-1]} {witness})"
            assert ask("check", dst, proved)[0].startswith("(conditional-proof checked "), name
            assert ask("wrong", '"S"', proved)[0].startswith("(conditional-proof invalid-witness "), name

        # The sort can be the one of the place, too. A text is a term of both sorts.
        pattern = guard.replace('"T"', "$type").replace("SORT", "$type")
        texts = f'''(step one)
(native-binder lam)
(object-signature (String "T") (String "S"))
(result-sort "T" "Kind") (result-sort "S" "Kind")
(rewrite "go" (at $type "z" ~> "w" (when {pattern})))
'''
        place = '(prove "T" "z" ~> "w")'

        def at_place(tag, sort, q):
            premise = guard.replace('"T"', sort).replace("SORT", sort)
            path = write_goal(work, f"place-{name}-{tag}", texts, f"(under (premises {premise}) {q})")
            return run(binary, "--lang", "tcalc", path).splitlines()

        witness, result = at_place("query", '"T"', place)
        assert result.startswith("(conditional-proof proved ") and "(hypothesis 1)" in witness, (name, witness)
        proved = f"{place[:-1]} {witness})"
        assert at_place("check", '"T"', proved)[0].startswith("(conditional-proof checked "), name
        assert at_place("wrong", '"S"', proved)[0].startswith("(conditional-proof invalid-witness "), name

    types = prefix + '''(telescope "hold" (Pi "Kind" (s. (Pi s (x. (result "P"))))))
(telescope "push" (Pi "Kind" (s. (Pi (Vec s) (x. (result "P"))))))
'''
    for name, tag, datum in [("hold", '((Free SORT) "z")', '((Free "T") "z")'),
                             ("push", '((Vec SORT))', '((Vec "T"))')]:
        plain, typed = '("argument" $type)', f'("{name}" $type {tag.replace("SORT", "$type")})'
        source, target = '("argument" ("T"))', f'("{name}" ("T") {datum})'
        for i, (x, y, a, b) in enumerate([(plain, typed, source, target), (typed, plain, target, source)]):
            declarations = types + f'(rewrite "go" (at "P" {x} ~> {y}))\n(object-signature)'
            question = f'(prove "P" {a} ~> {b})'
            path = write_goal(work, f"parametric-{name}-{i}", declarations, question)
            witness, result = run(binary, "--lang", "tcalc", path).splitlines()
            assert result.startswith("(proof proved "), result
            proof = write_goal(work, f"parametric-{name}-{i}-checked", declarations, question, witness)
            assert run(binary, "--lang", "tcalc", proof).startswith("(proof checked "), proof

    for name, first, same, other in [
        ("constructor", '(telescope "f" (Pi "P" (x. (result ("Index" x)))))',
         '(telescope "f" (Pi ("P") (y. (result ("Index" y)))))',
         '(telescope "f" (Pi ("P") (y. (result ("Index" ("a"))))))'),
        ("table", '(relation-table "r" (sorts "P" "P") (tuple ("a") ("b")))',
         '(relation-table "r" (sorts ("P") "P") (tuple ("a") ("b")))',
         '(relation-table "r" (sorts ("P") "P") (tuple ("b") ("a")))'),
        ("project", '(relation-step "r" (sorts "P" "P") (from "P" 0) (to "P" 1))',
         '(relation-step "r" (sorts ("P") "P") (from ("P") 0) (to "P" 1))',
         '(relation-step "r" (sorts ("P") "P") (from ("P") 1) (to "P" 0))'),
    ]:
        def install(tag, declaration):
            path = write_goal(work, f"declare-{name}-{tag}", prefix + first, declaration)
            return subprocess.run([binary, "--lang", "tcalc", path], capture_output=True, text=True)
        accepted, rejected = install("same", same), install("other", other)
        assert not accepted.returncode, (name, accepted.stderr)
        assert rejected.returncode and "conflicting" in rejected.stderr, (name, rejected.stderr)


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
    sort_spellings(binary, work)
    open_sorts(binary, work)
    lib = Path(__file__).resolve().parents[2] / "lib"
    extension = Path(__file__).with_name("endpoint_sorts.module").resolve(strict=True)
    retention = Path(__file__).with_name("deep_keep.module").resolve(strict=True)
    entries = {"EndpointSorts": extension, "DeepKeep": retention}
    goals = (*GOALS, KEEP, NESTED, BAG, *CUTS)
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in goals}
    driver = work / "lower-coins.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    commands = [lower_goal(goal, modules, paths[goal.name], module_path=entries.get(goal.module),
                           theory="Cuts" if goal in CUTS else "") for goal in goals]
    driver.write_text("\n".join(imports + commands) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in goals
    ], output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    witnesses = {}
    for goal in GOALS:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == (3 if goal.module == "Coins" else 4)
        assert "(sorts \"Coin\" \"Side\")" in declarations, declarations
        result = observe(paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        offset = 0
        for label in goal.labels:
            offset = result[0].index(f'"{label}" (at', offset) + len(label)
        replay = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert observe(replay).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    coins, _, _ = witnesses["heads"]
    # One sort-specific request would miss the other branch. Observe
    # both kinds of result and replay the recorded claims independently.
    mixed = coins + '\n(rewrite "Again" (at "Coin" ("Toss") ~> ("Toss")))'
    steps = observe(write_goal(work, "outgoing", mixed, '(outgoing "Coin" ("Toss"))')).splitlines()
    assert len(steps) == 4 and steps[-1].startswith("(outgoing complete "), steps
    expected_edges = {('"Coin"', 'Toss'), ('(sorts "Coin" "Side")', 'H'), ('(sorts "Coin" "Side")', 'T')}
    for i, edge in enumerate(steps[:-1]):
        assert edge.startswith('(edge (prove ') and edge.endswith(')'), edge
        claim = edge[6:-1]
        [chosen] = [e for e in expected_edges if claim.startswith(f'(prove {e[0]} ("Toss") ~> ("{e[1]}") ')]
        expected_edges.remove(chosen)
        replay = write_goal(work, f"outgoing-{i}", mixed, f"(check-proof {claim})")
        assert observe(replay).startswith("(proof checked "), claim
    [only] = observe(write_goal(work, "same-sort", coins, '(successors "Coin" ("Toss"))')).splitlines()
    assert only.startswith("(successors complete "), only
    outcomes = observe(write_goal(work, "both", coins, '("Toss")')).splitlines()
    assert {line for line in outcomes if line.startswith("(outcome ")} == {'(outcome ("H"))', '(outcome ("T"))'}
    assert "(finished true)" in outcomes[-1], outcomes
    observed = observe(write_goal(work, "both-witnessed", coins, '(successors (sorts "Coin" "Side") ("Toss"))')).splitlines()
    assert len(observed) == 3 and observed[-1].startswith("(successors complete "), observed
    for side in ("H", "T"):
        prefix = f'(successor ("{side}") '
        [answer] = [line for line in observed[:-1] if line.startswith(prefix)]
        witness = answer.removeprefix(prefix).removesuffix(")")
        replay = write_goal(work, f"observed-{side}", coins, f'(prove (sorts "Coin" "Side") ("Toss") ~> ("{side}"))', witness)
        assert observe(replay).startswith("(proof checked ")
    for name, goal in (
        ("wrong-source", '(prove (sorts "Coin" "Side") ("H") ~> ("H"))'),
        ("wrong-payload", '(prove (sorts "Coin" "Nat") ("Show" ("Z")) ~> ("Z"))'),
        ("wrong-target-sort", '(prove (sorts "Coin" "Nat") ("Toss") ~> ("Z"))'),
        ("wrong-side", '(prove (sorts "Coin" "Side") ("Show" ("H")) ~> ("T"))'),
    ):
        assert observe(write_goal(work, name, coins, goal)).startswith("(proof refused "), name
    malformed = observe(write_goal(work, "invalid-state", coins, '("Show" ("Z"))')).splitlines()
    assert not any(line.startswith("(outcome ") for line in malformed) and "(finished false)" in malformed[-1]
    unequal = write_goal(work, "heterogeneous-equation", coins, '(prove (sorts "Coin" "Side") ("Toss") = ("H"))')
    declined = subprocess.run([binary, "--lang", "tcalc", unequal], text=True, capture_output=True)
    assert declined.returncode != 0 and "an equality has one sort for both endpoints" in declined.stderr

    conversion, _, _ = witnesses["convert"]
    listing = write_goal(work, "reachable", conversion, '(reachable "Coin" ("Toss"))')
    *reached, completion = observe(listing).splitlines()
    assert completion.startswith("(reachable complete "), completion
    expected = {"Toss": "Coin", "Nickname": "Coin", "H": "Side", "T": "Side", "HeadsAlias": "Side"}
    for line in reached:
        assert line.startswith("(reached (prove ") and line.endswith(")"), line
        claim = line.removeprefix("(reached ")[:-1]
        result = re.search(r'~>\* \("([^"]+)"\)', claim)
        assert result, line
        name = result.group(1)
        sort = expected.pop(name)
        annotation = '"Coin"' if sort == "Coin" else '(sorts "Coin" "Side")'
        assert claim.startswith(f'(prove {annotation} ("Toss") ~>* '), claim
        check = write_goal(work, f"reach-{name}", conversion, f"(check-proof {claim})")
        assert observe(check).startswith("(proof checked "), claim
    assert not expected, expected
    partial = run(binary, "--lang", "tcalc", "--profile", "budget=10", listing).splitlines()
    assert partial[0] == '(reached (prove "Coin" ("Toss") ~>* ("Toss") (witness)))', partial
    assert partial[-1].startswith("(reachable unfinished "), partial
    unformed = write_goal(work, "bad-reachable", conversion, '(reachable "Side" ("Toss"))')
    assert observe(unformed).startswith("(reachable refused ")
    annotated = write_goal(work, "pair-reachable", conversion, '(reachable (sorts "Coin" "Side") ("Toss"))')
    declined = subprocess.run([binary, "--lang", "tcalc", annotated], text=True, capture_output=True)
    assert declined.returncode != 0 and "starting sort only" in declined.stderr

    calls, statement, receipt = witnesses["call"]
    assert '(step (sorts "Coin" "Side")' in receipt, receipt
    forged = write_goal(work, "wrong-premise-sort", calls, statement,
                        receipt.replace('(step (sorts "Coin" "Side")', '(step (sorts "Coin" "Nat")'))
    assert observe(forged).startswith("(proof invalid-witness ")
    box = observe(write_goal(work, "no-sort-change-under-box", calls, '("Box" ("Toss"))')).splitlines()
    assert {line for line in box if line.startswith("(outcome ")} == {'(outcome ("Box" ("Nickname")))'}, box
    assert "(finished true)" in box[-1], box

    declarations, claim = paths[KEEP.name].read_text().rstrip().rsplit("\n", 1)
    retained = observe(paths[KEEP.name]).splitlines()
    assert len(retained) == 2 and retained[-1].startswith("(proof proved "), retained
    witness = retained[0]
    assert re.search(r'\(rewrite "Change" \(at \(keep \d+\) 0\)', witness), witness
    replay = write_goal(work, "keep-replay", declarations, claim, witness)
    assert observe(replay).startswith("(proof checked ")
    consumption = write_goal(work, "wrong-consumption", declarations, claim, re.sub(r"\(keep (\d+)\)", r"\1", witness))
    assert observe(consumption).startswith("(proof invalid-witness ")
    assert observe(paths[BAG.name]).startswith("(proof refused ")
    declarations, claim = paths[BAG.name].read_text().rstrip().rsplit("\n", 1)
    forged = write_goal(work, "bag-keep", declarations, claim, witness.replace('"Store"', '"Tape"'))
    assert observe(forged).startswith("(proof invalid-witness ")
    declarations, claim = paths[NESTED.name].read_text().rstrip().rsplit("\n", 1)
    nested = observe(paths[NESTED.name]).splitlines()
    assert len(nested) == 2 and nested[-1].startswith("(proof proved "), nested
    assert re.search(r'\(rewrite "Change" \(at \(keep \d+\) 0 \(keep \d+\) 0\)', nested[0]), nested
    replay = write_goal(work, "nested-keep-replay", declarations, claim, nested[0])
    assert observe(replay).startswith("(proof checked ")

    selectors = (
        (r'\(cut ([01]) 2\)', r'(cut 0 1)'),
        (r'\(cut \(keep 0\) 1\)', r'(cut 0 1)'),
        (r'\(segment 1 2\)', r'(segment 0 2)'),
        (r'\(cut \d+ \d+\)', r'(cut 0 0)'),
    )
    for goal, (pattern, wrong) in zip(CUTS, selectors):
        declarations, claim = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        result = observe(paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert f'"{goal.labels[0]}" (at' in result[0] and re.search(pattern, result[0]), result[0]
        replay = write_goal(work, f"{goal.name}-replay", declarations, claim, result[0])
        assert observe(replay).startswith("(proof checked "), (goal.name, result[0])
        forged = write_goal(work, f"{goal.name}-wrong", declarations, claim, re.sub(pattern, wrong, result[0]))
        assert observe(forged).startswith("(proof invalid-witness "), (goal.name, result[0])
        omitted = write_goal(work, f"{goal.name}-omitted", declarations, claim, re.sub(" " + pattern, "", result[0]))
        assert observe(omitted).startswith("(proof invalid-witness "), (goal.name, result[0])
        if goal.name == "bag-cut":
            alternative = re.sub(pattern, lambda match: f"(cut {1 - int(match[1])} 2)", result[0])
            another = write_goal(work, "bag-other-occurrence", declarations, claim, alternative)
            assert observe(another).startswith("(proof checked "), alternative
        if goal.name == "vector-cut":
            # The prefix argument of VecMember absorbs any number of
            # members in the free monoid. Removing that argument means
            # that a segment must start at zero, even during replay.
            slot = '(context "Sequence" 1)'
            assert slot in declarations
            head = declarations.replace(slot, '(context "Sequence" 0)')
            absent = write_goal(work, "vector-prefix-only", head, claim)
            assert observe(absent).startswith("(proof refused ")
            rejected = write_goal(work, "vector-prefix-replay", head, claim, result[0])
            assert observe(rejected).startswith("(proof invalid-witness ")
            at_start = claim.replace('("Outside") ', '')
            longer = claim.replace('("Outside") ', '("Outside") ("Outside") ')
            nonempty = declarations.replace(' (unit ("EmptyVector"))', '')
            for name, rules, goal_text, offset in (
                ("prefix-cut", head, at_start, 0),
                ("empty-prefix", declarations, at_start, 0),
                ("two-prefix", declarations, longer, 2),
                ("no-unit-two-prefix", nonempty, longer, 2),
            ):
                proof, status = observe(write_goal(work, name, rules, goal_text)).splitlines()
                assert status.startswith("(proof proved ") and f"(segment {offset} 2)" in proof, proof
                assert observe(write_goal(work, name + "-replay", rules, goal_text, proof)).startswith("(proof checked ")
            assert observe(write_goal(work, "no-unit-empty", nonempty, at_start)).startswith("(proof refused ")
        if goal.name == "scoped-cut":
            padding = "\n".join(f'(result-sort "unused-{i}" "Item")' for i in range(256))
            extended = write_goal(work, "scoped-cut-with-padding", padding + "\n" + declarations, claim, result[0])
            assert observe(extended).startswith("(proof checked "), result[0]

    print("Different endpoint sorts survive source formation, contextual calls and native replay.")
    print("Retained set members, bag subcollections and vector segments replay at their exact places.")


if __name__ == "__main__":
    main()
