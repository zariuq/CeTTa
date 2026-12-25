#!/usr/bin/env python3
"""Infer dependent transition sorts from scoped bodies and transport their selected uses."""

import argparse
import json
from pathlib import Path

from check_ordered_schedules import (
    BUDGET, LIBRARY, MODULES, Request, Runner, alter, declaration, phase, plan, segments, sites,
)
from check_provider_images import LOAD, SUCC, ZERO
from guest_derivations import compile_theory, display, forms


STAGES = {"IndexedTransitions": ("Direct", "Reversed", "JudgmentFields")}
SINGLE = '(Pi "Nat" (z. ("TagValue" z)))'
DOUBLE = '(Pi "Nat" (a. (Pi "Nat" (b. ("IndexedPair" a b)))))'
OUTER = '(Pi "Nat" (a. (Arrow "Nat" ("OuterOnly" a))))'
GROUP = '(Pi "Nat" (n. (Arrow (Multi "Nat") ("OuterOnly" n))))'
CONSTANT = '(Arrow "Nat" ("OuterOnly" ("Zero")))'
MAP = ('(interpret (sorts) (operators) (judgments '
       '("bridge" "solved" (ports "port1" "port0")) '
       '("nested" "applied" (ports "port1" "port0"))))')


def issued(run, stage, provider, sort, left, right):
    statement = f"(prove {sort} {left} ~> {right})"
    proof, status = run.native(stage, provider, statement)
    assert status[:2] == ("proof", "proved"), (stage, statement, status)
    claim = statement[:-1] + " " + display(proof) + ")"
    run.replay(stage, provider, claim)
    return claim


def compare(run, label, sort, left, right, before, after, positions):
    given = issued(run, "Direct", before, sort, left, right)
    independent = issued(run, "Reversed", after, sort, left, right)
    request = Request("Direct", "Reversed", plan(MAP, phase(MAP)), given, before, after)
    result = run.send(label, request)
    assert sites(result[1]) == sites(result[1], 0) == positions
    [step] = segments(result)
    assert run.reading("Reversed", after, display(step)) == run.reading("Reversed", after, independent)
    run.accept(label + "-check", request, result)
    return request, result


def providers(run):
    for i, (src, dst, domain, left, right) in enumerate((
        ("bridge", "solved", SINGLE, ZERO, SUCC), ("nested", "applied", DOUBLE, SUCC, ZERO)
    )):
        before = f'(relation-step "{src}" (sorts {domain} "Nat") (from {domain} 0) (to "Nat" 1))'
        after = f'(relation-step "{dst}" (sorts "Nat" {domain}) (from {domain} 1) (to "Nat" 0))'
        req, sent = compare(run, src, '"Nat"', left, right, before, after, [3 + i, i])
        source, target = (item[1:-1] for item in (declaration("Direct", STAGES), declaration("Reversed", STAGES)))
        check = f'''!(let (Ok $source) (gslt:compile-probe-stage (stage {source} (relations {before})) LNil)
          (case (gslt:checked-arrow $source (stage {target} (relations {after})) {MAP} LNil "{BUDGET}")
            (((Ok $map $_)
              (gslt:provider-declarations (gslt:provider-image $map {before}) "{BUDGET}"))
             ($bad $bad))))'''
        _, projection = run.guest(src + "-declaration", LOAD, check)
        assert projection[0] == "Ok"
        expected = ("Ok", ("LCons", forms(after)[0], "LNil"))
        [same] = run.guest(src + "-alpha", f"!(gslt:alpha-eq {display(projection)} {display(expected)})")
        assert same == "true"
        if i == 1:
            raw = display(sent[2])
            assert '("IndexedPair" ^1 ^0)' in raw and '("Both" ^1 ^0)' in raw
            assert '(rewrite "UsePair"' in raw and '(rewrite "ReadPair"' in raw
            stale = alter(sent[2], '"ReadPair"', '"ReadGroup"')
            run.replay("Reversed", after, display(stale), expected="invalid-witness")
            run.refuse("wrong-read", req, "submitted path does not replay", (*sent[:2], stale))
            origin = alter(sent[1], '"ReadPair"', '"ReadGroup"')
            run.refuse("wrong-origin", req, "origins do not follow", ("Scheduled", origin, sent[2]))
            captured = alter(sent[2], '("Both" ^1 ^0)', '("Both" ^0 ^0)')
            run.replay("Reversed", after, display(captured), expected="invalid-witness")
            run.refuse("wrong-binder", req, "submitted path does not replay", (*sent[:2], captured))


def judgment_fields(run):
    # A declared pair of Pi fields licenses the abbreviation ^[p,q].
    # A variadic field in the same theory retains a genuine @bind.
    stage = "JudgmentFields"
    answer, proof, evidence, status = run.native(stage, "", '(derive nested (i. (j. ("Both" i j))))')
    assert status == ("queried", "nested", "answered") and evidence[2] == "Present"
    assert answer[2] == ("arguments", forms(ZERO)[0]) and '(lam (lam ("Both" ^1 ^0)))' in display(proof)
    [checked] = run.native(stage, "", f"(read-judgment {display(proof)})")
    assert checked[:2] == ("judgment-proof", "checked"), checked
    # Retaining a proof must reconstruct exactly the same declared inputs.
    module = json.dumps(str(MODULES / "IndexedTransitions.module"))
    read = f'''!(let* (((MapTheory $lang (gvalue $items $_ $_ $_ $_))
                    (gslt:map-theory {module} "JudgmentFields" LNil))
                 ($readings (gslt:read-judgment-ports LNil (gslt:items-of-kind judgment $items)))
                 ((LCons (dinference "Present" $ctx $_ $goal) LNil) (gslt:items-of-kind inference $items)))
        (retained:call (Ports $lang $readings $ctx LNil) $goal))'''
    [retained] = run.guest("retained", read)
    assert retained[0] == "some" and retained[1][0] == "0"
    [same] = run.guest("retained-check", f'!(gslt:alpha-eq {display(retained[1][1])} {display(proof[1][1][2])})')
    assert same == "true"

    # The outer block retains both members. Only the final unary field
    # opens as a single lambda. Selecting the second member must fail.
    table = ('(relation-table "grouped" (sorts (Arrow (Multi "Nat") (Arrow "Nat" "Nat")) "Nat") '
             '(tuple (@bind 2 (p. (q. (r. p)))) ("Zero")))')
    claim = issued(run, stage, table, '"Nat"', ZERO, SUCC)
    assert '(rewrite "Select"' in claim and '(@bind 2 (lam (lam (lam ^2))))' in claim
    run.replay(stage, table.replace("(r. p)", "(r. q)"), claim, expected="invalid-witness")

    # A single declaration also handles calls at other arities. Replaying a
    # fact checks the chosen member even with an equally wide rival present.
    def rows(*blocks):
        tuples = " ".join(f'(tuple {body} ("Zero"))' for body in blocks)
        return f'(relation-table "grouped" (sorts (Arrow (Multi "Nat") (Arrow "Nat" "Nat")) "Nat") {tuples})'

    one = "(@bind 1 (a. (r. a)))"
    three = "(@bind 3 (a. (b. (c. (r. a)))))"
    other = "(@bind 2 (a. (b. (r. b))))"
    chosen = "(@bind 2 (a. (b. (r. a))))"
    together = rows(one, three, other, chosen)
    run.replay(stage, together, claim)
    assert issued(run, stage, together, '"Nat"', ZERO, SUCC) == claim
    run.replay(stage, together, claim.replace("lam ^2", "lam ^1"), expected="invalid-witness")
    for missing in (rows(one), rows(three), rows(one, three, other)):
        run.replay(stage, missing, claim, expected="invalid-witness")
        [reply] = run.native(stage, missing, f'(prove "Nat" {ZERO} ~> {SUCC})')
        assert reply[:2] == ("proof", "refused"), reply

    controls = (("MixedFields", "WrongDomain"), ("ExtraField", "TooWide"), ("NestedInstead", "NotABlock"))
    calls = [compile_theory(MODULES / "IndexedTransitions.module", theory, run.work / (theory + ".tcalc"))
             for theory, _ in controls]
    for (_, label), refusal in zip(controls, run.guest("wrong-fields", *calls), strict=True):
        assert refusal[0] == "gslt:refused" and refusal[2] == json.dumps(label), refusal


def grouped(run):
    body = '(n. (@bind 2 (x. (y. ("Keep" n x)))))'
    req, sent = compare(run, "group", f'(sorts {GROUP} "Nat")', body, ZERO, "", "", [6])
    raw = display(sent[2])
    assert '(Pi "Nat" (lam (Arrow (Multi "Nat") ("OuterOnly" ^0))))' in raw
    assert '(lam (@bind 2 (lam (lam ("Keep" ^2 ^1)))))' in raw
    captured = alter(sent[2], '("Keep" ^2 ^1)', '("Keep" ^2 ^0)')
    run.replay("Reversed", "", display(captured), expected="invalid-witness")
    run.refuse("wrong-group", req, "submitted path does not replay", (*sent[:2], captured))

    # A native block has one fixed result. Two nested products can name
    # their own arguments, but require a pair of ordinary abstractions.
    block = '(@bind 2 (i. (j. ("Both" i j))))'
    for sort in (DOUBLE, '(Pi (Multi "Nat") (n. ("IndexedPair" n n)))',
                 '(Arrow (Multi "Nat") ("IndexedPair" ("Zero") ("Zero")))'):
        status = run.native("Direct", "", f"(canonical {sort} {block})")[-1]
        assert status[:2] == ("canonical", "refused"), status
    nested = '(i. (j. ("Both" i j)))'
    assert run.native("Direct", "", f"(canonical {DOUBLE} {nested})")[-1][:2] == ("canonical", "checked")
    declined = compile_theory(MODULES / "IndexedTransitions.module", "DependsOnMember", run.work / "local.tcalc")
    [result] = run.guest("group-local", declined)
    assert result[0] == "gslt:refused" and "independent of the block" in result[1] and result[2] == '"ReadLocal"'


def ambient(run):
    # a : Nat, y : OuterOnly a, b : Nat. The stored domain of y names
    # index 0 at introduction. In the ambient context a is 2 and b is 0.
    def indexed(index):
        return f'(tbase (apply "OuterOnly" (LCons (bvar {index}) LNil)))'

    nat = '(tbase "Nat")'
    bound = f'(LCons {nat} (LCons {indexed(0)} (LCons {nat} LNil)))'
    lang = '(language "Scope" (LCons "Nat" LNil) LNil LNil LNil)'
    commands = [f'!(import! &self {json.dumps(str(LIBRARY.with_name("tcalc_gslt.metta")))})']
    expected = ["true"]
    for mode, domain, body, raw_domain, subject in (
        ('(single (some "z")) 1', nat, '(lambda none (bvar 2))', '"Nat"', '(x. y)'),
        ('multi 2', f'(tmulti {nat})', '(mlambda 2 LNil (bvar 3))', '(Multi "Nat")', '(@bind 2 (x. (z. y)))'),
    ):
        # An unknown body uses fallback sorts. It must not change the
        # context of a candidate or capture b in the result.
        guesses = f'(collapse (gslt:abstraction-sort {lang} LNil {bound} {mode} (fvar "missing") LNil))'
        correct = f'(tarrow {domain} {indexed(2)})'
        wrong = f'(tarrow {domain} {indexed(0)})'
        commands.append(f'!(let $g (gslt:tuple-list {guesses}) (choices (gslt:member {correct} $g) (gslt:member {wrong} $g)))')
        expected.append(("choices", "true", "false"))
        for sort, index, reply in ((correct, "a", "checked"), (wrong, "b", "refused")):
            commands.append(f'!(results (gslt:check-type {lang} (captureContext LNil LNil) {bound} {body} {sort}) '
                            f'(gslt:check-declared {lang} none LNil {bound} {body} {sort}) '
                            f'(collapse (gslt:carrier-annotations {lang} LNil {bound} LNil {sort} {body})))')
            expected.append(("results", "true", "true", ("LNil",)) if index == "a"
                            else ("results", "false", "false", ()))
            ty = f'(Pi "Nat" (a. (Pi ("OuterOnly" a) (y. (Pi "Nat" (b. (Arrow {raw_domain} ("OuterOnly" {index}))))))))'
            status = run.native("Direct", "", f'(canonical {ty} (a. (y. (b. {subject}))))')[-1]
            assert status[:2] == ("canonical", reply), status

    # Each domain in a repeated group is recorded in its own context.
    outer = f'(LCons {nat} LNil)'
    sort = f'(tarrow (tmulti {indexed(0)}) {indexed(0)})'
    root = f'LNil {outer} {sort} (mlambda 2 LNil (fvar "body"))'
    entered = f'(LCons {indexed(1)} (LCons {indexed(0)} {outer}))'
    [occ] = forms(f'(occ "body" {entered} {indexed(2)})')
    commands.extend((f'!(gslt:occurrences {root})', f'!(gslt:occurrence-at {root} (LCons 0 LNil))'))
    expected.extend((("LCons", occ, "LNil"), ("some", occ)))
    for index in (0, 1, 2):
        commands.append(f'!(collapse (gslt:carrier-annotations {lang} LNil {outer} LNil {sort} (mlambda 2 LNil (bvar {index}))))')
        expected.append(("LNil",) if index < 2 else ())
    actual = run.guest("ambient", *commands)
    assert actual == expected, [(a, b) for a, b in zip(actual, expected, strict=True) if a != b]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    judgment_fields(run)
    ambient(run)
    grouped(run)
    providers(run)
    # The result mentions only the outer index. The inner binder
    # weakens its sort and therefore needs an ordinary arrow.
    _, outer = compare(run, "outer", f'(sorts {OUTER} "Nat")',
                       '(owner. (reader. ("Keep" owner reader)))', ZERO, "", "", [2])
    raw = display(outer[2])
    assert '(Pi "Nat" (lam (Arrow "Nat" ("OuterOnly" ^0))))' in raw
    assert '("Keep" ^1 ^0)' in raw
    compare(run, "constant", f'(sorts {CONSTANT} "Nat")',
            '(reader. ("Keep" ("Zero") reader))', ZERO, "", "", [5])
    print("Replayed dependent steps and homogeneous blocks, preserving the outer index even in fallback sorts.")


if __name__ == "__main__":
    main()
