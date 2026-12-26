#!/usr/bin/env python3
"""Check shared, scoped replies from answer-producing authored computations."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_judgment_collections import check_judgment_collections
from guest_derivations import execute


def observe(binary, work, name, program, *queries, budget=6000):
    path = work / f"{name}.tcalc"
    path.write_text(program + "\n" + "\n".join(queries) + "\n")
    trace = run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", path)
    groups, current = [], []
    for line in trace.splitlines():
        current.append(line)
        if line.startswith("(queried "):
            groups.append(current)
            current = []
    assert len(groups) == len(queries) and not current, trace
    return groups


def answers(lines, name):
    return {match[1] for line in lines if (match := re.fullmatch(rf"\(answer {name} (.+) \(evidence \d+\)\)", line))}


def claims(lines, name):
    return [match[1] for line in lines if (match := re.fullmatch(rf"\(evidence \d+ {name} \(parents\) \(proof (.+)\)\)", line))]


def computed_schemes(binary, work, library):
    source = Path(__file__).with_name("computed_schemes.module")
    text = source.read_text()
    program = work / "computed.tcalc"
    driver = work / "read-schemes.metta"
    probes = [f'!(import! &self {json.dumps(str(library))})', compile_theory(source, "Dynamic", program)]
    # The outer let supplies the same domain to both sides of the join.
    # Parentheses give the same reading. Independent calls have different origins.
    variants = [
        (r"Actions(n) \/ let r = Observations(n) in r", r"(Actions(n) \/ Observations(n))"),
        ("Observations(n)", "Observations(Domains())"),
        ("Mk (value : Nat) : Tag value", "Mk (Zero : Nat) : Tag Zero"),
        ("step[S](S)", "step[S]()"),
        ("step[S](S)", "step[S](S,S)"),
        ("step[S](S) ~> (S)", "step[S](S) ~> (S,S)"),
        ("eq[S](S) == (S)", "eq[S,T](S) == (T)"),
    ]
    for i, (old, new) in enumerate(variants):
        assert text.count(old) == 1
        variant = work / f"scheme-{i}.module"
        variant.write_text(text.replace(old, new))
        probes.append(compile_theory(variant, "Dynamic", variant.with_suffix(".tcalc")))
    driver.write_text("\n".join(probes) + "\n")
    rows = run(binary, driver).splitlines()[1:]
    assert len(rows) == 1 + len(variants), rows
    assert rows[0] == rows[1] and rows[0].startswith('(compiled "Dynamic" '), rows
    assert "collide" in rows[2] and "shadows" in rows[3], rows
    assert all("a computed judgment needs" in row for row in rows[4:]), rows
    body = program.read_text()
    assert body == (work / "scheme-0.tcalc").read_text()
    for goal, target, step in [
        ('step ("A") ("X")', 'Y', 'rewrite "R"'),
        ('hop ("A") ("B") ("X")', 'Z', 'rewrite "Shift"'),
        ('eq ("A") ("Y")', 'X', 'forward "E"'),
    ]:
        trace = execute(binary, body, f'(derive {goal} (out ("{target}")))', 60000)
        [proof] = [row for row in trace if row.startswith("(derivation ")]
        assert step in proof, proof
        # Alter the supplied sort, leaving both the claim and its proof alone.
        wrong = proof.replace('(arguments ("A")', '(arguments ("B")', 1)
        assert wrong != proof
        for receipt, result in [(proof, "checked"), (wrong, "invalid")]:
            answer = execute(binary, body, f"(read-judgment {receipt})", 60000)
            assert answer[0].startswith(f"(judgment-proof {result}"), answer
    for goal in ['hop ("B") ("A") ("Z")', 'hop ("X") ("B") ("X")']:
        assert execute(binary, body, f"(query {goal})", 60000) == ["(queried hop refused)"]
    print("Computed steps and equations instantiate their domains during search and replay.")


def notation(binary, work, library):
    """Check mixed written forms through the native readers of the resulting terms."""
    source = Path(__file__).with_name("notation.module")
    labels = ["Labels", "Colors", "Schemes"]
    script = work / "notation.metta"
    script.write_text("\n".join([f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(source, name, work / f"{name}.tcalc") for name in labels)]) + "\n")
    compiled = run(binary, script).splitlines()[1:]
    for name, line in zip(labels, compiled, strict=True):
        assert line.startswith(f'(compiled "{name}" '), line
    tokens, colors, schemes = [(work / f"{name}.tcalc").read_text() for name in labels]
    for word, result in [("ok", "checked"), ("ko", "refused")]:
        result_lines = execute(binary, tokens, f'(canonical "Flag" "{word}")', 60000)
        assert result_lines[-1].startswith(f"(canonical {result} "), result_lines
    for goal, result in [('seen ("Red") ("Red")', "answered"), ('same ("Blue") ("Blue")', "answered"),
                         ('seen ("Red") ("Blue")', "refused")]:
        result_lines = execute(binary, colors, f"(query {goal})", 60000)
        assert result_lines[-1] == f"(queried {goal.split()[0]} {result})", result_lines
    for body, question, citation in [
        (colors, '("Suspend" (@bind 0 ("Blue"))) ~> ("Blue")', 'rewrite "Force"'),
        (colors, '("Palette" ((HashSet "T"))) = ("EmptyPalette")', 'rewrite "Change"'),
        (schemes, '("Unbox" ("T") ("Box" ("T") ("Zero"))) = ("Zero")', 'forward "Extract"'),
        (schemes, '("See" ("T") ("Box" ("T") ("Zero"))) = ("Zero")', 'forward "Permitted"'),
        (schemes, '("Mirror" ("T") ("Mirror" ("T") ("Zero"))) = ("Zero")', 'forward "Twice"'),
    ]:
        root = f'(prove "T" {question}'
        receipt, result = execute(binary, body, root + ")", 60000)
        assert result.startswith("(proof proved ") and citation in receipt, (receipt, result)
        if "Permitted" in citation:
            assert "(inference " in receipt and "(parents 1)" in receipt, receipt
        for proof, status in [(receipt, "checked"), (receipt.replace(citation, 'rewrite "Wrong"'), "invalid-witness")]:
            result = execute(binary, body, f"{root} {proof})", 60000)
            assert result[-1].startswith(f"(proof {status} "), (question, result)
    # T and (T) denote the same nullary sort at a signature position.
    # This never identifies a bare label with a constructed object value.
    no_rule = "\n".join(line for line in schemes.splitlines() if not line.startswith("(infer Known "))
    table = '(relation-table "known" (sorts "Sort" "T") (tuple ("T") ("Zero")))'
    goal = '(prove "T" ("See" ("T") ("Box" ("T") ("Zero"))) = ("Zero"))'
    data = no_rule + "\n" + table
    receipt, verdict = execute(binary, data, goal, 60000)
    assert verdict.startswith("(proof proved ") and '(fact "known"' in receipt
    trace = execute(binary, data, goal[:-1] + " " + receipt + ")", 60000)
    assert trace[-1].startswith("(proof checked "), trace
    for invalid, reason in [
        (table + '\n(relation-table "known" (sorts "Sort" ("T")))', "conflicting interpretations"),
        (table.replace('("Zero")', '"Zero"'), "a relation tuple must be formed"),
    ]:
        try:
            execute(binary, no_rule + "\n" + invalid, goal, 60000)
        except RuntimeError as err:
            assert reason in str(err), err
        else:
            raise AssertionError(invalid)
    print("Lexical tokens, zero binders, equations guarded by polymorphic judgments and local notation replayed.")


def named_judgment(binary, work, library):
    """The term language can declare a judgment with the name of a computation."""
    source = Path(__file__).with_name("judgment_search.module")
    renamed = work / "Named.module"
    renamed.write_text(source.read_text().replace("path(", "prove("))
    output = work / "Named.tcalc"
    driver = work / "names.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(library))})\n' +
                      compile_theory(renamed, "Links", output) + "\n")
    loaded, compiled = run(binary, driver).splitlines()
    assert loaded == "true" and compiled.startswith('(compiled "Links" '), (loaded, compiled)
    program = output.read_text()
    assert '(mode prove ' in program
    # The unrestricted transitivity rule can keep requesting a middle
    # term. Its search cutoff cannot establish a negative judgment.
    facts, marker, _ = program.partition("(infer Trans ")
    assert marker and "(infer First " in facts
    for name in ("prove", '"prove"'):
        for theory, target, expected in (
            (program, "Right", "answered"), (program, "Finish", "answered"),
            (facts, "Right", "answered"), (facts, "Finish", "refused"), (facts, "Isolated", "refused"),
        ):
            goal = f'({name} ("Start") ("{target}"))'
            rows = execute(binary, theory, f"(derive {goal})", 100000)
            assert rows[-1] == f"(queried prove {expected})", (goal, rows)
            proofs = [row for row in rows if row.startswith("(derivation ")]
            assert bool(proofs) == (expected == "answered"), (goal, rows)
            for proof in proofs:
                [verdict] = execute(binary, theory, f"(read-judgment {proof})", 100000)
                assert verdict.startswith("(judgment-proof checked (prove "), verdict

    # A full query with a relation still denotes the computation, even
    # when the two-place judgment has an answer at the same endpoints.
    for target, expected in (("Start", "answered"), ("Right", "refused")):
        goal = f'(prove "Point" ("Start") = ("{target}"))'
        result = execute(binary, program, f"(derive {goal})", 100000)
        assert result[-1] == f"(queried prove {expected})", (goal, result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]
    source = root / "tests/tcalc/logical_framework/dependent.module"
    library = root / "lib/tcalc_gslt_transport.metta"
    named_judgment(binary, work, library)
    computed_schemes(binary, work, library)
    notation(binary, work, library)
    theories = ("AnswersLF", "AnswersExtended")
    forged = work / "forged-computation.module"
    forged.write_text(source.read_text().replace('OnlyOne . |- oneOnly("Const"("One"))',
                                                 'OnlyOne . |- stepOf("Const"("Zero"),"Const"("One"))'))
    driver = work / "compile-answers.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(source, theory, work / f"{theory}.tcalc") for theory in theories),
        compile_theory(forged, "AnswersLF", work / "bad.tcalc"),
        "",
    ]))
    output = run(binary, driver).splitlines()
    assert output[1:3] == ['(compiled "AnswersLF" 35 0)', '(compiled "AnswersExtended" 36 0)'], output
    assert output[-1] == '(gslt:refused "a computed judgment is defined by its declared computation" "stepOf")', output
    program = (work / "AnswersLF.tcalc").read_text()
    assert '(mode stepOf (in $p0) (out $p1) (sorts "Expr" "Expr") (observe ~>))' in program
    assert '(mode payloadStep (in $p0) (out $p1) (sorts "Level" "Expr") (observe ~>))' in program
    assert '(mode equationClass (in $p0) (out $p1) (sorts "Expr" "Expr") (observe =))' in program

    zero = '("Const" ("Zero"))'
    one = '("Const" ("One"))'
    nat = '("Const" ("Nat"))'
    choice = f'("Choice" {zero})'
    pump = f'("Pump" {zero})'
    next_pump = f'("Pump" ("Tick" {zero}))'
    step = f'(query stepOf {choice})'
    under = f'(query underAnswer ("Lam" {nat} (x. ("Choice" x))))'
    under_alpha = f'(query underAnswer ("Lam" {nat} (z. ("Choice" z))))'
    direct, opened, opened_alpha, shared, heterogeneous, eq, recursive, cycle, stops = observe(
        binary, work, "results", program, step, under, under_alpha, f'(query twoAnswers {choice})',
        f'(query payloadStep ("Payload" {zero}))', f'(query equationClass ("AliasFamily" {zero}))',
        f'(query reachesOne {choice})', f'(query reachesOne ("Tick" {zero}))',
        f'(query stepOf {choice} (out {nat}))')
    assert answers(direct, "stepOf") == {f'(arguments {v})' for v in (zero, one)}, direct
    assert answers(opened, "underAnswer") == {f'(arguments ("Lam" {nat} (x. {v})))' for v in ('x', one)}, opened
    assert answers(opened_alpha, "underAnswer") == answers(opened, "underAnswer"), opened_alpha
    assert len(claims(opened, "stepOf")) == 2, opened
    assert len(claims(shared, "stepOf")) == 2, shared
    assert answers(shared, "twoAnswers") == {f'(arguments {x} {y})' for x in (zero, one) for y in (zero, one)}, shared
    # each step is proved once, and every pair of the two is cited; the numbers only tell the order in which they came
    steps = [line.split()[1] for line in shared if line.startswith("(evidence ") and " stepOf " in line]
    cited = [line.split("(parents ")[1].rstrip(")") for line in shared if " Ordered (parents " in line]
    assert sorted(cited) == sorted(f"{x} {y}" for x in steps for y in steps), shared
    assert answers(heterogeneous, "payloadStep") == {f'(arguments {zero})'}, heterogeneous
    assert answers(eq, "equationClass") == {f'(arguments ("AliasFamily" {zero}))',
                                           f'(arguments ("App" ("Const" ("Family")) {zero}))'}, eq
    assert recursive[-1] == '(queried reachesOne answered)', recursive
    assert cycle[-1] == '(queried reachesOne refused)', cycle
    assert stops[-1] == '(queried stepOf refused)', stops

    finite, absent, partial, growth = observe(binary, work, "fair", program,
        f'(query interleaved {zero} (out {one}))', f'(query interleaved {zero} (out {zero}))',
        f'(query interleaved {zero})', f'(query equationClass {pump} (out {next_pump}))', budget=2000)
    assert finite[-1] == '(queried interleaved answered)', finite
    assert absent[-1] == '(queried interleaved incomplete)', absent
    assert partial[-1] == '(queried interleaved incomplete)' and answers(partial, "interleaved") == {f'(arguments {one})'}, partial
    assert growth[-1] == '(queried equationClass answered)', growth

    # Exact equality can disprove a join by closing either component.
    # Const(Nat) has no incident equation even though the other side grows.
    finite_exact, disjoint_exact = observe(binary, work, "fair-exact", program,
        f'(query exactInterleaved {zero} (out {one}))', f'(query exactInterleaved {zero} (out {nat}))', budget=2000)
    assert finite_exact[-1] == '(queried exactInterleaved answered)', finite_exact
    assert disjoint_exact[-1] == '(queried exactInterleaved refused)', disjoint_exact
    assert any('ChooseOne' in claim for claim in claims(finite_exact, "prove")), finite_exact

    # Restore a genuinely unfinished branch. Both components can now
    # grow without bound. The other alternative must still be found.
    other_pump = f'("Pump" {one})'
    test = f'= {nat}) --- (exactInterleaved'
    assert program.count(test) == 1
    growing = program.replace(test, f'= {other_pump}) --- (exactInterleaved')
    success, unfinished = observe(binary, work, "fair-unbounded", growing,
        f'(query exactInterleaved {zero} (out {one}))', f'(query exactInterleaved {zero} (out {nat}))', budget=2000)
    assert success[-1] == '(queried exactInterleaved answered)', success
    assert any('ChooseOne' in claim for claim in claims(success, "prove")), success
    assert unfinished[-1] == '(queried exactInterleaved incomplete)', unfinished
    for start, finish in [(pump, other_pump), (other_pump, pump)]:
        row = execute(binary, program, f'(prove "Expr" {start} = {finish})', 2000)
        assert row[-1].startswith("(proof unfinished "), row
    for start, finish in [(pump, nat), (nat, pump)]:
        row = execute(binary, program, f'(prove "Expr" {start} = {finish})', 2000)
        assert row[-1].startswith("(proof refused "), row

    negative = program + '''
(mode noStep (in $a))
(infer NoStep (absent (stepOf $a)) --- (noStep $a))
(mode outsideClass (in $a $b))
(infer Outside (absent (equationClass $a $b)) --- (outsideClass $a $b))
(mode noExactProof (in $a $b))
(infer NoExact (absent (prove "Expr" $a = $b)) --- (noExactProof $a $b))
'''
    absent, present, open_search, exact_no, exact_yes, exact_closed, exact_open = observe(binary, work, "absent", negative,
        f'(query noStep {zero})', f'(query noStep {choice})', f'(query outsideClass {pump} {nat})',
        f'(query noExactProof {zero} {nat})', f'(query noExactProof {zero} {zero})',
        f'(query noExactProof {pump} {nat})', f'(query noExactProof {pump} {other_pump})', budget=2000)
    assert absent[-1] == '(queried noStep answered)' and present[-1] == '(queried noStep refused)', (absent, present)
    assert open_search[-1] == '(queried outsideClass incomplete)', open_search
    assert exact_no[-1] == '(queried noExactProof answered)' and any('(absent 0 prove ' in line for line in exact_no), exact_no
    assert exact_yes[-1] == '(queried noExactProof refused)', exact_yes
    assert exact_closed[-1] == '(queried noExactProof answered)', exact_closed
    assert any('(absent 0 prove ' in line for line in exact_closed), exact_closed
    assert exact_open[-1] == '(queried noExactProof incomplete)', exact_open

    witnesses = claims(opened, "stepOf") + claims(heterogeneous, "payloadStep") + claims(eq, "equationClass")
    assert '^0' in witnesses[0] and '(rewrite "Keep" (at) ^0)' in witnesses[0], witnesses
    for i, witness in enumerate(witnesses):
        replay = work / f"read-{i}.tcalc"
        replay.write_text(program + f"\n(read-proof {witness})\n")
        assert run(binary, "--lang", "tcalc", replay).splitlines()[-1].startswith("(proof checked "), witness

    later = (work / "AnswersExtended.tcalc").read_text()
    (extended,) = observe(binary, work, "later", later, step)
    assert answers(extended, "stepOf") == {f'(arguments {v})' for v in (zero, one, nat)}, extended
    file, evidence = map(json.dumps, (str(source), witnesses[0]))
    transport = work / "transport-answer.metta"
    transport.write_text(f'''!(import! &self {json.dumps(str(library))})
!(let $route (gslt:compile-transform-route {file} "AnswersLF" "AnswersLater" LNil)
   (gslt:transport-transform-proof $route (parse {evidence}) ""))
''')
    assert f"(Transported {witnesses[0]})" in run(binary, transport).splitlines()
    print("Computed judgments share ordered replies, yield fairly, replay under binders, and survive theory extension.")
    check_judgment_collections(binary)


if __name__ == "__main__":
    main()
