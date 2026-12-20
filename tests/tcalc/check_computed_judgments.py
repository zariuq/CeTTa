#!/usr/bin/env python3
"""Check shared, scoped replies from answer-producing authored computations."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_judgment_collections import check_judgment_collections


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
    assert [line for line in shared if ' Ordered (parents ' in line] == [
        '(evidence 3 Ordered (parents 1 1))', '(evidence 4 Ordered (parents 1 2))',
        '(evidence 5 Ordered (parents 2 1))', '(evidence 6 Ordered (parents 2 2))'], shared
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

    finite_exact, unfinished_exact = observe(binary, work, "fair-exact", program,
        f'(query exactInterleaved {zero} (out {one}))', f'(query exactInterleaved {zero} (out {nat}))', budget=2000)
    assert finite_exact[-1] == '(queried exactInterleaved answered)', finite_exact
    assert unfinished_exact[-1] == '(queried exactInterleaved incomplete)', unfinished_exact
    assert any('ChooseOne' in claim for claim in claims(finite_exact, "prove")), finite_exact

    negative = program + '''
(mode noStep (in $a))
(infer NoStep (absent (stepOf $a)) --- (noStep $a))
(mode outsideClass (in $a $b))
(infer Outside (absent (equationClass $a $b)) --- (outsideClass $a $b))
(mode noExactProof (in $a $b))
(infer NoExact (absent (prove "Expr" $a = $b)) --- (noExactProof $a $b))
'''
    absent, present, open_search, exact_no, exact_yes, exact_open = observe(binary, work, "absent", negative,
        f'(query noStep {zero})', f'(query noStep {choice})', f'(query outsideClass {pump} {nat})',
        f'(query noExactProof {zero} {nat})', f'(query noExactProof {zero} {zero})',
        f'(query noExactProof {pump} {nat})', budget=2000)
    assert absent[-1] == '(queried noStep answered)' and present[-1] == '(queried noStep refused)', (absent, present)
    assert open_search[-1] == '(queried outsideClass incomplete)', open_search
    assert exact_no[-1] == '(queried noExactProof answered)' and any('(absent 0 prove ' in line for line in exact_no), exact_no
    assert exact_yes[-1] == '(queried noExactProof refused)', exact_yes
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
