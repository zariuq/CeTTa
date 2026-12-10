#!/usr/bin/env python3
"""Check authored typed judgments that use declared equations and rewrites."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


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
    library = root / "lib/tcalc_gslt_transform.metta"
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
