#!/usr/bin/env python3
"""Check dependent constructor formation through the authored Transform route."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    module = Path(__file__).with_name("indexed_formation.module").resolve(strict=True)
    compiler = work / "compile-indexed.metta"
    theories = {name: work / f"{name}.tcalc" for name in ("Families", "Growing", "Branches", "WithEquality")}
    compiler.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(module, name, compiled) for name, compiled in theories.items()), "",
    ]))
    output = run(binary, compiler).splitlines()
    assert output[1:] == ['(compiled "Families" 2 1)', '(compiled "Growing" 3 1)',
                          '(compiled "Branches" 8 1)', '(compiled "WithEquality" 2 1)'], output
    theory = theories["Families"].read_text()
    growth = theories["Growing"].read_text()
    assert '(telescope "Cons" (Pi "Type" (A. (Pi "Nat" (n. (Pi A (value.' in theory, theory
    assert '(context "Cons" 2)' in theory, theory
    assert '(rewrite "Grow" (at (sorts ("Vector" $A ("Succ" $n)) ("Vector" $A ("Succ" ("Succ" $n))))' in growth

    def observe(name, claim, *, program=theory, witness=None):
        return run(binary, "--lang", "tcalc", write_goal(work, name, program, claim, witness)).splitlines()

    def proof(name, claim, expected, *, program=theory):
        witness, result = observe(name, claim, program=program)
        assert result.startswith('(proof proved ') and expected in witness, (name, witness, result)
        [checked] = observe(f"{name}-replay", claim, program=program, witness=witness)
        assert checked.startswith('(proof checked '), (name, checked)
        return witness

    nat = '("Nat")'
    zero = '("Zero")'
    one = f'("Succ" {zero})'
    empty_sort = f'("Vector" {nat} {zero})'
    one_sort = f'("Vector" {nat} {one})'
    empty = f'("Nil" {nat})'
    single = f'("Cons" {nat} {zero} {zero} {empty})'
    changed = f'("Cons" {nat} {zero} {one} {empty})'
    proof("constructor", f'(prove (sorts {empty_sort} {one_sort}) {empty} ~> {single})', '(rewrite "AddZero" (at)')
    proof("payload", f'(prove {one_sort} {single} ~> {changed})', '(rewrite "Next" (at 2)')
    two_sort = f'("Vector" {nat} ("Succ" {one}))'
    grown = f'("Cons" {nat} {one} {zero} {single})'
    proof("grow", f'(prove (sorts {one_sort} {two_sort}) {single} ~> {grown})', '(rewrite "Grow" (at)', program=growth)
    alias = f'("Cons" {nat} {zero} ("ZeroAlias") {empty})'
    alpha = f'(x. ("Cons" {nat} {one} x {alias}))'
    beta = f'(y. ("Cons" {nat} {one} y {single}))'
    proof("conversion", f'(prove (Arrow "Nat" {two_sort}) {alpha} = {beta})', '(forward "Alias" (at 0 3 2)')
    assert observe("declared-universe", '(prove "Higher" ("Marker") = ("Marker"))')[-1].startswith('(proof proved ')

    branches = theories["Branches"].read_text()
    replies = observe("branching-sorts", '("Seed")', program=branches)
    assert {line for line in replies if line.startswith('(outcome ')} == {
        f'(outcome ("Tag" {v}))' for v in (zero, one)
    }, replies
    assert '(finished true)' in replies[-1], replies
    claims = [f'(prove (sorts "Request" ("TaggedValue" {v})) ("Seed") ~> ("Tag" {v}))' for v in (zero, one)]
    witnesses = [proof(f"choice-{i}", claim, '(rewrite "TagChoice" (at)', program=branches)
                 for i, claim in enumerate(claims)]
    _, _, other_premise = witnesses[0].partition(' (premises ')
    selected, tail, _ = witnesses[1].partition(' (premises ')
    assert other_premise and tail, witnesses
    bad = observe("changed-guard", claims[1], program=branches, witness=selected + tail + other_premise)
    assert bad[-1].startswith('(proof invalid-witness '), bad
    relayed = proof("dependent-premise", claims[1].replace('("Seed")', '("Probe")'), '(rewrite "Relay" (at)', program=branches)
    assert f'(step (sorts "Request" ("TaggedValue" {one})) ("Seed") ("Tag" {one})' in relayed, relayed
    assert '(step (sorts ("TaggedValue" $n) ("TaggedValue" $m)) ("SourceTag" $n) ("Tag" $m))' in branches
    lookup = f'(prove (sorts "Request" ("TaggedValue" {one})) ("Lookup" {one}) ~> ("Tag" {one}))'
    homogeneous = proof("equal-premise-sorts", lookup, '(rewrite "LookupTag" (at)', program=branches)
    assert f'(step ("TaggedValue" {one}) ("SourceTag" {one}) ("Tag" {one})' in homogeneous, homogeneous
    under_binder = branches + '''
(result-sort "Begin" "Job")
(result-sort "Done" "Job")
(rewrite CheckBody (at "Job" ("Begin") ~> ("Done")
  (when (scope (sorts "Nat") (n. (step ("TaggedValue" n) ("SourceTag" n) ("Tag" n)))))))
'''
    scope_claim = '(prove "Job" ("Begin") ~> ("Done"))'
    scoped = proof("indexed-scope", scope_claim, '(rewrite "CheckBody" (at)', program=under_binder)
    assert '(scope (sorts "Nat") (lam (step ("TaggedValue" ^0)' in scoped, scoped
    wrong_scope = scoped.replace('(scope (sorts "Nat")', '(scope (sorts "Type")', 1)
    bad_scope = observe("changed-scope", scope_claim, program=under_binder, witness=wrong_scope)
    assert bad_scope[-1].startswith('(proof invalid-witness '), bad_scope

    equations = theories["WithEquality"].read_text()
    pad = f'("Pad" {nat} {one})'
    eq = f'(prove {empty_sort} {empty} = {pad})'
    [paired] = observe("reverse-typed-equation", eq, program=equations,
                       witness=f'(witness (reverse "Forget" (at) {pad}))')
    assert paired.startswith('(proof checked '), paired

    for name, value, sort in (
        ("wrong-index", single, empty_sort),
        ("wrong-tail", f'("Cons" {nat} {zero} {zero} {single})', one_sort),
        ("wrong-payload", f'("Cons" {nat} {zero} {empty} {empty})', one_sort),
        ("missing-field", f'("Cons" {nat} {zero} {zero})', one_sort),
        ("wrong-universe", '("Marker")', '"Type"'),
    ):
        # Reflexivity isolates formation from the existence of a rewrite.
        result = observe(name, f'(prove {sort} {value} = {value})')
        assert result[-1].startswith('(proof refused '), (name, result)

    index_context = theory + '(context "Cons" 1)\n'
    outcomes = observe("dependent-frame", single, program=index_context)
    assert {line for line in outcomes if line.startswith('(outcome ')} == {f'(outcome {changed})'}, outcomes
    assert '(finished true)' in outcomes[-1], outcomes

    out_of_scope = '(native-binder lam)\n(telescope C (Pi ^0 (x. (result "Nat"))))\n'
    path = write_goal(work, "unbound-sort", out_of_scope, '')
    refused = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
    assert refused.returncode == 2 and 'bound variable is outside its binder' in refused.stderr, refused

    foreign = theory + '(rewrite Foreign (at $unbound ("Zero") ~> ("Succ" ("Zero"))))\n'
    path = write_goal(work, "unbound-endpoint", foreign, '')
    refused = subprocess.run([binary, "--lang", "tcalc", path], text=True, capture_output=True)
    assert refused.returncode == 2 and 'endpoint sorts use the variables of the rule' in refused.stderr, refused

    print("Indexed declarations preserve constructor formation, dependent contexts, and proof replay.")


if __name__ == "__main__":
    main()
