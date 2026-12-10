#!/usr/bin/env python3
"""Check whole scoped judgment derivations in a fresh interpreter."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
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
    library = root / "lib/tcalc_gslt_transform.metta"
    dependent = root / "tests/tcalc/logical_framework/dependent.module"
    guarded = root / "tests/tcalc/guarded_equations.module"
    driver = work / "compile-judgments.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(dependent, "ComputingLF", work / "lf.tcalc"),
        compile_theory(dependent, "AnswersLF", work / "answers.tcalc"),
        compile_theory(guarded, "Checked", work / "guarded.tcalc"),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[1:] == ['(compiled "ComputingLF" 23 0)', '(compiled "AnswersLF" 35 0)',
                            '(compiled "Checked" 10 0)'], compiled
    lf = (work / "lf.tcalc").read_text()
    answers_program = (work / "answers.tcalc").read_text()
    checked = (work / "guarded.tcalc").read_text()

    def derive(name, program, request):
        path = work / f"derive-{name}.tcalc"
        path.write_text(program + f"\n(derive {request})\n")
        trace = run(binary, "--lang", "tcalc", path).splitlines()
        return [line for line in trace if line.startswith("(derivation ")], trace

    def replay(name, program, derivation, result, *options_):
        path = work / f"replay-{name}.tcalc"
        path.write_text(program + f"\n(read-judgment {derivation})\n")
        output = run(binary, "--lang", "tcalc", *options_, path).strip()
        assert output.startswith(f"(judgment-proof {result}"), (name, output)
        return output

    nat = '("Const" ("Nat"))'
    one = '("Const" ("One"))'
    lambda_ = f'("Lam" {nat} (x. x))'
    [typing], _ = derive("typing", lf, f'typing {lambda_}')
    assert '(assumption ' in typing and '(hypothesis ' in typing, typing
    assert '(typing ' in replay("typing", lf, typing, "checked"), typing
    replay("typing-native", lf, typing, "checked", "--space-engine", "native")
    replay("typing-budget", lf, typing, "incomplete", "--profile", "budget=2")
    rules = re.findall(r'^\(infer (\S+) ', lf, re.MULTILINE)
    wrong_rule, changes = re.subn(rf'\b{rules.index("Abstraction")} \(fresh (\d+) 1\)',
                                  rf'{rules.index("Application")} (fresh \1 1)', typing)
    assert changes == 1, typing
    replay("wrong-rule-site", lf, wrong_rule, "invalid")

    before = f'("Pi" {nat} (a. ("AliasFamily" a)))'
    after = f'("Pi" {nat} (b. ("App" ("Const" ("Family")) b)))'
    [conversion], trace = derive("product", lf, f'productConversion {before} {after}')
    assert '(computed ' in conversion and '(scope (sorts "Expr")' in conversion, conversion
    assert '(productConversion ' in replay("product", lf, conversion, "checked"), conversion
    old_claim, = [match[1] for line in trace if
                  (match := re.fullmatch(r"\(evidence \d+ prove \(parents\) \(proof (.+)\)\)", line))]
    reflexivity = '(scope (sorts "Expr") (lam (prove "Expr" ("AliasFamily" ^0) = ("AliasFamily" ^0) (witness))))'
    valid_other = work / "valid-other.tcalc"
    valid_other.write_text(lf + f"\n(read-proof {reflexivity})\n")
    assert run(binary, "--lang", "tcalc", valid_other).splitlines()[-1].startswith("(proof checked ")
    replay("other-computation", lf, conversion.replace(old_claim, reflexivity, 1), "invalid")

    name, = re.findall(r'\(assumption \(sequent \d+ \(arguments (@\d+)\)', typing)
    family = re.findall(r'^\(family (\S+) ', lf, re.MULTILINE).index("typing")
    mode = re.findall(r'^\(mode (\S+) ', lf, re.MULTILINE).index("typing")
    hypothesis = f'(hypothesis {family} {mode} (arguments {name}) (arguments {nat}))'
    original = f'(context {hypothesis})'
    assert original in typing, typing
    extra = f'(context {hypothesis} {hypothesis.replace(nat, one)})'
    replay("wrong-local-context", lf, typing.replace(original, extra, 1), "invalid")
    illicit = f'(hypothesis {family} {mode} (arguments {nat}) (arguments {nat}))'
    outside = f'(derivation (assumption (sequent {mode} (arguments {nat}) (arguments {nat}) (context {illicit})) 1))'
    replay("root-assumption", lf, outside, "invalid")

    [repeated], _ = derive("repeated", checked, 'repeatedProof ("Open") ("Hidden" ("A"))')
    assert '(parents 1 1)' in repeated, repeated
    assert '(repeatedProof ' in replay("repeated", checked, repeated, "checked"), repeated
    replay("missing-parent", checked, repeated.replace('(parents 1 1)', '(parents 1)'), "invalid")

    under, _ = derive("open-answers", answers_program, f'underAnswer ("Lam" {nat} (x. ("Choice" x)))')
    assert len(under) == 2, under
    for i, derivation in enumerate(under):
        replay(f"open-answer-{i}", answers_program, derivation, "checked")

    store = '''(put (Item A))
(mode present (in $x))
(infer Present (read (Item $x)) --- (present $x))
(mode missing (in $x))
(infer Missing (absent (present $x)) --- (missing $x))
(signature (carrier args Items))
(mode select (in $xs) (out $x))
(infer Select (read $x :in $xs) --- (select $xs $x))
'''
    [present], _ = derive("present", store, "present A")
    replay("present", store, present, "checked")
    replay("lost-occurrence", store.replace('(put (Item A))', ''), present, "invalid")
    [missing], _ = derive("missing", store, "missing B")
    replay("missing", store, missing, "checked")
    replay("restored-occurrence", store + "(put (Item B))\n", missing, "invalid")
    [selected], _ = derive("select", store, "select (Items A B) (out B)")
    assert '(members 1)' in selected, selected
    replay("select", store, selected, "checked")
    replay("wrong-member", store, selected.replace('(members 1)', '(members 0)'), "invalid")
    print("Whole judgment derivations replay with their actual scopes, rule occurrences and cited computations.")


if __name__ == "__main__":
    main()
