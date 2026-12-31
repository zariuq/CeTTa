#!/usr/bin/env python3
"""Compile and run the authored dependent judgment family in plain Transform."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run


def compile_theory(source, theory, output, *, firings=False):
    """Write clauses for goal requests or declarations for indexed queries."""
    path, entry, destination = map(json.dumps, map(str, (source, theory, output)))
    compiler = "gslt:compile-transform" if firings else "gslt:compile-inferences"
    return f'''!(case ({compiler} {path} {entry} LNil)
      (((Compiled $rules $frames $text)
        (let $written (fs:write {destination} $text) (compiled {entry} $rules $frames)))
       ($error $error)))'''


def query(binary, work, name, program, *queries):
    path = work / f"{name}-queries.tcalc"
    path.write_text(program + "\n" + "\n".join(queries) + "\n")
    trace = run(binary, "--lang", "tcalc", path).splitlines()
    return [line for line in trace if line.startswith("(queried ")], trace


def check_apartness(binary, work, source, library):
    wrong = work / "wrong-operand.module"
    wrong.write_text(source.read_text().replace("x /= y", 'x /= "Outside"', 1))
    # An equation can identify two structurally different values.
    equated = work / "identified.module"
    equated.write_text(source.read_text().replace(
        "Judgments {", 'Equations { Identify . |- "Left" = "Right"; }\n    Judgments {', 1))
    output = work / "points.tcalc"
    driver = work / "apart.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(equated, "Points", output),
        compile_theory(wrong, "Points", work / "wrong-operand.tcalc"),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[1] == '(compiled "Points" 3 0)', compiled
    assert compiled[2].startswith('(gslt:invalid "a judgment argument has the wrong sort" '), compiled
    equation = work / "points-equation.tcalc"
    equation.write_text(output.read_text() + '\n(prove "Point" ("Left") = ("Right"))\n')
    proof = run(binary, "--lang", "tcalc", equation)
    assert proof.splitlines()[-1].startswith("(proof proved "), proof
    questions = ['(query separate ("Left") ("Right"))', '(query separate ("Left") ("Left"))',
                 '(query scoped)', '(query same)']
    verdicts, trace = query(binary, work, "points", output.read_text(), *questions)
    assert verdicts == ["(queried separate answered)", "(queried separate refused)",
                        "(queried scoped answered)", "(queried same refused)"], trace
    native = run(binary, "--lang", "tcalc", "--space-engine", "native", work / "points-queries.tcalc")
    assert native.splitlines() == trace, native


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
    check_apartness(binary, work, root / "tests/tcalc/judgment_apartness.module", library)
    theories = {
        "Standard": 13, "Constructions": 14, "RenamedLF": 13, "CheckedInterface": 14,
        "PolySort": 14, "PolySymbol": 14, "PolyJoin": 15,
    }

    bad_scope = work / "wrong-scope.module"
    bad_scope.write_text(source.read_text().replace("fresh x:Expr", "fresh x:Level", 1))
    driver = work / "authored-judgments.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        *(compile_theory(source, theory, work / f"{theory}.tcalc") for theory in theories),
        compile_theory(bad_scope, "Standard", work / "bad.tcalc"),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[1:-1] == [f'(compiled "{theory}" {count} 0)' for theory, count in theories.items()], compiled
    assert compiled[-1].startswith('(gslt:invalid "a judgment argument has the wrong sort" '), compiled

    programs = {theory: (work / f"{theory}.tcalc").read_text() for theory in theories}
    for theory, count in theories.items():
        rules = [line for line in programs[theory].splitlines() if line.startswith("(infer ")]
        assert len(rules) == count, (theory, rules)
    standard = programs["Standard"]
    assert '(mode typing (in $p0) (out $p1) (sorts "Expr" "Expr"))' in standard
    assert '(fresh ($x "Expr") (with (typing $x $A) (typing (@apply $b $x) (@apply $B $x))' in standard
    assert '(x. (@apply $B x))' in standard

    nat = '("Const" ("Nat"))'
    family = '("Const" ("Family"))'
    zero = '("Const" ("Zero"))'
    family_n = f'("App" {family} n)'
    family_at_zero = f'("App" {family} {zero})'
    term = f'("Lam" {nat} (n. ("Lam" {family_n} (x. x))))'
    inferred = f'("Pi" {nat} (n. ("Pi" {family_n} (r. {family_n}))))'
    reduct = f'("Lam" {family_at_zero} (r. r))'
    reduct_type = f'("Pi" {family_at_zero} (r. {family_at_zero}))'
    typed = f'(query typing {term} (out {inferred}))'
    beta = f'(query beta ("App" {term} {zero}) (out {reduct} {reduct_type}))'
    wrong_fibre = beta.replace(reduct_type, reduct_type.replace('"Zero"', '"One"'))
    poly = '(query typing ("Lam" ("Sort" ("Type")) (A. ("Lam" A (x. x)))) '
    poly += '(out ("Pi" ("Sort" ("Type")) (B. ("Pi" B (x. B))))))'

    result, trace = query(binary, work, "Standard", standard, typed, beta, wrong_fibre,
                          '(query sortAxiom ("Kind"))', poly)
    assert result == ['(queried typing answered)', '(queried beta answered)', '(queried beta refused)',
                      '(queried sortAxiom refused)', '(queried typing refused)'], trace
    assert any(' Beta (parents ' in line for line in trace), trace
    assert any(' Abstraction (parents ' in line for line in trace), trace
    assert query(binary, work, "Constructions", programs["Constructions"], poly)[0] == ['(queried typing answered)']

    joined_term = '("Lam" ("Sort" ("Type")) (A. ("Lam" A (x. ("Const" ("ExtraNat"))))))'
    joined_type = f'("Pi" ("Sort" ("Type")) (A. ("Pi" A (x. {nat}))))'
    joined_claim = f'(derive typing {joined_term} (out {joined_type}))'
    for theory in ("PolySort", "PolySymbol"):
        result, trace = query(binary, work, theory, programs[theory], joined_claim)
        assert result == ['(queried typing refused)'], (theory, trace)
    joined = programs["PolyJoin"]
    result, trace = query(binary, work, "PolyJoin", joined, joined_claim)
    assert result == ['(queried typing answered)'], trace
    assert any(' ProductOverTypes (parents' in line for line in trace), trace
    assert any(' ExtraNatType (parents' in line for line in trace), trace
    [receipt] = [line for line in trace if line.startswith('(derivation ')]
    assert '(assumption ' in receipt, receipt
    _, checked = query(binary, work, "PolyJoin-Replay", joined, f'(read-judgment {receipt})')
    assert checked[0].startswith('(judgment-proof checked '), checked

    renamed = programs["RenamedLF"]
    assert '(mode typing (in $p0) (out $p1) (sorts "Term" "Term"))' in renamed
    assert query(binary, work, "RenamedLF", renamed, typed.replace('"Family"', '"Fibre"'))[0] == [
        '(queried typing answered)']

    interface = programs["CheckedInterface"]
    good = '(query echo ("Nat"))'
    result, trace = query(binary, work, "CheckedInterface", interface, good, '(query echo ("Kind"))',
                          '(query echo ("App" ("Nat") ("Kind")))', '(query echo ("Nat") (out ("Kind")))')
    assert result == ['(queried echo answered)'] + ['(queried echo refused)'] * 3, trace
    assert sum(line.startswith('(answer echo ') for line in trace) == 1, trace
    assert interface.count('--- (echo $x $x)') == 1
    malformed = interface.replace('--- (echo $x $x)', '--- (echo $x ("Kind"))')
    assert malformed != interface
    result, trace = query(binary, work, "WrongOutput", malformed, good)
    assert result == ['(queried echo refused)'] and all(not line.startswith('(answer ') for line in trace), trace

    print("Authored hypothetical judgments, dependent beta and sorted query boundaries passed.")


if __name__ == "__main__":
    main()
