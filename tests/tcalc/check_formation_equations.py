#!/usr/bin/env python3
"""Exercise authored equations in the formation judgment's own fibres."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from check_declared_equations import write_goal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    opts = parser.parse_args()
    binary = opts.cetta.resolve(strict=True)
    work = opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("formation_equations.module").resolve(strict=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    opening = f'!(import! &self {json.dumps(str(library))})'
    base, extended, joined = (work / f"{name}.tcalc" for name in ("Base", "Extended", "Joined"))
    driver = work / "compile.metta"
    driver.write_text("\n".join([opening, compile_theory(source, "Base", base),
                                 compile_theory(source, "Extended", extended),
                                 compile_theory(source, "Joined", joined), ""]))
    compiled = run(binary, driver).splitlines()
    assert compiled[-3:] == ['(compiled "Base" 13 0)', '(compiled "Extended" 14 0)',
                             '(compiled "Joined" 16 0)'], compiled
    theory = base.read_text()
    assert '(infer "SameIndex"' in theory and '(equation "SameIndex"' not in theory
    assert '(telescope "Wrap"' in theory and '(congruence "Wrap"' not in theory
    result, trace = query(binary, work, "queries", theory,
                          '(derive convertible ("Left") ("Right") (out ("Here")))',
                          '(query convertible ("Other") ("Other") (out ("There")))',
                          '(query convertible ("Left") ("Other"))',
                          '(derive convertible ("Wrap" ("Left")) ("Wrap" ("Right")) (out ("Here")))',
                          '(derive convertible ("Right") ("Left") (out ("Here")))',
                          '(derive convertible ("Left") ("Alias") (out ("Here")))',
                          '(query convertible ("Right") ("Alias") (out ("Here")))')
    assert result == ['(queried convertible answered)', '(queried convertible answered)',
                      '(queried convertible refused)', '(queried convertible answered)',
                      '(queried convertible answered)', '(queried convertible answered)',
                      '(queried convertible refused)'], trace
    receipts = [line for line in trace if line.startswith("(derivation ")]
    assert len(receipts) == 4 and any('"SameIndex" (parents ' in line for line in trace), trace
    assert "(computed " in receipts[2] and '"Advance"' in receipts[2], receipts[2]
    assert "(parents 1 2 3 4)" in receipts[3], receipts[3]
    syntax = write_goal(work, "syntax", theory, '(prove "Expr" ("Left") = ("Right"))')
    assert run(binary, "--lang", "tcalc", syntax).strip().startswith("(proof refused ")
    driver = work / "route.metta"
    driver.write_text(f'''{opening}
(= (route) (gslt:compile-transform-route {json.dumps(str(source))} "Base" "Extend" LNil))
!(gslt:transport-transform-proof (route) {receipts[1]} "")
!(gslt:transport-transform-proof (route) {receipts[2]} "")
!(gslt:transport-transform-proof (route) {receipts[3]} "")
''')
    replayed = run(binary, driver).splitlines()
    assert all(result.startswith("(Transported (derivation ") for result in replayed[-3:]), replayed

    together = joined.read_text()
    names = re.findall(r'^\(infer "([^"]*SameIndex[^"]*)"', together, re.MULTILINE)
    assert len(set(names)) == len(names) == 2, together
    result, trace = query(binary, work, "joined-queries", together,
                          '(derive convertible ("Left") ("Right") (out ("Here")))',
                          '(derive signalEq ("Red") ("Green") (out ("Local")))')
    assert result == ['(queried convertible answered)', '(queried signalEq answered)'], trace
    assert all(any(f'"{name}" (parents ' in atom for atom in trace) for name in names), trace
    [original, other] = [atom for atom in trace if atom.startswith("(derivation ")]
    driver = work / "route-join.metta"
    driver.write_text(f'''{opening}
(= (route) (gslt:compile-transform-route {json.dumps(str(source))} "Base" "WithSignals" LNil))
!(gslt:transport-transform-proof (route) {receipts[1]} "")
!(gslt:transport-transform-proof (route) {other} "")
''')
    moved, refused = run(binary, driver).splitlines()[-2:]
    assert moved.startswith("(Transported (derivation "), (moved, refused)
    assert refused.startswith('(gslt:refused "the source derivation does not replay" '), refused
    [rechecked] = run(binary, "--lang", "tcalc", write_goal(
        work, "joined-replay", together, f'(read-judgment {original})')).strip().splitlines()
    assert rechecked.startswith("(judgment-proof checked "), rechecked

    print("Formation guards reject cross-index equations and keep the typed context and rule origin.")


if __name__ == "__main__":
    main()
