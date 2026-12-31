#!/usr/bin/env python3
"""Exercise authored equations in the formation judgment's own fibres."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from check_declared_equations import write_goal


def check_indexed_carriers(binary, work, opening):
    """One position admits several heads. Proofs select them independently."""
    source = Path(__file__).with_name("indexed_carriers.module").resolve(strict=True)
    base, extended = (work / f"carriers-{name}.tcalc" for name in ("Syntax", "Extended"))
    reuse = work / "carriers-reuse.tcalc"
    # An element of another sort fits none of the constructors.
    foreign = work / "carriers-foreign.module"
    text = source.read_text()
    assert text.count("in {givenItem([x])}") == 1
    foreign.write_text(text.replace("in {givenItem([x])}", 'in {givenItem(["Here"])}'))
    driver = work / "carriers.metta"
    driver.write_text("\n".join([opening, compile_theory(source, "", base),
                                 compile_theory(source, "Extended", extended),
                                 compile_theory(source, "Reuse", reuse),
                                 compile_theory(foreign, "Syntax", work / "carriers-foreign.tcalc"), ""]))
    compiled = run(binary, driver).splitlines()
    assert compiled[-4:-1] == ['(compiled "" 15 0)', '(compiled "Extended" 17 0)',
                               '(compiled "Reuse" 18 0)'], compiled
    assert compiled[-1].startswith('(gslt:invalid "a judgment argument has the wrong sort" '), compiled

    def readings(file, colors):
        program = file.read_text()
        n = len(colors)
        # Give and Under see two constructors. Grow and Trim also see Green.
        # Only Grow names its left endpoint, so it may cross constructors.
        assert program.count('(infer "Grow"') == 3 and '(equation "Grow"' not in program
        assert program.count('(infer "Trim"') == 3 and program.count('(equation "Trim"') == 1
        for line in program.splitlines():
            if line.startswith('(infer "Trim"'):
                assert sum(f'("{c}"' in line for c in (*colors, "Green")) == 1, line
            if line.startswith("(infer "):
                assert '"Gold"' not in line, line
        assert program.count("(infer Under ") == n * n and program.count("(infer Give ") == n
        result, trace = query(
            binary, work, file.stem, program,
            '(derive (both))', '(derive (underScope) (proofs 3))',
            '(derive conv ("Blue" ("First")) ("Red" ("First") ("First")) (out ("Here")))',
            '(query conv ("Blue" ("First")) ("Red" ("First") ("First")) (out ("There")))',
            '(query conv ("Red" ("First")) ("Blue" ("First") ("First")) (out ("Here")))')
        assert result == ['(queried both answered)', '(queried underScope answered)',
                          '(queried conv answered)', '(queried conv refused)', '(queried conv refused)'], trace
        assert f"(proofs underScope complete (rank 3) (count {n}))" in trace, trace
        for status, goal in (
            ("proved", '(prove (Vec "A") ((Vec "A") ("First") ("First") ("First")) = ((Vec "A") ("First")))'),
            ("refused", '(prove "A" ("Blue" ("First")) = ("Red" ("First") ("First")))'),
        ):
            _, proof = query(binary, work, f"{file.stem}-{status}", program, goal)
            assert proof[-1].startswith(f"(proof {status} "), proof
        pair, *locals_, law = [x for x in trace if x.startswith("(derivation ")]
        assert len(locals_) == n and "(parents 1 2)" in pair and "(parents 1 2)" in law, trace
        selected = {}
        for receipt in locals_:
            [head] = [color for color in colors if f'("{color}" @' in receipt]
            assert "(hypothesis " in receipt and head not in selected, receipt
            selected[head] = receipt
        return [pair, *(selected[c] for c in colors), law]

    original = readings(base, ("Red", "Blue"))
    target = readings(extended, ("Red", "Blue"))

    def sites(proof):
        return [int(i) for i in re.findall(r"\) (\d+) \(fresh ", proof)]

    # A single proof uses two views of Grow, sharing its first diagonal.
    program = reuse.read_text()
    [answer], trace = query(binary, work, "carriers-mixed", program, "(derive (mixed))")
    assert answer == "(queried mixed answered)", trace
    [receipt] = [x for x in trace if x.startswith("(derivation ")]
    names = re.findall(r"^\(infer (\S+)", program, re.M)
    positions = [site for site in sites(receipt) if names[site] == '"Grow"']
    assert len(set(positions)) == len(positions) == 2, receipt
    assert "(parents 1 2)" in receipt and "(parents 1 4)" in receipt and "(parents 3 5)" in receipt
    wrong = receipt.replace(f") {positions[1]} (fresh ", f") {positions[0]} (fresh ")
    for i, proof in enumerate([receipt, wrong, receipt.replace("(parents 3 5)", "(parents 5 3)")]):
        _, [result] = query(binary, work, f"carriers-mixed-{i}", program, f"(read-judgment {proof})")
        expected = "invalid" if i else "checked "
        assert result.startswith(f"(judgment-proof {expected}"), result

    # A new clause at the front moves every incoming proof to another ordinal.
    expected = target
    assert all(sites(x)[-1] != sites(y)[-1] for x, y in zip(original, expected, strict=True))
    wrong = original[1].replace('("Red" @', '("Blue" @')
    assert wrong != original[1]
    driver.write_text("\n".join([
        opening, f'(= (route) (gslt:compile-transform-route {json.dumps(str(source))} "Syntax" "Add" LNil))',
        *(f'!(gslt:transport-transform-proof (route) {proof} "")' for proof in (*original, wrong)), ""]))
    _, *images, rejected = run(binary, driver).splitlines()
    assert rejected.startswith('(gslt:invalid "the source derivation does not replay"'), rejected
    for image, destination in zip(images, expected, strict=True):
        assert image.startswith("(Transported (derivation "), image
        assert sites(image) == sites(destination), (image, destination)
    commands = [f"(read-judgment {image.removeprefix('(Transported ')[:-1]})" for image in images]
    commands.append(f"(read-judgment {original[-1]})")
    for i, command in enumerate(commands):
        _, [result] = query(binary, work, f"carriers-replay-{i}", extended.read_text(), command)
        expected = "invalid" if i == len(images) else "checked "
        assert result.startswith(f"(judgment-proof {expected}"), result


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
    assert refused.startswith('(gslt:invalid "the source derivation does not replay" '), refused
    [rechecked] = run(binary, "--lang", "tcalc", write_goal(
        work, "joined-replay", together, f'(read-judgment {original})')).strip().splitlines()
    assert rechecked.startswith("(judgment-proof checked "), rechecked

    check_indexed_carriers(binary, work, opening)
    print("Formation guards retain both indices, alternatives and local hypotheses through extension.")


if __name__ == "__main__":
    main()
