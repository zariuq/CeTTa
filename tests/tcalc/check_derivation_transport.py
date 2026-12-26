#!/usr/bin/env python3
"""Transport whole authored derivations across checked theory maps."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import refuses_calls, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]
    dependent = root / "tests/tcalc/logical_framework/dependent.module"
    collection = root / "tests/tcalc/collection_replacement.module"
    library = root / "lib/tcalc_gslt_transport.metta"
    opening = f'!(import! &self {json.dumps(str(library))})'
    compiler = work / "compile-derivations.metta"
    sources = (
        (dependent, "ComputingLF"), (dependent, "RelocatedProofs"), (dependent, "AnswersLF"),
        (collection, "BinaryProofs"),
    )
    compiler.write_text("\n".join([
        opening, *(compile_theory(path, name, work / f"{name}.tcalc") for path, name in sources), "",
    ]))
    compiled = run(binary, compiler).splitlines()
    assert compiled[1:] == ['(compiled "ComputingLF" 23 0)', '(compiled "RelocatedProofs" 24 0)',
                            '(compiled "AnswersLF" 35 0)', '(compiled "BinaryProofs" 2 3)'], compiled

    def derive(theory, request):
        query = work / f"derive-{theory}.tcalc"
        query.write_text((work / f"{theory}.tcalc").read_text() + f"\n(derive {request})\n")
        result = run(binary, "--lang", "tcalc", query).splitlines()
        assert result[-1].endswith(" answered)"), result
        return [line for line in result if line.startswith("(derivation ")]

    nat = '("Const" ("Nat"))'
    [original] = derive("ComputingLF", f'productConversion ("Pi" {nat} (a. ("AliasFamily" a))) '
                                      f'("Pi" {nat} (b. ("App" ("Const" ("Family")) b)))')
    open_answers = derive("AnswersLF", f'underAnswer ("Lam" {nat} (a. ("Choice" a)))')
    assert len(open_answers) == 2, open_answers
    one = '("Const" ("One"))'
    [shared] = derive("AnswersLF", f'twoAnswers ("Choice" {nat}) (out {one} {one})')
    claim = 'progresses ("Box" (a. ("P" ("P" ("Request" a) ("Empty")) ("Request" a)))) '
    claim += '("Box" (a. ("P" ("P" ("Reply" a) ("Empty")) ("Request" a))))'
    [packed] = derive("BinaryProofs", claim)

    relocated = (work / "RelocatedProofs.tcalc").read_text()
    raw = work / "without-transport.tcalc"
    raw.write_text(relocated + f"\n(read-judgment {original})\n")
    unrelocated = subprocess.run([binary, "--lang", "tcalc", raw], text=True, capture_output=True)
    assert unrelocated.returncode == 2 and "invalid derivation node" in unrelocated.stderr, unrelocated

    dependent_path, collection_path = map(lambda path: json.dumps(str(path)), (dependent, collection))
    refuses_calls(binary, work / "proof-call.metta", f'''{opening}
(= (route) (gslt:compile-transform-route {dependent_path} "ComputingLF" "RelocateProofs" LNil))''',
                  '(gslt:transport-transform-proof (route) (parse $record) "")', original, '(parents 2 9)')
    driver = work / "transport-derivations.metta"
    driver.write_text(f'''{opening}
(= (original) {original})
(= (first-route) (gslt:compile-transform-route {dependent_path} "ComputingLF" "RelocateProofs" LNil))
(= (answer-route) (gslt:compile-transform-route {dependent_path} "AnswersLF" "RelocateProofs" LNil))
(= (first-image) (gslt:transport-transform-proof (first-route) (original) ""))
!(first-image)
!(let* (((Transported $middle) (first-image))
        ($second (gslt:compile-transform-route {dependent_path} "RelocatedProofs" "RenameProofs" LNil))
        ($whole (gslt:compile-transform-route {dependent_path} "ComputingLF" "ProofRoute" LNil))
        ($direct (gslt:transport-transform-proof $whole (original) ""))
        ($composed (gslt:transport-transform-proof $second $middle "")))
   (composition (== $direct $composed) $direct))
!(gslt:transport-transform-proof (first-route) {original.replace('(parents 2 9)', '(parents 2)')} "")
!(gslt:transport-transform-proof (first-route) (original) "budget=2")
!(gslt:transport-transform-proof (answer-route) {open_answers[0]} "")
!(gslt:transport-transform-proof (answer-route) {open_answers[1]} "")
!(gslt:transport-transform-proof (answer-route) {shared} "")
!(gslt:transport-transform-proof
  (gslt:compile-transform-route {collection_path} "BinaryProofs" "OpenPacked" LNil) {packed} "")
''')
    result = run(binary, driver).splitlines()
    images = [line for line in result if line.startswith("(Transported ")]
    assert len(images) == 5, result
    image = images[0]
    assert '(hypothesis 0 3 (arguments @0)' in original and '(hypothesis 1 5 (arguments @0)' in image, image
    assert re.search(r'\(computed \(sequent 10 .*\) 21 \(scope', original), original
    assert re.search(r'\(computed \(sequent 12 .*\) 22 \(scope', image), image
    assert '(scope (sorts "Term") (lam (prove "Term"' in image and '("Const" ("Fibre")) @0' in image, image
    assert '(parents 2 9)' in original and '(parents 2 9)' in image, image
    checked = work / "transported.tcalc"
    checked.write_text(relocated + f"\n(read-judgment {image.removeprefix('(Transported ')[:-1]})\n")
    assert run(binary, "--lang", "tcalc", "--space-engine", "native", checked).startswith("(judgment-proof checked ")
    [composition] = [line for line in result if line.startswith("(composition ")]
    assert composition.startswith("(composition true (Transported ") and '("Const" ("IndexFamily"))' in composition, composition
    assert any(line.startswith('(gslt:refused "the source derivation does not replay"') for line in result), result
    assert any(line.startswith('(TransportPending source ') for line in result), result
    branches = images[1:3]
    assert all('(scope (sorts "Term") (lam (prove "Term"' in branch for branch in branches), branches
    for label in ('Keep', 'ChooseOne'):
        assert sum(f'(rewrite "{label}" (at)' in branch for branch in branches) == 1, branches
    repeated = re.search(r'\(parents (\d+) \1\)', shared)
    assert repeated and repeated[0] in images[3] and images[3].count('(computed ') == 1, images[3]
    assert '("Pool"' in images[4] and '(rewrite "Advance" (at (in ' in images[4], images[4]
    print("Whole derivations transport by origin, compose, and replay through constructor packing.")


if __name__ == "__main__":
    main()
