#!/usr/bin/env python3
"""Check definition, installation and use of directed rewrites in both dialects."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests/tcalc'))
from check_space_program import compile_module
from check_transform_corpus import compiler_input


def call(binary, language, path):
    p = subprocess.run([binary, "--lang", language, path], cwd=ROOT, capture_output=True, text=True)
    if p.returncode or p.stderr or not p.stdout:
        raise AssertionError((path, p.returncode, p.stdout[-500:], p.stderr[-500:]))
    return p.stdout


def compile_direct(binary, language, folder, module):
    source = ROOT / module
    driver = folder / (source.stem + ".metta")
    program = folder / (source.stem + ".tcalc")
    paths = f"(LCons {json.dumps(str(source.parent))} LNil)"
    driver.write_text(compiler_input(source, "", paths, "()", "()", program))
    reply = call(binary, language, driver)
    assert "(compiled " in reply and program.is_file(), (driver, reply)
    return program.read_text()


def generated_words(binary, language, folder):
    """A late receiver observes the beta answer of an already compiled strategy."""
    compiler = ROOT / "lib/tcalc_gslt_local_words.metta"
    document = ROOT / "tests/tcalc/modules/cek/LocalEvaluationWords.module"
    driver = folder / "compile-words.metta"
    target = folder / "words.tcalc"
    driver.write_text(f'''!(import! &self {json.dumps(str(compiler))})
!(case (tcalc:word-generate {json.dumps(str(document))} "calculus.Lambda" LNil (strategy "ByName") "Term")
   (((tcalc:word-generated $lang $key $sort $code) (fs:write {json.dumps(str(target))} $code))
    ($bad $bad)))
''')
    call(binary, language, driver)
    words = target.read_text()
    assert "(transform words.contract " in words and "(await " not in words
    redex = '(ap "App" (cell (ap "Lam" (cell (lam none (bv z)) nil)) (cell (fv "a") nil)))'
    seed = f'(space set) (step every) (w-eval "ByName" {redex} halt (s z) nil) (start)'
    clauses = ('(take (launch)) (read (w-done (fv $x) (cell $event nil))) '
               '(make (opened $x) (w-eval "ByName" (fv "b") halt z nil))')
    receiver = f"(await {clauses})"

    def run(name, late, fixed=""):
        source = folder / (name + ".tcalc")
        delivery = ('(transform send (take (start)) (read (w-done (fv "a") (cell $step nil))) '
                    f'(make (launch) {late}))')
        source.write_text("\n".join((words, seed, fixed, delivery)))
        result = call(binary, "tcalc", source)
        assert "(finished true)" in result and "(cycle false)" in result, result[-400:]
        [outcome] = (line for line in result.splitlines() if line.startswith("(outcome "))
        assert f'(w-done (fv "a") (cell {redex} nil))' in outcome, outcome
        return outcome

    reference = run("fixed", "", f"(transform follow {clauses})")
    assert '(opened "a")' in reference and '(w-done (fv "b") nil)' in reference
    assert run("late", receiver) == reference
    inert = run("quoted", f"(@ {receiver})")
    assert '(w-done (fv "b") nil)' not in inert and "(launch)" in inert
    return words


def checks(binary, language, folder):
    folder.mkdir(parents=True, exist_ok=True)

    def run(program, term, expected):
        path = folder / "test.tcalc"
        path.write_text(program + "\n" + term + "\n")
        result = call(binary, "tcalc", path)
        assert expected in result and "(finished false)" not in result, (term, result[-720:])
        return result

    # A reaction puts the term itself in the space. The second step is
    # not supplied by an extra rewrite hidden in the source.
    source = ROOT / "examples/ActingRewrites.module"
    texts = []
    for key in ("A", "B"):
        out = folder / f"permit-{key}.tcalc"
        term = '{"Submit"("A","Water","Tea"), "Permit"("' + key + '"), "Water", "Water"}'
        status = compile_module(binary, language, "reflective", source, out, terms=[term])
        assert status == "OK", status
        text = out.read_text()
        assert text.count("(transform ") == 1 and "(make (~> $a $b))" in text, text
        expected = ("(outcome (Tea) (Tea) (~> (Water) (Tea)))" if key == "A" else
                    "(outcome (Permit (B)) (Submit (A) (Water) (Tea)) (Water) (Water))")
        run(text, "", expected)
        texts.append(text)

    direct = compile_direct(binary, language, folder, source)
    code = '("~>" ("Water") ("Tea"))'
    proof = '(prove "Atom" ("Water") ~> ("Tea"))'
    result = run(direct, code + " " + proof, "(proof proved ")
    witness, = (s for s in result.splitlines() if s.startswith("(witness "))
    replay = f'(read-proof "Atom" ("Water") ~> ("Tea") {witness})'
    run(direct, code + " " + replay, "(proof checked ")
    run(direct, replay, "(proof invalid-witness ")
    run(direct, code + " " + replay.replace(witness, witness.replace('"Tea"', '"Water"')), "(proof invalid-witness ")
    run(direct, code + ' (prove "Atom" ("Tea") ~> ("Water"))', "(proof refused ")
    run(direct, '("~>" ("A") ("Tea")) ("A")', '(outcome ("A") ("~>" ("A") ("Tea")))')
    run(direct, '(x. ("~>" ("Submit" ("A") x ("Tea")) x)) ("Submit" ("A") ("Water") ("Tea"))',
        '(outcome ("Water") (x. ("~>" ("Submit" ("A") x ("Tea")) x)))')

    # A definition has both an observable list structure and an action.
    pe = compile_direct(binary, language, folder, "langdef/definitions/ho/PeTTaRewrites.module")
    a = '("Basic" ("Nil"))'
    b = f'("Cons" {a} {a})'
    eq = f'("One" ("Cons" ("Basic" ("Place" ("Word" ("=")))) ("Cons" {a} ("Cons" {b} {a}))))'
    term = f'("~>" {a} {b})'
    run(pe, f'(prove "Entry" {eq} = {term})', "(proof proved ")
    run(pe, f'(prove "Entry" {eq} = ("~>" {a} {a}))', "(proof refused ")
    for spelling in (eq, term):
        run(pe, f'{spelling} {a}', f'(outcome {b} {eq})')
    run(pe, eq.replace('"="', '"let"') + f' (prove "Atom" {a} ~> {b})', "(proof refused ")

    # The source of a declaration alone grants nothing. The actual
    # checker must establish keeps at the proposed definition.
    dk = compile_direct(binary, language, folder, "langdef/dedukti/DeduktiInstallation.module")
    x, y = ('((Free "Expr") "' + n + '")' for n in ("a", "b"))
    declarations = (f'(infer A --- (declared {x} ("Sort" ("Type"))))\n'
                    f'(infer B --- (declared {y} ("Sort" ("Type"))))\n')
    permitted = declarations + f'(infer Def --- (definable {x}))\n'
    candidate = f'("Arrow" {x} {y})'
    checked = f'("~>" {x} {y})'
    query = f'(query keeps {candidate} ("Nothing") ("Nothing"))'
    run(dk, declarations + query, "(queried keeps refused)")
    run(dk, permitted + query, "(queried keeps answered)")
    run(dk, permitted + f'(query keeps ("Arrow" {y} {x}) ("Nothing") ("Nothing"))', "(queried keeps refused)")
    run(dk, permitted + f'(prove "Declaration" ("Submit" {candidate}) ~> {checked})', "(proof proved ")
    run(dk, permitted + f'{checked} (prove "Expr" {x} ~> {y})', "(proof proved ")
    run(dk, '(query publish ("Variable" (x. ("Arrow" x x))))',
        '(answer publish (arguments ("Bind" (x. ("~>" x x))))')
    return [*texts, direct, pe, dk, generated_words(binary, language, folder)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    programs = {}
    for language in ("petta", "he"):
        programs[language] = checks(args.binary.resolve(strict=True), language, args.work.resolve() / language)
        print(language, "passed installation, scope, removal, replay and typed controls", flush=True)
    assert programs["petta"] == programs["he"], "the two readers emitted different programs"


if __name__ == "__main__":
    main()
