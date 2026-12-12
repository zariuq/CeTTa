#!/usr/bin/env python3
"""Check literal, listed and equational readings of the same compiled rules."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def check_choices(ask, theory):
    # B is available twice at A. The provider returns B and C, each
    # with a first alternative that fails the enclosing rule.
    cases = '''(presentations same
      (show "Term" ("A") ("E") ("B"))
      (show "Term" ("A") ("B"))
      (show "Term" ("B") ("E") ("A"))
      (show "Term" ("C") ("D"))
      (show "Ticket" ("Receipt") ("Accepted"))
      (scope (sorts "Term") (x. (show "Term" ("Up" x) ("Down" x)))))'''

    def run_case(head, proof=None, listing=cases, tag=""):
        return ask(head, "presented", proof, theory + "\n" + listing, tag)

    def expect(head, proof, tag, status="invalid-witness", listing=cases):
        [response] = run_case(head, proof, listing, "-" + tag)
        assert response.startswith(f"(proof {status} "), (head, tag, response)

    receipts = {}
    for head, evidence in [("Both", '(step "Term" ("B") ("C")'),
                           ("Listed", '(fact "allowed"'),
                           ("Under", '(scope (sorts "Term") (lam (step'),
                           ("Different", '(step (sorts "Term" "Ticket")')]:
        proof, result = run_case(head)
        receipts[head] = proof
        indices = '0 0' if head == "Under" else '1 0'
        assert f"(listed (positions {indices}) {evidence}" in proof, proof
        assert result.startswith("(proof proved "), result
        expect(head, proof, "ok", "checked")
        for mode in ("presentation", "equational"):
            [changed] = ask(head, mode, proof, theory, "-policy")
            assert changed.startswith("(proof invalid-witness "), (mode, changed)
        for index, wrong in enumerate(["0", "0 0 0", "1 -1", "1 1", "9 0", "1 wrong"]):
            expect(head, proof.replace(f"(positions {indices})", f"(positions {wrong})"), str(index))
    for head in ("Both", "Listed"):
        expect(head, receipts[head].replace("positions 1 0", "positions 0 0"), "first")
    proof = receipts["Both"]
    expect("Both", proof.replace("positions 1 0", "positions 2 0"), "repeated", "checked")
    expect("Both", proof.replace('"Fire"', '"Finish"'), "raw-child")
    expect("Both", proof, "reordered", listing=cases.replace('("E") ("B")', '("B") ("E")'))
    expect("Under", receipts["Under"], "alpha", "checked", cases.replace("x.", "u.").replace(" x)", " u)"))
    expect("Under", receipts["Under"], "lost-owner", listing=cases.replace('("Down" x)', '("Down" ("A"))'))
    for head in ("Ask", "Pure", "Twice", "Literal"):
        [result] = run_case(head)
        assert result.startswith("(proof refused "), (head, result)
    # A list can suppress all answers. Chaining listings is not a step.
    for tag, listing in [
        ("none", "(presentations empty)"),
        ("skip", '(presentations same (show "Term" ("B")))'),
        ("chain", '(presentations same (show "Term" ("A") ("E")) (show "Term" ("E") ("B")))'),
    ]:
        [result] = run_case("Ask" if tag == "chain" else "Literal", listing=listing, tag="-" + tag)
        assert result.startswith("(proof refused "), (tag, result)
    [small] = ask("Both", "presented,budget=2", declarations=theory + "\n" + cases)
    assert small.startswith("(proof unfinished "), small


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    opts = parser.parse_args()
    binary, work = opts.cetta.resolve(strict=True), opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    src = Path(__file__).with_name("internal_conversion.module").resolve(strict=True)
    compiler = src.parents[2] / "lib/tcalc_gslt_transform.metta"
    driver = work / "compile.metta"
    dest = work / "rules.tcalc"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n{compile_theory(src, "", dest)}\n')
    output = run(binary, driver).splitlines()
    assert output == ["true", '(compiled "" 12 0)'], output
    theory = dest.read_text() + '(relation-table "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))'

    def ask(head, mode="", proof=None, declarations=theory, tag=""):
        claim = f'(prove "Term" ("{head}") ~> ("Done"))'
        prefix = f"{head}-{mode or 'default'}" + ("-replay" if proof else "") + tag
        path = write_goal(work, prefix, declarations, claim, proof)
        profile = ["--profile", f"internal={mode}"] if mode else []
        return run(binary, "--lang", "tcalc", *profile, path).splitlines()

    check_choices(ask, theory)
    proofs = {}
    for head, labels in {
        "Literal": ['"Fire"'],
        "Ask": ['"Alias"', '"Fire"'],
        "Both": ['"Alias"', '"Fire"', '"Result"'],
        "Under": ['(scope ', '"Move"', '"Child"'],
        "Different": ['(sorts "Term" "Ticket")', '"Alias"', '"Issue"', '"Accept"'],
        "Listed": ['(presented-fact ', '(fact "allowed"', '"Alias"', '"Result"'],
    }.items():
        literal = ask(head)
        assert literal == ask(head, "presentation")
        if head == "Literal":
            assert literal[-1].startswith("(proof proved "), literal
        else:
            assert literal[-1].startswith("(proof refused "), (head, literal)
        result = ask(head, "equational")
        assert result[-1].startswith("(proof proved "), (head, result)
        proof, _ = result
        proofs[head] = proof
        pos = 0
        for label in labels:
            pos = proof.index(label, pos) + len(label)
        [checked] = ask(head, "equational", proof)
        assert checked.startswith("(proof checked "), (head, proof, checked)
        [replayed] = ask(head, "presentation", proof)
        expected = "checked" if head == "Literal" else "invalid-witness"
        assert replayed.startswith(f"(proof {expected} "), (head, replayed)

    for name in ("Pure", "Twice"):
        [refused] = ask(name, "equational")
        assert refused.startswith("(proof refused "), (name, refused)

    def reject(name, tag, old, new, declarations=theory):
        assert old in proofs[name], (old, proofs[name])
        changed = proofs[name].replace(old, new, 1)
        [result] = ask(name, "equational", changed, declarations, "-" + tag)
        assert result.startswith("(proof invalid-witness "), (name, tag, result)

    reject("Both", "missing-input", '(forward "Alias" (at) ("B")) ', '')
    reject("Both", "missing-return", ' (forward "Result" (at) ("D"))', '')
    reject("Under", "wrong-local", '("Down" ^0)', '("Down" ("A"))')
    reject("Different", "wrong-sort", '(sorts "Term" "Ticket")', '"Term"')
    reject("Listed", "wrong-tuple", '(tuple ("B") ("C"))', '(tuple ("A") ("C"))')
    # The second proof is valid by itself. It starts at the wrong
    # field and cannot justify the changed first element of the tuple.
    left = '(prove "Term" ("B") = ("A") (witness (reverse "Alias" (at) ("A"))))'
    right = '(prove "Term" ("C") = ("D") (witness (forward "Result" (at) ("D"))))'
    reject("Listed", "wrong-start", left, '(prove "Term" ("A") = ("A") (witness))')
    reject("Listed", "missing-field", right, '')
    reject("Listed", "exchanged", left + " " + right, right + " " + left)
    [missing] = ask("Listed", "equational", declarations=dest.read_text(), tag="-missing")
    assert missing.startswith("(proof unfinished "), missing
    [no_fact] = ask("Listed", "equational", declarations=theory.replace(' (tuple ("B") ("C"))', ''), tag="-empty")
    assert no_fact.startswith("(proof refused "), no_fact
    [short] = ask("Both", "equational,budget=2")
    assert short.startswith("(proof unfinished "), short
    # Equation premises always use the literal relation. A rewrite may
    # still ask for a child modulo those same conditional equations.
    cases = work / "conditional.tcalc"
    driver = work / "conditions.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n{compile_theory(src, "Conditions", cases)}\n')
    assert run(binary, driver).splitlines() == ["true", '(compiled "Conditions" 16 0)']
    conditional = cases.read_text() + '(relation-table "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))'
    for head, law in [("UsesGood", "Granted"), ("ViaFact", "Given")]:
        default = ask(head, declarations=conditional)
        assert default == ask(head, "presentation", declarations=conditional)
        assert default[-1].startswith("(proof refused "), default
        witness, result = ask(head, "equational", declarations=conditional)
        assert result.startswith("(proof proved ") and f'"{law}"' in witness, (head, witness, result)
        proofs[head] = witness
        [checked] = ask(head, "equational", witness, conditional)
        assert checked.startswith("(proof checked "), checked
        [literal] = ask(head, "presentation", witness, conditional)
        assert literal.startswith("(proof invalid-witness "), literal
    for head in ("UsesBad", "BlockFact"):
        [miss] = ask(head, "equational", declarations=conditional)
        assert miss.startswith("(proof refused "), miss
    [small] = ask("UsesGood", "equational,budget=2", declarations=conditional)
    assert small.startswith("(proof unfinished "), small

    # Ask ~> Done succeeds as a rewrite premise. Its proof uses Alias.
    # Reuse the identical child as the guard of Denied. Replaying a shared
    # term by identity alone would incorrectly accept this proof.
    question = f'(step "Term" ("Ask") ("Done") {proofs["Ask"]})'
    literal_fire = '(step "Term" ("B") ("C") (witness (rewrite "Fire" (at) ("C"))))'
    assert question in proofs["UsesGood"] and literal_fire in proofs["UsesGood"]
    invalid = proofs["UsesGood"].replace('"Through"', '"Circular"').replace('"Granted"', '"Denied"')
    invalid = invalid.replace('("Good")', '("Bad")').replace(literal_fire, question)
    assert invalid.count(question) == 2, invalid
    [wrong] = ask("UsesBad", "equational", invalid, conditional, "-shared")
    assert wrong.startswith("(proof invalid-witness "), wrong
    # Changing only that guard to a literal proof makes the very same
    # two uses of Ask valid under both readings.
    direct = conditional + '\n(rewrite "Direct" (at "Term" ("Ask") ~> ("Done")))'
    actual = invalid.replace(question, '(step "Term" ("Ask") ("Done") (witness (rewrite "Direct" (at) ("Done"))))')
    [correct] = ask("UsesBad", "equational", actual, direct, "-literal")
    assert correct.startswith("(proof checked "), correct
    # The converted tuple can establish Listed as a rewrite. A condition
    # on the very same relation must use the tuple as returned.
    fact = '(fact "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))'
    presented = f'(presented-fact {fact} {left} {right})'
    assert presented in proofs["Listed"] and fact in proofs["ViaFact"]
    wrong_fact = (proofs["ViaFact"].replace('"GivenStep"', '"ShownStep"')
                  .replace('"GoodFact"', '"BadFact"').replace('"Given"', '"Shown"')
                  .replace(fact, presented))
    [changed] = ask("BlockFact", "equational", wrong_fact, conditional, "-presented")
    assert changed.startswith("(proof invalid-witness "), changed
    # Literal and converted reads can also coincide. The reverse
    # application of Granted still needs a genuine literal child.
    backward = write_goal(work, "reverse", conditional, '(prove "Term" ("B") = ("Good"))')
    proof, proved = run(binary, "--lang", "tcalc", "--profile", "internal=equational", backward).splitlines()
    assert '"Granted"' in proof and literal_fire in proof and proved.startswith("(proof proved "), proof
    for mode in ("presentation", "equational"):
        step = write_goal(work, "reverse-" + mode, conditional, '(prove "Term" ("B") = ("Good"))', proof)
        assert run(binary, "--lang", "tcalc", "--profile", "internal=" + mode, step).startswith("(proof checked ")
    path = write_goal(work, "conditional-options", conditional, '(prove "Term" ("Ask") ~> ("Done"))')
    for profile, reason in (("internal=presentation,internal=equational", "internal"),
                            ("internal=other", "internal")):
        result = subprocess.run([binary, "--lang", "tcalc", "--profile", profile, path],
                                capture_output=True, text=True)
        assert result.returncode == 2 and reason in result.stderr, result

    for tag, listing, reason in [
        ("missing", "", "needs a presentations declaration"),
        ("bad", "(presentations other)", "expected one"),
        ("duplicate", "(presentations same) (presentations empty)", "expected one"),
        ("sort", '(presentations same (show "Term" ("A") ("Receipt")))', "one sort"),
        ("under", '(presentations empty (scope (sorts "Ticket") (x. (show "Term" ("A") x))))', "one sort"),
    ]:
        path = write_goal(work, "malformed-" + tag, theory + "\n" + listing, '(prove "Term" ("A") ~> ("C"))')
        result = subprocess.run([binary, "--lang", "tcalc", "--profile", "internal=presented", path],
                                capture_output=True, text=True)
        assert result.returncode == 2 and reason in result.stderr, (tag, result)
    print("Listed and equational calls replay. Conditional equations keep literal step and relation premises.")


if __name__ == "__main__":
    main()
