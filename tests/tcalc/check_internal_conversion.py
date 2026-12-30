#!/usr/bin/env python3
"""Check literal, listed and equational readings of the same compiled rules."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def check_returned_candidate(binary, work):
    """Emit A and inspect B. The conversion word and the listing record different evidence."""
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort In T)
(result-sort Test T)
(result-sort Done T)
(equation Alias (at T (A) = (B)))
(rewrite Emit (at T (In) ~> (A)))
(rewrite Expect (at T (Test) ~> (Done) (when (step T (In) (B)))))
"""
    listing = "(presentations same (show T (A) (B)) (show T (B) (A)))\n"

    def read(mode, goal, entries=listing, source=rules):
        path = work / f"return-{mode}.tcalc"
        path.write_text(source + (entries if mode == "presented" else "") + goal + "\n")
        return run(binary, "--lang", "tcalc", "--profile", f"internal={mode}", path).splitlines()

    goal = "(derivations T (Test) ~> (Done) (proofs 5))"
    [none] = read("presentation", goal)
    assert none.startswith("(derivations complete "), none
    for mode in ("presented", "equational"):
        [edge, status] = read(mode, goal)
        assert edge.startswith("(edge (prove ") and status.startswith("(derivations complete "), (edge, status)
        claim = edge[len("(edge "):-1]
        assert '(rewrite "Emit" (at) (A))' in claim, claim
        [checked] = read(mode, f"(check-proof {claim})")
        assert checked.startswith("(proof checked "), checked
        if mode == "equational":
            turn = '(forward "Alias" (at) (B))'
            assert turn in claim and "(step T (In) (B)" in claim, claim
            [bad] = read(mode, f"(check-proof {claim.replace(turn, '')})")
            # A different equation with the same endpoints gives a second word.
            [first, second, end] = read(mode, goal, source=rules + "(equation Parallel (at T (A) = (B)))\n")
            assert end.startswith("(derivations complete ") and first != second, (first, second, end)
            assert all(f'(forward "{name}"' in first + second for name in ("Alias", "Parallel"))
        else:
            assert "(listed (positions 0 0) (step T (In) (A)" in claim, claim
            [bad] = read(mode, f"(check-proof {claim})", "(presentations same)\n")
        assert bad.startswith("(proof invalid-witness "), bad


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
    check_returned_candidate(binary, work)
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
    # A conditional equation may use conversions established by other
    # rules. A literal rewrite still needs its own literal children.
    cases = work / "conditional.tcalc"
    driver = work / "conditions.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n{compile_theory(src, "Conditions", cases)}\n')
    assert run(binary, driver).splitlines() == ["true", '(compiled "Conditions" 16 0)']
    conditional = cases.read_text() + '(relation-table "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))'
    for head, law in [("UsesGood", "Granted"), ("ViaFact", "Given"),
                      ("UsesBad", "Denied"), ("BlockFact", "Shown")]:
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
    [small] = ask("UsesGood", "equational,budget=2", declarations=conditional)
    assert small.startswith("(proof unfinished "), small

    # The same child can justify a rewrite and the condition of a law.
    question = f'(step "Term" ("Ask") ("Done") {proofs["Ask"]})'
    literal_fire = '(step "Term" ("B") ("C") (witness (rewrite "Fire" (at) ("C"))))'
    assert question in proofs["UsesGood"] and literal_fire in proofs["UsesGood"]
    shared = proofs["UsesBad"]
    assert shared.count(question) == 2, shared
    reject("UsesBad", "missing-alias", '(forward "Alias" (at) ("B"))', '', conditional)
    direct = conditional + '\n(rewrite "Direct" (at "Term" ("Ask") ~> ("Done")))'
    actual = shared.replace(question, '(step "Term" ("Ask") ("Done") (witness (rewrite "Direct" (at) ("Done"))))')
    [correct] = ask("UsesBad", "equational", actual, direct, "-literal")
    assert correct.startswith("(proof checked "), correct
    # The tuple is still checked against the actual provider.
    fact = '(fact "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))'
    presented = f'(presented-fact {fact} {left} {right})'
    assert presented in proofs["Listed"] and fact in proofs["ViaFact"]
    assert presented in proofs["BlockFact"]
    reject("BlockFact", "literal-tuple", presented, fact, conditional)
    reject("BlockFact", "wrong-tuple", fact, fact.replace('("C")', '("D")'), conditional)
    # Check that an equation guard cannot authorize the same proof at
    # a subsequent literal rewrite, even when the child terms are shared.
    outer = conditional + '\n(rewrite "Outer" (at "Term" ("B") ~> ("Done") (when (step "Term" ("Ask") ("Done")))))'
    composed = f'(witness (forward "Denied" (at) ("B") (premises {question})) (rewrite "Outer" (at) ("Done") (premises {question})))'
    for mode, expected in [("presentation", "invalid-witness"), ("equational", "checked")]:
        [answer] = ask("Bad", mode, composed, outer, "-shared")
        assert answer.startswith(f"(proof {expected} "), answer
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
    check_recursion(binary, work, compiler, src)
    print("Conditional equations replay with finite evidence. Ungrounded recursion gives no equation.")


def check_recursion(binary, work, compiler, src):
    base, extended = work / "recursion.tcalc", work / "grounded.tcalc"
    driver = work / "recursive.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n' +
                      compile_theory(src, "Recursion", base) + "\n" +
                      compile_theory(src, "Grounded", extended) + "\n")
    compiled = run(binary, driver).splitlines()
    assert compiled == ["true", '(compiled "Recursion" 2 0)', '(compiled "Grounded" 3 0)'], compiled
    raw, grounded = base.read_text(), extended.read_text()
    goal = '(prove "T" ("P") = ("Base"))'

    def observe(label, program, mode, proof=None, claim=goal):
        where = write_goal(work, label, program, claim, proof)
        return run(binary, "--lang", "tcalc", "--profile", "internal=" + mode, where).splitlines()

    for mode in ("presentation", "equational"):
        [no] = observe("cycle-" + mode, raw, mode)
        assert no.startswith("(proof refused "), no
        proof, yes = observe("chain-" + mode, grounded, mode)
        assert yes.startswith("(proof proved "), yes
        assert all(f'"{name}"' in proof for name in ("ToP", "ToQ", "Finish", "Seed")), proof
        [ok] = observe("chain-replay-" + mode, grounded, mode, proof)
        assert ok.startswith("(proof checked "), ok
        [changed] = observe("chain-seed-" + mode, raw, mode, proof)
        assert changed.startswith("(proof invalid-witness "), changed
        [short] = observe("chain-short-" + mode, grounded, mode + ",budget=2")
        assert short.startswith("(proof unfinished "), short
        reverse = '(prove "T" ("Base") = ("P"))'
        back, yes = observe("reverse-chain-" + mode, grounded, mode, claim=reverse)
        assert yes.startswith("(proof proved ") and '"ToP"' in back, (yes, back)
        [ok] = observe("reverse-chain-replay-" + mode, grounded, mode, back, reverse)
        assert ok.startswith("(proof checked "), ok
        [bad] = observe("reverse-no-seed-" + mode, raw, mode, back, reverse)
        assert bad.startswith("(proof invalid-witness "), bad
    declarations = grounded.splitlines()
    sites = [i for i, line in enumerate(declarations) if line.startswith("(equation ")]
    assert len(sites) == 2, sites
    i, j = sites
    declarations[i], declarations[j] = declarations[j], declarations[i]
    reordered = "\n".join(declarations)
    [ok] = observe("reordered", reordered, "equational", proof)
    assert ok.startswith("(proof checked "), ok
    assert observe("reordered-search", reordered, "equational")[-1].startswith("(proof proved ")
    check_growth(binary, work, compiler, src)


def check_growth(binary, work, compiler, src):
    library = json.dumps(str(compiler.with_name("tcalc_gslt_stage_search.metta")))
    script = work / "growth.metta"
    setup = f'''!(import! &self {library})
(= (early) (stage {json.dumps(str(src))} "Recursion"))
(= (later) (stage {json.dumps(str(src))} ("Ground" "Recursion")))
(= (before) (at (early) "T" ("P")))
(= (after) (at (early) "T" ("Base")))
(= (visit 0) (some (probe (early) (via) (via))))
(= (visit 1) (some (probe (later) (via (grow "Ground")) (via (grow "Ground")))))
'''
    script.write_text(setup + '''
!(gslt:search-transform-stages visit (before) (after) LNil (rounds 0 0 10000))
!(gslt:search-transform-stages visit (before) (after) LNil (rounds 1 1 10000))
''')
    early, later = run(binary, script).splitlines()[1:]
    assert early == "(not-yet 1)", early
    assert later.startswith("(found (probe-at 1 ") and all(
        f'"{name}"' in later for name in ("reading.equality.forward.0.ToP",
                                         "reading.equality.forward.0.ToQ", "Seed", "Finish")), later
    damaged = later.replace('"Seed"', '"Finish"')
    script.write_text(setup + f'''
!(gslt:check-transform-stages visit (before) (after) {later} LNil 10000)
!(gslt:check-transform-stages visit (before) (after) {damaged} LNil 10000)
''')
    good, bad = run(binary, script).splitlines()[1:]
    assert good.startswith('(Ok (prove "T"') and bad.startswith("(gslt:invalid "), (good, bad)


if __name__ == "__main__":
    main()
