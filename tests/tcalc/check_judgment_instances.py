#!/usr/bin/env python3
"""Check positive search, negative judgments and replay at the same scope."""

import argparse
from pathlib import Path

from check_contextual_gslt import run


BINDERS = """(native-binder lam)
(telescope A (result Point))
(mode copy (in $v) (out $w) (sorts Point Point))
(mode token (in $v) (sorts Point))
(family local token)
(mode emit (in) (out $w) (sorts Point))
(infer Id (($v Point)) --- (copy $v $v))
(infer Choose (($w Point)) --- (emit $w))
(mode under (in))
(mode traverse (in))
(mode outer (in))
(mode separate (in))
(mode across (in))
(mode outside (in))
(mode localFamily (in))
(infer Later
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $v) (check (= $v $b)))
  --- (under))
(infer Listed
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (with (local $b) (emit $y)) (check (= $y $b)))
  --- (traverse))
(infer Common
  (fresh ($u Point)
    (fresh ($a Point) (copy $u $v))
    (fresh ($b Point) (copy $v $u)))
  --- (outer))
(infer Names
  (fresh ($a Point) (copy $a $q))
  (fresh ($a Point) (copy $a $u) (check (= $u $a)))
  --- (separate))
(infer Wrong
  (fresh ($a Point) (copy $a $q))
  (fresh ($b Point) (copy $q $b))
  --- (across))
(infer Leak (($w Point))
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $w))
  --- (outside))
(infer Family
  (fresh ($u Point)
    (fresh ($a Point) (copy $a $a))
    (fresh ($b Point)
      (fresh ($v Point) (copy $v ($f $v)))
      (fresh ($w Point) (copy ($f $w) $w))))
  --- (localFamily))
"""

GUARDS = """(native-binder lam)
(telescope A (result Point))
(telescope B (result Point))
(telescope Box (Pi Point (x. (result Boxed))))
(telescope Pair (Pi Point (x. (Pi Point (y. (result Points))))))
(mode p (in) (sorts))
(mode np (in) (sorts))
(infer NotP (absent (p)) --- (np))
(admit StoreNegative (read (fireNegative)) (absent (p)) --- Negative)
(admit StorePositive (read (firePositive)) (p) --- Positive)
"""

# An unknown can occur directly, as the body of a parameter, or in one
# field of a guard. A checked instance supplies each missing value.
BODIES = (
    "(($x Point)) (check (= $x A))",
    "(($f (Arrow Point Point))) (check (= ($f A) A))",
    "(($x Boxed)) (= $x (Box $y)) (check (= $x (Box A)))",
    "(($f (Arrow Point Point))) (= $f (x. $y)) (check (= ($f A) A))",
    "(($x Point)) (check (= (Pair $y $x) (Pair A A)))",
    "(check (= $y A))",
    "(check (/= $y A))",
    "(($x Point)) (check (= (Pair $x $y) (Pair A A)))",
    "(($x Point)) (= $x $y) (check (= $y A))",
)

UNRESOLVED = """(native-binder lam)
(telescope A (result Point))
(mode first (in))
(mode second (in))
(mode through (in))
(mode root (in))
(mode apply (in $v) (sorts Point))
(infer First --- (first))
(infer Second (first) --- (second))
(infer App ($v) --- (apply $v))
(infer Open (fresh $f (apply (@apply $f A))) --- (through))
(infer Known (second) --- (through))
(infer Root (through) --- (root))
"""


OPEN = """(native-binder lam)
(telescope Z (result Nat))
(telescope S (Pi Nat (v. (result Nat))))
(mode nat (in 0) (telescope (Pi Nat (v. (result Claim)))))
(mode ok (in 0) (telescope (Pi Nat (v. (result Claim)))))
(family local nat)
(infer FromNat (nat $x) --- (ok $x))
"""

JOINT = """(native-binder lam)
(telescope A (result Point))
(mode first (in))
(mode second (in))
(mode through (in))
(mode root (in))
(mode function (in $v) (sorts (Arrow Point Point)))
(mode apply (in $v) (sorts Point))
(infer First --- (first))
(infer Second (first) --- (second))
(infer App ($v) --- (apply $v))
(infer Function ($v) --- (function $v))
(infer Joint (fresh $f (apply (@apply $f A)) (function $f)) --- (through))

(infer Root (through) --- (root))
"""

ALTERNATIVES = """(native-binder lam)
(telescope A (result Point))
(mode seen (in $v))
(mode point (in $v) (sorts Point))
(mode function (in $v) (sorts (Arrow Point Point)))
(mode root (in))
(infer Object ($v) --- (point $v))
(infer Function ($v) --- (function $v))
(infer AsObject (point $v) --- (seen $v))
(infer AsFunction (function $v) --- (seen $v))
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def evaluate(label, source, goals, budget=14000):
        path = work / f"{label}.tcalc"
        path.write_text(f"{source}\n{goals}\n")
        return run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", path).splitlines()

    def prove(label, source, claim, hints=""):
        answers = evaluate(label, source, f"(derive ({claim}){hints})")
        assert answers[-1] == f"(queried {claim.split()[0]} answered)", (label, answers[-4:])
        [receipt] = [line for line in answers if line.startswith("(derivation ")]
        checked = evaluate(f"{label}-replay", source, f"(read-judgment {receipt} (conclusion ({claim})))")
        assert checked[0].startswith("(judgment-proof checked "), (label, receipt, checked)
        return receipt

    # A finite miss does not establish that a positive instance cannot
    # exist. Check the same question through a negative rule and a write.
    for i, body in enumerate(BODIES):
        source = GUARDS + f"(infer Instance {body} --- (p))"
        proof = prove(f"guard-{i}", source, "p")
        assert "(instance " in proof
        result = evaluate(f"absence-{i}", source,
                          "(query (p))\n(derive (np))\n(fire firePositive)\n(fire fireNegative)")
        assert result == ["(queried p undecided)", "(queried np undecided)",
                          "(fired firePositive undecided)", "(fired fireNegative undecided)"], (i, result)
        # Replacing the guard by a closed false test justifies the
        # negative judgment. It cannot be cited in the original theory.
        closed = GUARDS + "(infer Impossible (check (= A B)) --- (p))"
        if not i:
            absence = prove("closed-absence", closed, "np")
            writes = evaluate("closed-write", closed, "(fire fireNegative)")
            assert "(published Negative)" in writes, writes
        replay = evaluate(f"absence-{i}-replay", source, f"(read-judgment {absence})")
        assert replay == ["(judgment-proof undecided)"], (i, replay)

    # In a later sibling, an existential answer can use this sibling's
    # fresh name. A shared variable can use only their common ancestors.
    for name in ("under", "traverse", "outer", "separate", "localFamily"):
        proof = prove(name, BINDERS, name)
        if name == "traverse":
            original = '(instance 1 ("w" @1))'
            assert original in proof
            forged = proof.replace(original, '(instance 1 ("w" @0))')
            assert evaluate("sibling-forgery", BINDERS, f"(read-judgment {forged})") == [
                "(judgment-proof invalid)"]
    for name in ("across", "outside"):
        result = evaluate(name, BINDERS, f"(derive ({name}))")
        assert result[-1] == f"(queried {name} refused)", result

    # An unformed earlier proof cannot take the place of a later
    # well-formed one, even if the answer contains no parameters.
    for i, hints in enumerate(("", " (suggest A)")):
        proof = prove(f"later-{i}", UNRESOLVED, "root", hints)
        assert "(parents 1)" in proof and "(parents 2)" in proof
    # A later premise can supply the type needed to check an earlier use.
    # Neither a provisional proof nor a complete but incompatible typing
    # may suppress another proof of the same intermediate sequent.
    for i, hints in enumerate(("", " (suggest A)")):
        joint = prove(f"joint-{i}", JOINT, "root", hints)
        assert "@apply" in joint and "(parents 1 2)" in joint
        one = ALTERNATIVES + "(infer Use (fresh $f (seen $f) (function $f)) --- (root))"
        proof = prove(f"typed-choice-{i}", one, "root", hints)
        assert "(sequent 2 " in proof and "(sequent 1 " not in proof
        neither = ALTERNATIVES + "(infer Use (fresh $f (seen $f) (function $f) (point $f)) --- (root))"
        assert evaluate(f"conflict-{i}", neither, f"(derive (root){hints})")[-1] == "(queried root refused)"
    both = ALTERNATIVES + "(infer Use (fresh $f (seen $f)) --- (root))"
    answers = evaluate("both-typings", both, "(derive (root))")
    proofs = [line for line in answers if line.startswith("(derivation ")]
    assert len(set(proofs)) == len(proofs) == 2, answers
    for i, proof in enumerate(proofs):
        assert evaluate(f"typing-{i}", both, f"(read-judgment {proof} (conclusion (root)))")[0].startswith(
            "(judgment-proof checked ")
    # A recursive citation adds no new sort information.
    circular = both + "\n(infer Cite (seen $x) --- (seen $x))"
    assert evaluate("tabled-typings", circular, "(derive (root))")[-1] == "(queried root answered)"

    # Names are local to the given telescope. A gap does not declare a
    # name, and a hypothesis on a different name cannot discharge the goal.
    given = "(context (binding @0 Nat) (binding @3 Nat) (given (local @3)))"
    assert evaluate("formed-open", OPEN, f"(form-sequent {given} (ok @3))") == [
        "(formed-judgment (ok @3))"]
    assert evaluate("formed-term", OPEN, f"(form-term {given} Nat (S @3))") == [
        "(formed-term Nat (S @3))"]
    assert evaluate("unused-typed-term", "", "(form-term (context (binding @0 Nat)) Nat @0)") == [
        "(formed-term Nat @0)"]
    for i, (ctx, value) in enumerate([(given, "@1"), ("(context)", "@0"),
                                     (given.replace("Nat", "Other"), "@3"),
                                     (given.replace("binding @0", "binding @3"), "@3"),
                                     ("(context (given (local @0)) (binding @0 Nat))", "@0")]):
        bad = evaluate(f"scope-{i}", OPEN, f"(form-term {ctx} Nat {value})\n(form-sequent {ctx} (ok {value}))")
        assert bad == ["(queried form-term refused)", "(queried ok refused)"], bad
    assert evaluate("separate-names", OPEN, f"(derive-sequent {given} (ok @0))")[-1] == "(queried ok refused)"
    for i, sharing in enumerate(("", " (shared)")):
        lines = evaluate(f"derive-open-{i}", OPEN, f"(derive-sequent {given} (ok @3){sharing})")
        [body] = [line for line in lines if line.startswith("(derivation ")]
        for j, (ctx, value) in enumerate([(given, "@3"), (given, "@0"), (given.replace("local @3", "local @0"), "@3"),
                                         (given.replace("Nat", "Other"), "@3")]):
            result = evaluate(f"open-read-{i}-{j}", OPEN, f"(read-sequent {ctx} {body} (conclusion (ok {value})))")
            assert result[0].startswith("(sequent-proof checked " if j == 0 else "(sequent-proof invalid)"), result
    assert evaluate("local-does-not-escape", OPEN,
                    f"(derive-sequent {given} (ok @3))\n(derive-sequent (context) (ok @3))")[-1] == "(queried ok refused)"

    rigid = """(telescope A (result Point))
(telescope B (result Point))
(mode only (in $x) (sorts Point))
(infer Only (($x Point)) --- (only A))"""
    for i, hints in enumerate(("", " (suggest A)")):
        assert evaluate(f"rigid-{i}", rigid, f"(derive (only B){hints})") == ["(queried only refused)"]

    # A parameter may first occur in an equation, a kind test or a
    # collection read. Hints and the term stream produce replayable proofs.
    terms = """(native-binder lam)
(signature (carrier args Many))
(telescope A (result Point))
(telescope Many (Pi Point (x. (result Bag))))
(mode equal (in))
(mode lambda (in))
(mode member (in))
(infer Equal (($f (Arrow Point Point))) (= ($f A) A) --- (equal))
(infer Lambda (($f (Arrow Point Point))) (check (kind $f abstraction)) --- (lambda))
(infer Member (($xs Bag)) (read A :in $xs :carrier Many) --- (member))"""
    for name in ("equal", "lambda", "member"):
        hint = "(Many A)" if name == "member" else "(x. x)"
        for i, values in enumerate(("", f" (suggest {hint})")):
            prove(f"{name}-{i}", terms, name, values)
    print("Checked open sequents, delayed formation, alternative typings, scoped instances and absence.")


if __name__ == "__main__":
    main()
