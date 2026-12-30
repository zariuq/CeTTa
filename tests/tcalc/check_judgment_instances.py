#!/usr/bin/env python3
"""Check positive search, negative judgments and replay at the same scope."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from guest_derivations import compile_source, display, forms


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


SORTED_BINDERS = """(native-binder lam)
(object-signature)
(telescope "Bool" (result "Sort"))
(telescope "Fun" (Pi "Sort" (A. (Pi "Sort" (B. (result "Sort"))))))
(telescope "Lambda" (Pi "Sort" (A. (Pi "Sort" (B. (Pi (Arrow A B) (t. (result ("Fun" A B)))))))))
(telescope "Id" (Pi "Bool" (p. (result "Bool"))))
(mode equal (in 0 1 2) (out) (telescope (Pi "Sort" (A. (Pi A (s. (Pi A (t. (result Claim)))))))))
(infer Unfold (($p "Bool")) --- (equal ("Bool") ("Id" $p) $p))
(infer Under (($A "Sort") ($B "Sort") ($s (Arrow $A $B)) ($t (Arrow $A $B)))
  (fresh ($x $A) (equal $B (@apply $s $x) (@apply $t $x)))
  --- (equal ("Fun" $A $B) ("Lambda" $A $B (x. (@apply $s x))) ("Lambda" $A $B (x. (@apply $t x)))))
"""


def check_equation_copies(program, evaluate, label):
    """Two premises can prove the same equation at either copy of its reading."""
    [law] = [row for row in program.splitlines() if row.startswith('(equation "Mark" ')]
    body = law[law.index("(at "):-1]
    copies = program.replace(law, law[:-1] + " " + body + ")")
    proof, status = evaluate(f"mark-{label}", program, '(prove "Signal" ("On") = ("Off"))')
    assert status.startswith("(proof proved ") and '(forward "Mark" (at)' in proof, (proof, status)
    [(_, first, *_)] = forms(proof)
    names = [row.split()[1] for row in program.splitlines() if row.startswith("(infer ")]
    original = names[int(first[2])]
    assert original in ("First", "Second"), proof
    expected = '(judgment-proof checked (prove (arguments "Signal" ("On") = ("Off")) arguments))'
    for name, value in (("First", "A"), ("Second", "B")):
        old = "A" if original == "First" else "B"
        claim = proof.replace(f'("{old}")', f'("{value}")')
        for crossed in (False, True):
            declaration = ("Second" if name == "First" else "First") if crossed else name
            chosen = claim.replace(f") {first[2]} (fresh", f") {names.index(declaration)} (fresh", 1)
            for i in range(3):
                witness = chosen.replace('forward "Mark"', f'forward (occurrence {i} "Mark")')
                lines = evaluate(f"mark-{label}-{name}-{crossed}-{i}", copies,
                                 f"(read-judgment {witness} (instances scopes computations))")
                if crossed or i == 2:
                    assert lines == ["(judgment-proof invalid)"], lines
                else:
                    assert lines[0] == expected, lines
                    assert f"(instance 1 {names.index(name)} ())" in lines[1], lines


def check_generated_results(binary, work, evaluate):
    """A premise supplies one shared value even when returned under a binder."""
    firings = 0
    start = '("Next" ("A"))'
    # Each rule returns the offered value in its own way.
    expected = set()
    for name in ('"A"', '"B"'):
        value = (name,)
        expected |= {('"Choose"', value, value), ('"Again"', value, ('"Both"', value, value)),
                     ('"Inside"', value, ('"Under"', ('z.', value)))}
    for label, request, var in [("direct", "value", "w"), ("indirect", "offer", "r")]:
        mode = "offer() -> (T);" if request == "offer" else ""
        alias = "Return . v:T | value(v) |- offer(v);" if request == "offer" else ""
        body = f"""Module Request {{
 Theory Explicit() {{
   Types {{ T; Signal; }}
   Terms {{
     On . |- "on" : Signal; Off . |- "off" : Signal;
     A . |- "a" : T;
     B . |- "b" : T;
     Next . x:T |- "next" x : T;
     Both . x:T, y:T |- "both" x y : T;
     Under . ^y.p:[T -> T] |- "under" p : T;
   }}
   Judgments {{ value() -> (T); {mode} }}
   Inferences {{ {alias} First . |- value("A"()); Second . |- value("B"()); }}
   Equations {{ Mark . {var}:T | {request}({var}) |- "On"() = "Off"(); }}
   Rewrites {{
     Choose . x:T, {var}:T | {request}({var}) |- (Next x) ~> {var};
     Again . x:T, {var}:T | {request}({var}) |- (Next x) ~> (Both {var} {var});
     Inside . x:T, {var}:T | {request}({var}) |- (Next x) ~> "Under"(^z.{var});
   }}
 }}
 theory Explicit()
}}
"""
        src = work / f"result-{label}.module"
        src.write_text(body)
        program = compile_source(binary, src, work)
        check_equation_copies(program, evaluate, label)
        *answers, status = evaluate(f"results-{label}", program, f'(successors "T" {start})')
        assert status.startswith("(successors complete "), status
        assert len(answers) == len(expected), answers
        found = set()
        for i, line in enumerate(answers):
            [(tag, result, witness)] = forms(line)
            assert tag == "successor", line
            claim = f'(prove "T" {start} ~> {display(result)} {display(witness)})'
            [checked] = evaluate(f"result-{label}-{i}", program, claim)
            assert checked.startswith("(proof checked "), (claim, checked)
            _, _, _, request, (_, parent) = witness[-1]
            offered = witness[int(parent)][1][3][1]
            rule = request[5][1][1]
            found.add((rule, offered, result))
        assert found == expected, (label, found ^ expected)
        firings += len(answers)
        for i, wrong in enumerate(['("Both" ("A") ("B"))', '("Under" (x. x))']):
            [reply] = evaluate(f"result-negative-{label}-{i}", program,
                               f'(prove "T" {start} ~> {wrong})')
            assert reply.startswith("(proof refused "), reply

    print(f"Checked {firings} firings and both copies of each conditional equation.")


def check_equation_instances(binary, work, evaluate):
    """Keep the values supplied by the match and fill only the remaining slots."""
    text = """Module Choices {
  Theory Laws() {
    Types { T; V; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      F . x:T |- "f" x : T;
      G . x:T |- "g" x : T;
      K . x:T, y:T |- "k" x y : T;
      Wrap . x:T, v:V |- "wrap" x v : T;
      Bind . ^v.p:[V -> T] |- "bind" p : T;
    }
    Judgments { ok(T); open(T, V); }
    Inferences {
      Exist . x:T, v:V |- ok(x);
      Supply . x:T, v:V | ok(x) |- open(x, v);
    }
    Equations {
      Left . x:T, y:T, v:V |- (K x y) = x;
      Right . x:T, y:T, v:V |- (K x y) = (B);
    }
    Rewrites { Run . |- (F (A)) ~> (G (A)); }
  }
  theory Laws()
}
"""
    def compile_laws(name, declarations):
        source = work / f"{name}.module"
        source.write_text(declarations)
        return compile_source(binary, source, work)

    def verify(name, source, question):
        lines = evaluate(name, source, question, 100000)
        assert lines[-1].startswith("(proof proved "), (name, lines[-2:])
        [witness] = [line for line in lines if line.startswith("(witness ")]
        replay = evaluate(name + "-check", source, f"{question[:-1]} {witness})")
        assert replay[-1].startswith("(proof checked "), (name, replay)
        return witness

    laws = compile_laws("open-law", text)
    closed = '(prove "T" ("A") = ("F" ("A")))'
    atom = '((Free "V") "v")'
    question = f'(prove "T" ("Wrap" ("A") {atom}) = ("Wrap" ("F" ("A")) {atom}))'
    proof = verify("free-law", laws, question)
    marker = f'(inhabitant {atom})'
    assert marker in proof, proof
    forged = proof.replace(marker, '(inhabitant ((Free "V") "invented"))', 1)
    replay = evaluate("fake-inhabitant", laws, f"{question[:-1]} {forged})")
    assert replay[-1].startswith("(proof invalid-witness "), replay
    verify("bound-law", laws, '(prove "T" ("Bind" (lam ("A"))) = ("Bind" (lam ("F" ("A")))))')

    # A previous question's free variable cannot fill this one.
    pair = evaluate("two-scopes", laws, f'(query open ("A") {atom})\n(query ok ("A"))')
    assert [s for s in pair if s.startswith("(queried ")] == [
        "(queried open answered)", "(queried ok incomplete)"], pair
    # Both equations require V. The complete signature supplies no
    # constructor of V, and neither endpoint contributes a name of V.
    # Even a recursive constructor V -> V cannot supply the first value.
    assert laws.count("(object-signature)") == 1
    cycle = compile_laws("cycle", text.replace("Terms {", 'Terms { Loop . v:V |- "loop" v : V;'))
    for label, source in (("no-inhabitant", laws), ("recursive-only", cycle)):
        [answer] = evaluate(label, source, closed)
        assert answer.startswith("(proof refused "), (label, answer)

    # Dropping the completeness declaration or interrupting the search
    # removes the grounds for refusal. Keep both controls on the same goal.
    for label, source, budget in (
        ("open-signature", laws.replace("(object-signature)", ""), 14000),
        ("short-budget", laws, 10),
    ):
        [pending] = evaluate(label, source, closed, budget)
        assert pending.startswith("(proof unfinished "), (label, pending)

    # A name hidden in an intermediate endpoint is subject to the same
    # rule, even when neither equation needs a separate inhabitant proof.
    projected = compile_laws("projection", text.replace("x:T, y:T", "x:T, y:V")
                              .replace("x:T, y:V, v:V", "x:T, y:V"))
    def crossing(start, name):
        middle = f'("K" {start} ((Free "V") "{name}"))'
        return (f'(prove "T" {start} = ("B") (witness (reverse "Left" (at) {middle}) '
                '(forward "Right" (at) ("B"))))')

    here = f'("Wrap" ("A") {atom})'
    for label, start, name, expected in (
        ("caller", here, "v", "checked"),
        ("wrong-name", here, "invented", "invalid-witness"),
        ("no-caller", '("A")', "v", "invalid-witness"),
    ):
        result = evaluate(label, projected, crossing(start, name))
        assert result[-1].startswith(f"(proof {expected} "), (label, result)

    # Search hints and a receipt's internal assignments cannot enlarge
    # the caller's free context. A valid answer still has to be found
    # after declining a suggestion that uses an unrelated name.
    hint = '(suggest ((Free "V") "invented"))'
    absent = evaluate("hidden-hint", laws, f'(derive (ok ("A")) {hint})')
    assert absent == ["(queried ok incomplete)"], absent
    supplied = evaluate("caller-hint", laws, f'(derive (ok {here}) {hint})')
    [receipt] = [line for line in supplied if line.startswith("(derivation ")]
    assignment = f'("v" {atom})'
    assert assignment in receipt and '"invented"' not in receipt, receipt
    for label, proof, expected in (
        ("caller-replay", receipt, "checked"),
        ("changed-replay", receipt.replace(assignment, '("v" ((Free "V") "invented"))'), "invalid"),
        ("closed-replay", receipt.replace(here, '("A")'), "invalid"),
        ("undeclared-replay", receipt.replace(assignment, '("v" ("Missing"))'), "invalid"),
    ):
        verdict = evaluate(label, laws, f"(read-judgment {proof})")
        assert verdict[0].startswith(f"(judgment-proof {expected}"), (label, verdict)

    # A nullary operation is the singleton application of its label.
    # Generating the string itself would introduce additional successors.
    unbound = text[:text.index("    Equations {")] + """
    Equations { All . x:T, y:T |- (F x) = (F y); }
    Rewrites { Choose . x:T |- (F x) ~> (G x); }
  }
  theory Laws()
}
"""
    any_input = compile_laws("free-input", unbound)
    answers = evaluate("free-successors", any_input, '(successors "T" ("F" ("A")))')
    for name in ("A", "B"):
        assert any(line.startswith(f'(successor ("G" ("{name}")) ') for line in answers), answers
        assert not any(f'("G" "{name}")' in line for line in answers), answers
    bare = evaluate("bare-label", any_input,
                    '(prove "T" ("F" ("A")) = ("F" "B") (witness (forward "All" (at) ("F" "B"))))')
    assert bare[-1].startswith("(proof invalid-witness "), bare

    # A finite search miss cannot settle equality. A submitted proof
    # must justify its particular intermediate constructor and arity.
    for i, bad in enumerate(('("Missing")', '("A" ("A"))')):
        target = f'("F" {bad})'
        witness = f'(witness (forward "All" (at) {target}))'
        invalid = evaluate(f"malformed-term-{i}", any_input, f'(prove "T" ("F" ("A")) = {target} {witness})')
        assert invalid[-1].startswith("(proof invalid-witness "), invalid

    # Growth can supply the missing value. The same equations now join
    # the endpoints through B, including before a directed contraction.
    grown = compile_laws("extended-law", text.replace("Terms {", 'Terms { Unit . |- "unit" : V;'))
    verify("closed-law", grown, closed)
    verify("under-equations", grown, '(prove "T" ("A") ~> ("G" ("A")))')
    verify("identity", grown, '(prove "T" ("F" (@apply (x. x) ("A"))) ~> ("G" ("A")))')
    invalid = evaluate("discarded-argument", grown,
                       '(prove "T" ("F" (@apply (x. ("A")) ("F" ("Unit")))) ~> ("G" ("A")))')
    assert invalid[-1].startswith("(proof refused "), invalid


def check_sort_instances(evaluate, prove):
    """A fresh variable can range over a sort parameter. Its instance is a
    term, and the operations applied to the variable declare a sort name."""
    boolean = '("Bool")'
    function = f'("Fun" {boolean} {boolean})'

    def one(body):
        return f'("Lambda" {boolean} {boolean} (x. {body}))'

    def two(body):
        return f'("Lambda" {boolean} {function} (x. ("Lambda" {boolean} {boolean} (y. {body}))))'

    changed = '("Id" x)'
    receipt = prove("sort-instance", SORTED_BINDERS, f"equal {function} {one(changed)} {one('x')}")
    assert receipt.count("(inference ") == 2, receipt
    nested = f'equal ("Fun" {boolean} {function}) {two(changed)}'
    receipt = prove("sort-instance-nested", SORTED_BINDERS, f"{nested} {two('x')}")
    assert receipt.count("(inference ") == 3, receipt
    for label, wrong in (("body", two("y")), ("sort", two("x").replace(function, boolean, 1))):
        [reply] = evaluate(f"sort-instance-wrong-{label}", SORTED_BINDERS, f"(query {nested} {wrong})")
        assert reply == "(queried equal refused)", (label, reply)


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

    check_equation_instances(binary, work, evaluate)
    check_generated_results(binary, work, evaluate)
    check_sort_instances(evaluate, prove)

    # A finite miss does not establish that a positive instance cannot
    # exist. Check the same question through a negative rule and a write.
    for i, body in enumerate(BODIES):
        source = GUARDS + f"(infer Instance {body} --- (p))"
        proof = prove(f"guard-{i}", source, "p")
        assert "(instance " in proof
        result = evaluate(f"absence-{i}", source,
                          "(query (p))\n(derive (np))\n(fire firePositive)\n(fire fireNegative)")
        # A query can try candidates. Publication and negation need an
        # independently established premise. Equality supplies its own
        # witness, whereas the untyped disequality still needs a guess.
        needs_guess = body == "(check (/= $y A))"
        assert result[:3] == ["(answer p arguments (evidence 1))", "(evidence 1 Instance (parents))",
                              "(queried p answered)"], (i, result)
        if needs_guess:
            assert result[3:] == ["(queried np undecided)", "(fired firePositive undecided)",
                                  "(fired fireNegative undecided)"], (i, result)
        else:
            assert result[3:] == ["(queried np refused)", "(published Positive)",
                                  "(answer firePositive (arguments Positive) (evidence 2))",
                                  "(evidence 1 Instance (parents))", "(evidence 2 StorePositive (parents 1))",
                                  "(fired firePositive published)", "(fired fireNegative refused)"], (i, result)
        queries = "(query (p))\n(derive (np))"
        pending = ["(queried p incomplete)", "(queried np incomplete)"]
        limited = evaluate(f"guard-limit-{i}", source, queries, 1)
        assert limited == pending, (i, limited)
        limited = evaluate(f"guard-two-{i}", source, queries, 2)
        # A direct untyped equality finishes in the second turn.
        expected = result[:3] + pending[1:] if body == "(check (= $y A))" else pending
        assert limited == expected, (i, limited)
        # Replacing the guard by a closed false test justifies the
        # negative judgment. It cannot be cited in the original theory.
        closed = GUARDS + "(infer Impossible (check (= A B)) --- (p))"
        if not i:
            absence = prove("closed-absence", closed, "np")
            writes = evaluate("closed-write", closed, "(fire fireNegative)")
            assert "(published Negative)" in writes, writes
        replay = evaluate(f"absence-{i}-replay", source, f"(read-judgment {absence})")
        assert replay == ["(judgment-proof undecided)" if needs_guess else "(judgment-proof invalid)"], (i, replay)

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
