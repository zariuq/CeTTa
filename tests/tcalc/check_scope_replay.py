"""Fresh names in sibling premises and authority to publish negative conclusions."""
from pathlib import Path
import subprocess
import sys
import tempfile


SCOPES = """(native-binder lam)
(telescope A (result Point))
(mode copy (in $v) (out $w) (sorts Point Point))
(infer Id (($v Point)) --- (copy $v $v))
(mode later (in))
(mode shadow (in))
(mode shared (in))
(mode crossed (in))
(mode formal (in))
(mode nested (in))
(infer Later
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $v) (check (= $v $b))) --- (later))
(infer Shadow
  (fresh ($a Point) (copy $a $first))
  (fresh ($a Point) (copy $a $second) (check (= $second $a))) --- (shadow))
(infer Shared
  (fresh ($x Point) (fresh ($a Point) (copy $x $v))
                    (fresh ($b Point) (copy $v $x))) --- (shared))
(infer Crossed
  (fresh ($a Point) (copy $a $v))
  (fresh ($b Point) (copy $v $b)) --- (crossed))
(infer Formal (($v Point))
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (copy $b $v)) --- (formal))
(infer Nested
  (fresh ($root Point)
    (fresh ($a Point) (copy $a $a))
    (fresh ($b Point)
      (fresh ($c Point) (copy $c ($f $c)))
      (fresh ($d Point) (copy ($f $d) $d)))) --- (nested))
"""

NEGATIVE = """(mode possible (in))
(mode missing (in))
(infer Negative (absent (possible)) --- (missing))
(admit Write (read (publish)) (absent (possible)) --- Incorrect)
"""


# The first path applies a fresh function before its type is known.
# The same answer may have a later proof, or a later premise in the
# first proof may determine the missing type.
LATE = """(native-binder lam)
(telescope A (result Point))
(mode first (in))
(mode second (in))
(mode through (in))
(mode root (in))
(mode apply (in $v) (sorts Point))
(mode function (in $v) (sorts (Arrow Point Point)))
(infer First --- (first))
(infer Second (first) --- (second))
(infer App ($v) --- (apply $v))
(infer Function ($v) --- (function $v))
(infer Root (through) --- (root))
"""


WORD = """(space set)
(mode letter (in $v))
(mode word (in $v))
(infer First --- (letter A))
(infer Second --- (letter A))
(infer Repeat (letter $x) (letter $x) --- (word $x))
"""

CYCLE = """(space set)
(mode recognize (in $v))
(infer Start --- (recognize A))
(infer Again (recognize $x) --- (recognize $x))
"""

HYPOTHESES = """(space set)
(native-binder lam)
(mode letter (in $v))
(family local letter)
(family second letter)
(mode word (in))
(infer Repeat (fresh $p (with (local $p) (with (second $p) (letter $p)) (with (second $p) (letter $p)))) --- (word))
"""

FORMATION = """(telescope A (result Point))
(telescope Ok (result Point))
(telescope Bad (result Other))
(mode helper (in $u) (sorts Point))
(mode sub (in $u) (out $v) (sorts Point Point))
(mode top (in $u) (out $v) (sorts Point Point))
(mode no_sub (in))
(infer Helper ($u) --- (helper $u))
(infer Wrong (helper Bad) --- (sub A Ok))
(infer Good (helper A) --- (sub A Ok))
(infer Parent (sub $u $v) --- (top $u $v))
(infer No (absent (sub A)) --- (no_sub))
"""

OBSERVE = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "Ok" "T")
(rewrite "R1" (at "T" ("A") ~> ("Ok")))
(rewrite "R2" (at "T" ("A") ~> ("Ok")))
(mode obs (in $x) (out $y) (sorts "T" "T") (observe ~>))
(mode two (in $x) (out $y))
(infer Twice (obs $x $y) (obs $x $y) --- (two $x $y))
"""

TYPED = """(telescope A (result Point))
(telescope B (result Other))
(telescope Ok (result Point))
(mode need (in $x) (out $y))
(mode point (in $x) (sorts Point))
(mode other (in $x) (sorts Other))
(mode both (in))
(infer UP ($x) --- (point $x))
(infer UO ($x) --- (other $x))
(infer P1 (point $x) --- (need $x Ok))
(infer P2 (point $x) --- (need $x Ok))
(infer O (other $x) --- (need $x Ok))
(infer Check (fresh $x (need $x $y) (need $x $z)) --- (both))
"""

MEMBERS = """(signature (carrier args Bag))
(mode pick (in $xs) (out $y))
(mode run (in $xs) (out $y))
(infer Pick (read $e :in $xs :carrier Bag) --- (pick $xs $e))
(infer Once (pick $xs $y) --- (run $xs $y))
"""

def check_step_height(proofs):
    """The same proof ranks identically through every ordering of its requests."""
    def rule(name, head, *children):
        steps = " ".join(f'(step "T" ("{x}") ("Ok"))' for x in children)
        condition = f" (when {steps})" if steps else ""
        return f'(rewrite "{name}" (at "T" ("{head}") ~> ("Ok"){condition}))'

    def observe(rules, counts, finite):
        program = "\n".join([
            "(step one)", "(native-binder lam)",
            *(f'(result-sort "{x}" "T")' for x in ["Top", "A", "B", "C", "Ok"]),
            *rules,
            '(mode obs (in $x) (out $y) (sorts "T" "T") (observe ~>))',
        ])
        for height, count in enumerate(counts, 1):
            extent = "complete" if finite and height == len(counts) else "pending"
            proofs(program, 'obs ("Top") ("Ok")', height, count, extent)

    # The four proofs have heights one to four. Several can become
    # available in the same visit if a short request is registered first.
    chain = [rule("Base", "A"), rule("Next", "B", "A"), rule("Last", "C", "B")]
    mutual = [rule("Base", "A"), rule("Again", "A", "B"), rule("Back", "B", "A")]
    cycle = chain + [rule("Again", "A", "C")]
    for order in ("ABC", "CBA"):
        paths = [rule("Via" + x, "Top", x) for x in order]
        observe(chain + [rule("Now", "Top")] + paths,
                [1, 2, 3, 4], True)
        observe(mutual + [rule("Via" + x, "Top", x) for x in order if x != "C"],
                [0, 1, 2, 3], False)
        observe(cycle + [rule("Both", "Top", order[0], order[-1])],
                [0, 0, 0, 1, 2, 2, 4], False)


def check_call_height(proofs):
    # Positive calls can generate infinitely many questions or infinitely
    # many answers to one question. At height two neither proof is visible.
    growing_inputs = """(mode stepper (in $x))
(infer Branch (stepper (L $x)) --- (stepper $x))
(infer Other (stepper (R $x)) --- (stepper $x))
(infer Finish --- (stepper (L (R Z))))
"""
    growing_answers = """(mode numbers (in) (out $x))
(infer Base --- (numbers Z))
(infer Next (numbers $n) --- (numbers (S $n)))
"""
    for height in range(1, 5):
        count = int(height >= 3)
        proofs(growing_inputs, "stepper Z", height, count, "pending")
        proofs(growing_answers, "numbers (S (S Z))", height, count, "pending")

    # The long arm can open b too deep for c, or return an answer to a
    # with a proof too tall to serve top. A later shorter route to the
    # same question or answer makes exactly one proof visible at three.
    shorter_question = """(mode top (in))
(mode a (in))
(mode b (in))
(mode c (in))
(mode delay (in))
(infer Long (a) --- (top))
(infer Short (delay) (delay) (delay) (b) --- (top))
(infer A (b) --- (a))
(infer B (c) --- (b))
(infer C --- (c))
(infer D --- (delay))
"""
    shorter_answer = """(mode top (in))
(mode a (in))
(mode b (in))
(mode c (in))
(infer Root (a) --- (top))
(infer Long (b) --- (a))
(infer Short (c) (c) (c) (c) (c) --- (a))
(infer B (c) --- (b))
(infer C --- (c))
"""
    for program, parents in ((shorter_question, "(parents 3 3 3 2)"),
                             (shorter_answer, "(parents 1 1 1 1 1)")):
        lines = program.splitlines()
        i = next(i for i, line in enumerate(lines) if line.startswith("(infer Long "))
        for _ in range(2):
            reading = "\n".join(lines)
            proofs(reading, "top", 2, 0, "pending")
            [one] = proofs(reading, "top", 3, 1, "pending")
            assert parents in one, one
            proofs(reading, "top", 4, 2, "complete")
            lines[i], lines[i + 1] = lines[i + 1], lines[i]


def check_inert_declarations(run):
    # Atoms outside the object signature can still be read or made.
    active = """(step one)
(result-sort "Cold" "T")
(result-sort "Done" "T")
(mode permit (in) (out) (sorts))
(infer Seed (read Pass) --- (permit))
(rewrite "Go" (at "T" ("Cold") ~> ("Done") (when (relation "permit" (sorts)))))
"""
    assert '(outcome ("Done") Pass)' in run(active, 'Pass ("Cold")')
    assert '(outcome ("Cold"))' in run(active, '("Cold")')
    malformed = active + """
(result-sort "Wrap" "T")
(congruence "Wrap" 0 "T")
(result-sort "Bad" "S")
"""
    trace = run(malformed, '("Wrap" ("Bad"))')
    assert "(finished false)" in trace[-1] and not any(x.startswith("(outcome ") for x in trace), trace
    catch = """(step one)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "C" "T")
(equation "Eq" (at "T" ("B") = ("C")))
(rewrite "R1" (at "T" ("A") ~> ("B")))
(transform Catch (take ("B")) (make Caught))
("A")
"""
    assert run(catch, "")[1:-1] == ['(outcome ("C"))', '(outcome Caught)']

    # A dormant abstraction cannot change the matching problem and a
    # dormant read cannot turn a fixed equation into a mutable one.
    fixed = """(native-binder lam)
(result-sort "Cold" "T")
(result-sort "Ready" "T")
(result-sort "Done" "T")
(mode permit (in) (out) (sorts))
(equation "Activate" (at "T" ("Cold") = ("Ready") (when (relation "permit" (sorts)))))
(infer Seed --- (permit))
"""
    unused = """(mode Other (in $x))
(infer Unused (read Y) --- (Other (u. u)))
"""
    lemma = """(mode J (in))
(infer CJ --- (J))
(lemma U (context) (derivation (inference (sequent 0 arguments arguments (context)) 0 (fresh 0 0) (parents) (reads) (members))))
"""
    for theory in ("", "(transform R (absent Done) (make Done))", "(rewrite R (Z) ~> (Done)) (Z)",
                   fixed + '("Ready")', catch.removeprefix("(step one)")):
        base = "(step one)\n" + theory
        for addition in (unused, lemma):
            assert run(base, "") == run(addition, base), (addition, base)
    wrong = lemma.replace("(fresh 0 0)", "(fresh 0 1)")
    assert run(wrong, active + 'Pass ("Cold")') == ['(lemma U invalid)']
    assert run(wrong, '(Loose $x)') == ['(lemma U invalid)']
    plain = fixed.replace('(mode permit (in) (out) (sorts))', '').replace(
        ' (when (relation "permit" (sorts)))', '').replace('(infer Seed --- (permit))', '')
    query = '(prove "T" ("Cold") ~> ("Done"))'
    assert run(plain, query) == run(unused + plain, query)


def check_state_readings(run):
    def outcomes(program, state, expected):
        head, *found, end = run(program, state)
        assert head.startswith("(interpretation ") and "(finished true)" in end, (head, end)
        assert sorted(found) == sorted(f"(outcome {x})" for x in expected), (program, state, found)

    # Removing a supporting occurrence can destroy an equation. Only
    # the selected occurrence changes, including in the presence of copies.
    base = """(step one)
(native-binder lam)
(result-sort "Cold" "T")
(result-sort "Ready" "T")
(result-sort "Done" "T")
(mode permit (in) (out) (sorts))
(equation "Activate" (at "T" ("Cold") = ("Ready") (when (relation "permit" (sorts)))))
(rewrite "Finish" (at "T" ("Ready") ~> ("Done")))
"""
    drop = "(transform Drop (take Pass))"
    cold, ready, done = '("Cold")', '("Ready")', '("Done")'
    for guard in ("(infer Direct (read Pass) --- (permit))",
                  "(mode Seen (in))\n(infer Indirect (Seen) --- (permit))\n(infer Read (read Pass) --- (Seen))"):
        live = base + guard + "\n" + drop
        outcomes(live, f"Pass {cold}", [cold, done])
        outcomes(live, f"Pass {ready}", [done])
        outcomes(live, f"Pass Pass {cold}", [cold, done])
        outcomes(live, f"Pass {cold} {ready}", [f"{cold} {done}", f"{done} {done}"])
        outcomes(live, cold, [cold])
        cut = run(live, f"(budget 15) Pass {cold}")
        assert "(finished false)" in cut[-1] and not any(x.startswith("(outcome ") for x in cut)
    cyclic = base + '(infer Again (prove "T" ("Cold") = ("Ready")) --- (permit))'
    outcomes(cyclic, cold, [cold])
    outcomes(cyclic + "\n(infer Seed --- (permit))", cold, [done])

    # Even fixed equations need not respect a literal take or halt.
    plain = base.replace('(mode permit (in) (out) (sorts))', '').replace(
        ' (when (relation "permit" (sorts)))', '')
    for theory in (plain, base + "(infer Seed --- (permit))"):
        take = theory + '\n(result-sort "Pass" "T")\n(transform Take (take ("Ready")) (make ("Pass")))'
        outcomes(take, ready, [done, '("Pass")'])
        outcomes(take, cold, [done])
        outcomes(theory + f"\n(halt {ready})", ready, [ready])
        after = take.replace(f"{ready} ~> {done}", f"{done} ~> {ready}")
        outcomes(after, done, [cold, '("Pass")'])

    # An occurrence still has its own spelling after the local judgment.
    scoped = """(step one)
(native-binder fn)
(result-sort "Abs" "T")
(congruence "Abs" 0 (Arrow "T" "T") (body "T"))
(context "Abs" 0 (body "T"))
(result-sort "Hold" "T")
(congruence "Hold" 0 "T")
(mode Good (in $x) (sorts "T"))
(infer Any (($x "T")) --- (Good $x))
(rewrite "Release" (at "T" ("Hold" $x) ~> $x (when (relation "Good" (sorts "T") $x))))
"""
    outcomes(scoped, '("Abs" (a. ("Hold" a))) ("Abs" (b. ("Hold" b)))',
             ['("Abs" (a. a)) ("Abs" (b. b))'])


def check_observations(run):
    # The same T2 is reached first by conversion outside the premise,
    # then directly by a later reply. The result and the proofs differ.
    program = """(step one)
(native-binder lam)
(result-sort "S0" "S") (result-sort "T1" "T") (result-sort "T2" "T") (result-sort "WrapS" "S")
(congruence "WrapS" 0 "S")
(equation "Teq" (at "T" ("T1") = ("T2")))
(rewrite "ST" (at (sorts "S" "T") ("S0") ~> ("T1")))
(mode obsST (in $x) (out $y) (sorts "S" "T") (observe ~>))
(rewrite "ViaObs" (at (sorts "S" "T") ("WrapS" $x) ~> $y (when (relation "obsST" (sorts "S" "T") $x $y))))
"""
    source = '("WrapS" ("S0"))'
    sorts = '(sorts "S" "T")'
    claim = f'(prove {sorts} {source} ~> ("T2"))'
    cases = [(claim, "proof proved", 1),
             (f'(successors {sorts} {source})', "successors complete", 2),
             (f'(outgoing "S" {source})', "outgoing complete", 2),
             (f'(derivations "S" {source})', "derivations complete", 4),
             (f'(reachable "S" {source})', "reachable complete", 3)]
    for goal, status, count in cases:
        *answers, final = run(program, goal)
        assert final.startswith(f"({status} "), final
        assert len(answers) == len(set(answers)) == count, answers
        if status.startswith("successors"):
            assert sorted(x.split(" (derivation ")[0] for x in answers) == [
                '(successor ("T1")', '(successor ("T2")']
        if status.startswith("derivations"):
            for answer in answers:
                [checked] = run(program, f"(check-proof {answer[6:-1]})")
                assert checked.startswith("(proof checked "), checked

    # An ambient assumption and a derived judgment can both be cited.
    # Dropping or changing that assumption invalidates the same tree.
    guarded = """(step one)
(native-binder lam)
(result-sort "Cold" "T")
(result-sort "Ready" "T")
(result-sort "Done" "T")
(mode permit (in))
(equation "Activate" (at "T" ("Cold") = ("Ready") (when (relation "permit" (sorts)))))
(rewrite "Finish" (at "T" ("Ready") ~> ("Done") (when (step "T" ("Ready") ("Cold")))))
(infer Seed --- (permit))
"""
    fact = '(step "T" ("Ready") ("Cold"))'
    goal = '(prove "T" ("Cold") ~> ("Done"))'
    for mode in ("(in)", "(in) (out) (sorts)"):
        reading = guarded.replace("(in)", mode)
        tree, status = run(reading, f"(under (premises {fact}) {goal})")
        assert status.startswith("(conditional-proof proved "), status
        assert "(judgment 1)" in tree and "(hypothesis 1)" in tree, tree
        check = f"(check-proof {goal[:-1]} {tree}))"
        assert run(reading, f"(under (premises {fact}) {check})")[0].startswith("(conditional-proof checked ")
        assert run(reading, check)[0].startswith("(proof invalid-witness ")
        wrong = fact.replace('("Cold")', '("Done")')
        assert run(reading, f"(under (premises {wrong}) {check})")[0].startswith(
            "(conditional-proof invalid-witness ")
        assert run(reading, goal)[-1].startswith("(proof refused ")

    # Opening an assumption context commutes with the choice of places
    # and preserves the kind of observation, with either proof source.
    direct = guarded.replace('(when (relation "permit" (sorts)))', '').replace(
        '(mode permit (in))', '').replace('(infer Seed --- (permit))', '')
    for theory in (direct, guarded):
        for prefix in ("", "compatible-"):
            for name in ("successors", "outgoing", "derivations", "reachable"):
                listing = f'({name} "T" ("Cold"))'
                if prefix:
                    listing = f"(compatible {listing})"
                *answers, status = run(theory, f"(under (premises {fact}) {listing})")
                assert status.startswith(f"({prefix}conditional-{name} complete "), status
                # Cold = Ready lets the assumed step land at Cold or,
                # by conversion again, Ready. Finish gives Done. Only
                # reachability also admits the two zero-step proofs.
                if name == "successors":
                    head = f'({prefix}successor '
                else:
                    tag, relation = ("reached", "~>*") if name == "reachable" else ("edge", "~>")
                    wrapper = "(compatible " if prefix else ""
                    head = f'({tag} {wrapper}(prove "T" ("Cold") {relation} '
                assert all(edge.startswith(head) for edge in answers), answers
                targets = [edge[len(head):].split(" ", 1)[0] for edge in answers]
                assert sorted(targets) == ['("Cold")', '("Done")', '("Ready")'], answers
                for target, edge in zip(targets, answers):
                    if name != "reachable" or target == '("Done")':
                        assert '(hypothesis 1)' in edge, edge
                if name != "successors":
                    for edge in answers:
                        replay = f"(check-proof {edge.split(' ', 1)[1][:-1]})"
                        [checked] = run(theory, f"(under (premises {fact}) {replay})")
                        assert " checked " in checked, (replay, checked)
                        if "(hypothesis 1)" in edge:
                            assert " invalid-witness " in run(theory, replay)[0]


def check_computed_calls(run, derive, proofs):
    # A query in a rewrite guard uses the same judgments as its caller.
    select = """(step one)
(native-binder lam)
(result-sort "Z" "N")
(result-sort "X" "N")
(result-sort "A" "N")
(result-sort "B" "N")
(result-sort "Pair" "N")
(congruence "Pair" 0 "N")
(congruence "Pair" 1 "N")
(rewrite "Select" (at "N" ("Z") ~> ("Pair" $y $z)
    (when (relation "J" (sorts "N" "N") ("X") $y)
          (relation "J" (sorts "N" "N") ("X") $z))))
(mode J (in $x) (out $y) (sorts "N" "N"))
(family H J)
(mode Go (in) (out) (sorts))
(mode Out (in $x) (out $y) (sorts "N" "N") (observe ~>))
"""
    output = '(Out ("Z") ("Pair" ("A") ("B")))'
    alternatives = select + """(infer One --- (J ("X") ("A")))
(infer Another --- (J ("X") ("B")))
(infer Again --- (J ("X") ("A")))
"""
    branches = [line.split(" (evidence ")[0] for line in run(alternatives, '(query Out ("Z"))')
                if line.startswith("(answer Out ")]
    assert sorted(branches) == [f'(answer Out (arguments ("Pair" ("{x}") ("{y}")))'
                                for x in "AB" for y in "AB"], branches
    for target, count in ((output, 2), (output.replace('("B")', '("A")'), 4)):
        program = alternatives + f"(infer End {target} --- (Go))"
        proofs(program, "Go", 2, 0, "pending")
        for shared in ("", " (shared)"):
            roots = proofs(program, "Go", 5, count, "complete", shared)
            assert all("(premises (judgment 1) (judgment 2))" in tree for tree in roots)
            if count == 4:
                assert sum("(parents 1 1)" in tree for tree in roots) == 2

    # Resetting H removes both authorizations for this same rewrite.
    local = select + f'(infer End (with (H ("X") ("A")) (with (H ("X") ("B")) {output})) --- (Go))'
    proof = derive(local, "Go")
    assert "(parents 1 2)" in proof, proof
    # Theory maps may reorder hypothesis families. Keep the slots of
    # cited nodes, while comparing parent and child scopes as sets.
    a = '(hypothesis 0 0 (arguments ("X")) (arguments ("A")))'
    b = a.replace('("A")', '("B")')
    before, computed = proof.split("(computed ", 1)
    left, right = f"{a} {b}", f"{b} {a}"
    assert left in computed
    changed = before + "(computed " + computed.replace(left, right, 1)
    assert run(local, f"(read-judgment {changed})")[0].startswith("(judgment-proof checked ")
    missing = changed.replace(right, a)
    assert run(local, f"(read-judgment {missing})") == ["(judgment-proof invalid)"]
    cleared = local.replace(output, f"(reset (H) {output})")
    assert run(cleared, "(derive (Go))")[-1] == "(queried Go refused)"
    assert run(cleared, f"(read-judgment {proof})") == ["(judgment-proof invalid)"]

    # Outer x is a parameter. Inner z is local to the selected redex.
    bound = """(step one)
(native-binder lam)
(result-sort "Abs" "T")
(congruence "Abs" 0 (Arrow "T" "T") (body "T"))
(context "Abs" 0 (body "T"))
(result-sort "Use" "T")
(congruence "Use" 0 "T")
(congruence "Use" 1 "T")
(rewrite "Guard" (at "T" ("Use" $x $y) ~> $y
  (when (relation "Check" (sorts "T" "T") $x $y) (relation "Here" (sorts "T") $x))))
(mode Here (in $x) (sorts "T"))
(mode Check (in $x $y) (sorts "T" "T"))
(family H Here)
(mode Go (in) (out) (sorts))
(infer Prove (($x "T") ($y "T")) (Here $x) --- (Check $x $y))
(infer Go (fresh ($x "T") (with (H $x) (prove "T" ("Abs" (z. ("Use" $x z))) ~> ("Abs" (z. z))))) --- (Go))
"""
    proof = derive(bound, "Go")
    for old, new in (("(parents 2 1)", "(parents 1 2)"), ("(parents 2 1)", "(parents 2)"),
                     ("(parents 2 1)", "(parents 2 2)"), ("(judgment 2)", "(judgment 1)"),
                     ('(binding @1 "T")', ''), ('(binding @1 "T")', '(binding @1 "N")')):
        assert old in proof
        changed = proof.replace(old, new, 1)
        assert run(bound, f"(read-judgment {changed})") == ["(judgment-proof invalid)"], changed
    for changed in (bound.replace("(Here $x) ---", "(Here $y) ---"),
                    bound.replace("(z. z)", "(z. $x)")):
        assert run(changed, "(derive (Go))")[-1] == "(queried Go refused)"

    # J depends on the very computation whose guard requests J. Only
    # a real base case makes the mutually recursive system productive.
    cycle = """(step one)
(native-binder lam)
(result-sort "Z" "N")
(result-sort "X" "N")
(rewrite "Back" (at "N" ("Z") ~> ("X") (when (relation "J" (sorts "N") ("Z")))))
(mode J (in $x) (sorts "N"))
(infer Loop (prove "N" ("Z") ~> ("X")) --- (J ("Z")))
"""
    goal = 'J ("Z")'
    assert run(cycle, f"(derive ({goal}))")[-1] == "(queried J refused)"
    proofs(cycle, goal, 6, 0, "complete")
    seeded = cycle + '(infer Seed --- (J ("Z")))'
    proofs(seeded, goal, 7, 4, "pending")
    negative = cycle.replace('(prove "N" ("Z") ~> ("X"))', '(absent (prove "N" ("Z") ~> ("X")))')
    assert run(negative, f"(derive ({goal}))")[-1] == "(queried J undecided)"

    # The input to the guard is absent from the source of the rewrite.
    # A small finite list of proposals cannot settle this question.
    generated = """(step one)
(native-binder lam)
(result-sort "Z" "N")
(result-sort "A" "N")
(result-sort "B" "N")
(rewrite "Find" (at "N" ("Z") ~> $x (when (relation "J" (sorts "N") $x))))
(mode J (in $x) (sorts "N"))
(infer Here --- (J ("B")))
(mode Go (in) (out) (sorts))
(infer Go (prove "N" ("Z") ~> ("B")) --- (Go))
"""
    # Each quoted nullary contributes its application exactly once.
    # Adding two real alternatives moves B from third to fifth.
    more = generated.replace('(result-sort "B" "N")',
                             '(result-sort "C" "N")\n(result-sort "D" "N")\n(result-sort "B" "N")')
    for height in range(1, 7):
        proofs(generated, "Go", height, int(height >= 3), "pending")
        proofs(more, "Go", height, int(height >= 5), "pending")
    assert "(judgment 1)" in derive(generated, "Go")
    assert "(judgment 1)" in derive(generated.replace("(in $x)", "(in) (out $x)"), "Go")


def check_families(run, derive):
    def proofs(program, goal, height, count, extent, sharing=""):
        name = goal.split()[0]
        trace = run(program, f"(derive ({goal}) (proofs {height}){sharing})")
        roots = [s for s in trace if s.startswith("(derivation ")]
        assert len(set(roots)) == len(roots) == count, trace
        assert f"(proofs {name} {extent} (rank {height}) (count {count}))" in trace, trace
        for proof in roots:
            result = run(program, f"(read-judgment {proof} (conclusion ({goal})))")
            assert result[0].startswith("(judgment-proof checked "), (proof, result)
        return roots

    check_computed_calls(run, derive, proofs)
    for shared in ("", " (shared)"):
        roots = proofs(WORD, "word A", 2, 4, "complete", shared)
        assert sum("(parents 1 1)" in p for p in roots) == 2, roots
        proofs(HYPOTHESES, "word", 2, 4, "complete", shared)
        proofs(TYPED, "both", 3, 5, "complete", shared)
        proofs(MEMBERS, "run (Bag A A) A", 2, 2, "complete", shared)
        proofs(OBSERVE, 'two ("A") ("Ok")', 2, 4, "complete", shared)
    proofs(WORD, "word A", 1, 0, "pending")
    proofs(WORD, "word B", 4, 0, "complete")
    for height in range(1, 5):
        roots = proofs(CYCLE, "recognize A", height, height, "pending")
        assert sorted(p.count("(inference ") for p in roots) == list(range(1, height + 1))

    # A fixed target constrains the endpoint, not the choice of evidence.
    inline = OBSERVE.split("(mode obs")[0]
    for relation in ("~>", "~>*", "="):
        declarations = inline if relation != "=" else inline.replace(
            "(rewrite ", "(equation ").replace(" ~> ", " = ")
        declarations += f'(mode uses (in))\n(infer Use (prove "T" ("A") {relation} ("Ok")) --- (uses))'
        pair = proofs(declarations, "uses", 2, 2, "complete")
        for rule in ('"R1"', '"R2"'):
            assert sum(rule in p for p in pair) == 1, pair
        missing = declarations.replace('(mode uses', '(result-sort "Missing" "T")\n(mode uses').replace(
            '("Ok")) --- (uses)', '("Missing")) --- (uses)')
        proofs(missing, "uses", 3, 0, "complete")

    # A path returning to its target still has the direct sibling and
    # every shorter witness. The rank bounds rewrites along each path.
    loops = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "Ok" "T")
(rewrite "R1" (at "T" ("A") ~> ("Ok")))
(rewrite "R2" (at "T" ("A") ~> ("Ok")))
(rewrite "Repeat" (at "T" ("Ok") ~> ("Ok")))
(mode uses (in))
(infer Direct --- (uses))
(infer Use (prove "T" ("A") ~>* ("Ok")) --- (uses))
"""
    for height in range(2, 5):
        proofs(loops, "uses", height, 1 + 2 * height, "pending")

    check_step_height(proofs)
    check_call_height(proofs)

    # The second use of a bag reply must cite the original proof too.
    # Equal occurrences give two proofs. Distinct ones give two values.
    replies = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Box" "T")
(congruence "Box" 0 (HashBag "T"))
(result-sort "P" "T")
(result-sort "K" "T")
(result-sort "Ask" "T")
(rewrite "Bag" (at "T" ("A") ~> ("Box" ((HashBag "T") ("A") ("A")))))
(rewrite "Diff" (at "T" ("B") ~> ("Box" ((HashBag "T") ("A") ("B")))))
(rewrite "Read" (at "T" ("P") ~> ("K") (when (step "T" ("A") ("Box" ((HashBag "T") $x (@rest $rs)))))))
(rewrite "Show" (at "T" ("Ask") ~> $x (when (step "T" ("B") ("Box" ((HashBag "T") $x (@rest $rs)))))))
(mode obs (in $x) (out $y) (sorts "T" "T") (observe ~>))
"""
    pair = proofs(replies, 'obs ("P") ("K")', 2, 2, "complete")
    for choice, name in enumerate(("A", "B")):
        selected = f"(matched (choose {choice})"
        assert sum(selected in proof for proof in pair) == 1
        [proof] = proofs(replies, f'obs ("Ask") ("{name}")', 2, 1, "complete")
        assert selected in proof

    # The answer at height one is Base regardless of pauses.
    # A rule with k repeated premises gives N(h+1) = 1 + N(h)**k.
    cycle = """(step one)
(native-binder lam)
(result-sort "Cycle" "T")
(result-sort "Ok" "T")
(mode obs (in $x) (out $y) (sorts "T" "T") (observe ~>))
"""
    base = '(rewrite "Base" (at "T" ("Cycle") ~> ("Ok")))'
    for k in (1, 2):
        premises = " ".join(['(step "T" ("Cycle") $y)'] * k)
        loop = f'(rewrite "Loop" (at "T" ("Cycle") ~> $y (when {premises})))'
        for pair in ((base, loop), (loop, base)):
            count = 0
            for height in range(1, 4):
                count = 1 + count ** k
                proofs(cycle + "\n".join(pair), 'obs ("Cycle") ("Ok")', height, count, "pending")

    # An infinite chain of representatives leaves proof enumeration open.
    # An ordinary request needs just its first proof.
    aliases = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "Alias" "T")
(congruence "Alias" 0 "T")
(equation "Unfold" (at "T" ("Alias" $x) = $x))
(mode use (in))
(infer Use (prove "T" ("Alias" ("A")) = ("A")) --- (use))
"""
    assert run(aliases, "(derive (use))")[-1] == "(queried use answered)"
    proofs(aliases, "use", 2, 1, "pending")

    # A cycle on a branch dropped by a later guard supplies no further
    # proofs of top. A cycle that actually contributes stays pending.
    isolated = """(mode p (in $v))
(mode top (in $v))
(infer Leaf --- (p A))
(infer Cycle (p A) --- (p A))
(infer Dead (p A) (check (= A B)) --- (top A))
(infer Live --- (top A))
"""
    proofs(isolated, "top A", 2, 1, "complete")
    proofs(isolated, "p A", 3, 3, "pending")
    connected = isolated.replace("(check (= A B))", "(check (= A A))")
    proofs(connected, "top A", 3, 3, "pending")

    # Nullary symbols have just one representation in a call. A repeated
    # hint also offers only one instance of a single declared rule.
    projection = """(space set)
(native-binder lam)
(telescope A (result T))
(telescope B (result T))
(mode leaf (in $x) (sorts T))
(mode choice (in))
(infer E --- (leaf A))
(infer F --- (leaf B))
(infer Choice (($x T)) (leaf $x) --- (choice))
"""
    selected = proofs(projection, "choice", 3, 2, "pending")
    assert any('("x" A)' in p for p in selected) and any('("x" B)' in p for p in selected)
    for hint in ("", " (suggest A A)"):
        plain = run(projection, f"(derive (choice){hint})")
        witnesses = [s for s in plain if s.startswith("(derivation ")]
        assert witnesses and len(witnesses) == len(set(witnesses)), plain

    # A proof rejected at its own sort cannot displace a valid sibling,
    # refute absence, or authorize a change to the store.
    bad = FORMATION.replace("(infer Good (helper A) --- (sub A Ok))", "")
    commands = """(admit StoreNegative (read (fireNegative)) (absent (sub A)) --- Missing)
(admit StorePositive (read (firePositive)) (sub A Ok) --- Found)
(fire firePositive)
(fire fireNegative)
"""
    for program, answer, published in ((FORMATION, "answered", "Found"), (bad, "refused", "Missing")):
        for query in ("(query top A)", "(derive top A)", "(derive (top A Ok))"):
            assert run(program, query)[-1] == f"(queried top {answer})"
        writes = [s for s in run(program, commands) if s.startswith("(published ")]
        assert writes == [f"(published {published})"], writes
    [absence] = proofs(bad, "no_sub", 1, 1, "complete")
    assert run(FORMATION, f"(read-judgment {absence})") == ["(judgment-proof invalid)"]


def check_delayed_input(run):
    # Other's guard depends on an input unknown supplied by Some. There
    # are two witnesses. Neither proves Other for every value of y.
    program = """(step one)
(result-sort "a" "S") (result-sort "b" "S") (result-sort "q" "S")
(object-signature)
(mode other (in $x) (sorts "S"))
(infer Other (($x "S")) (check (apart $x ("q"))) --- (other $x))
(mode some (in $x) (sorts "S"))
(infer Some (($x "S") ($y "S")) (other $y) --- (some $x))
"""
    for request in ('(query some ("q"))', '(query (some ("q")))'):
        assert run(program, request)[-1] == "(queried some answered)"
    assert run(program, '(query other ("q"))') == ["(queried other refused)"]
    result = run(program, "(query other $x)")
    assert result[-1] == "(queried other answered)", result
    assert sorted(s.split(" (evidence")[0] for s in result if s.startswith("(answer ")) == [
        f'(answer other arguments (instance ($x ("{v}")))' for v in ("a", "b")], result
    # A cycle makes the same product unbounded. A finite list of
    # suggestions cannot certify that this was the last answer.
    recursive = program + '(result-sort "f" "S") (congruence "f" 0 "S")\n'
    previous = set()
    for fuel in (1500, 4000):
        prefix = run(f"(budget {fuel})\n" + recursive, "(query other $x)")
        assert prefix[-1] == "(queried other incomplete)", prefix
        rows = [s.split(" (evidence")[0] for s in prefix if s.startswith("(answer ")]
        # Exactly the initial values of the unary grammar, excluding q itself.
        layer = ['("a")', '("b")', '("q")']
        expected = []
        while len(expected) < len(rows):
            expected.extend(f'(answer other arguments (instance ($x {t}))' for t in layer if t != '("q")')
            layer = [f'("f" {t})' for t in layer]
        assert rows == expected[:len(rows)] and len(rows) >= 5 and previous < set(rows), prefix
        previous = set(rows)
    result = run(program, '(derive some ("q"))')
    assert result[-1] == "(queried some answered)", result
    proofs = [line for line in result if line.startswith("(derivation ")]
    assert len(proofs) == 2, result
    for value in ('("a")', '("b")'):
        [proof] = [p for p in proofs if f'("y" {value})' in p]
        [ok] = run(program, f'(read-judgment {proof} (conclusion (some ("q"))))')
        assert ok.startswith("(judgment-proof checked "), ok
        bad = proof.replace(value, '("q")')
        assert run(program, f"(read-judgment {bad})") == ["(judgment-proof invalid)"]


def check_endpoints(run):
    program = """(step one)
(native-binder lam)
(result-sort "A" "P") (result-sort "B" "P") (result-sort "C" "P")
(rewrite "AB" (at "P" ("A") ~> ("B")))
(rewrite "BC" (at "P" ("B") ~> ("C")))
(object-signature)
(mode one (in $x) (out $y) (sorts "P" "P"))
(mode reaches (in $x) (out $y) (sorts "P" "P"))
(mode ends (in $x) (sorts "P"))
(mode avoids (in $x $y) (sorts "P" "P"))
(infer One (($x "P") ($y "P")) (prove "P" $x ~> $y) --- (one $x $y))
(infer Path (($x "P") ($y "P")) (prove "P" $x ~>* $y) --- (reaches $x $y))
(infer End (($x "P") ($y "P")) (absent (prove "P" $x ~> $y)) --- (ends $x))
(infer Avoid (($x "P") ($y "P")) (absent (prove "P" $x ~> $y)) --- (avoids $x $y))
"""
    def proofs(theory, relation, dests):
        trace = run(theory, f'(derive {relation} ("A"))')
        answers = [s.split(" (evidence")[0] for s in trace if s.startswith("(answer ")]
        assert sorted(answers) == [f'(answer {relation} (arguments ("{d}"))' for d in dests], trace
        assert trace[-1] == f"(queried {relation} answered)", trace
        steps = [s for s in trace if s.startswith("(derivation ")]
        assert len(steps) == len(dests)
        for proof in steps:
            [ok] = run(theory, f"(read-judgment {proof})")
            assert ok.startswith("(judgment-proof checked "), ok

    proofs(program, "one", "B")
    proofs(program, "reaches", "ABC")
    proofs(program + '(rewrite "AC" (at "P" ("A") ~> ("C")))', "one", "BC")
    assert run(program, '(query one ("C"))') == ["(queried one refused)"]
    assert run(program, '(query ends ("A"))') == ["(queried ends refused)"]
    assert run(program, '(query avoids ("A") ("B"))') == ["(queried avoids refused)"]
    assert run(program, '(query avoids ("A") ("C"))')[-1] == "(queried avoids answered)"
    # An irrelevant witness in an instance must never turn a universal
    # absence into absence of the one edge to that witness.
    trace = run(program, '(derive ends ("C"))')
    assert trace[-1] == "(queried ends answered)", trace
    [proof] = [s for s in trace if s.startswith("(derivation ")]
    assert run(program, f"(read-judgment {proof})")[0].startswith("(judgment-proof checked ")
    for dest in "AB":
        grown = program + f'(rewrite "new" (at "P" ("C") ~> ("{dest}")))'
        assert run(grown, f"(read-judgment {proof})") == ["(judgment-proof invalid)"]


def check_unknown_sources(run):
    """Reverse equality evidence only. Directed goals require actual predecessors."""
    data = """(step one)
(native-binder lam)
(result-sort "A" "P") (result-sort "B" "P") (result-sort "C" "P")
(object-signature)
"""
    equations = data + """(result-sort "F" "P") (congruence "F" 0 "P")
(result-sort "Wrap" "P") (congruence "Wrap" 0 (Arrow "P" "P"))
(equation "AB" (at "P" ("A") = ("B")))
(equation "BC" (at "P" ("B") = ("C")))
(mode inputs (in $v) (out $u) (sorts "P" "P"))
(infer Inputs (($u "P") ($v "P")) (prove "P" $u = $v) --- (inputs $v $u))
(mode fixed (in $v) (out $u) (sorts "P" "P"))
(infer Fixed (($u "P") ($v "P")) (prove "P" ("F" $u) = $v) --- (fixed $v $u))
"""
    directed = data + """(rewrite "AB" (at "P" ("A") ~> ("B")))
(rewrite "BC" (at "P" ("B") ~> ("C")))
(mode inputs (in $v) (out $u) (sorts "P" "P"))
(infer Inputs (($u "P") ($v "P")) (prove "P" $u ~> $v) --- (inputs $v $u))
(mode prior (in $v) (out $u) (sorts "P" "P"))
(infer Prior (($u "P") ($v "P")) (prove "P" $u ~>* $v) --- (prior $v $u))
"""

    def answers(source, command, names, fmt='("{}")'):
        kind = command.split()[0]
        result = run(source, f"(derive {command})")
        status = "answered" if names else "refused"
        assert result[-1] == f"(queried {kind} {status})", result
        rows = [r.split(" (evidence")[0] for r in result if r.startswith("(answer ")]
        assert sorted(rows) == [f"(answer {kind} (arguments {fmt.format(n)})" for n in names], result
        proofs = [r for r in result if r.startswith("(derivation ")]
        assert len(proofs) == len(names), result
        for proof in proofs:
            [ok] = run(source, f"(read-judgment {proof})")
            assert ok.startswith("(judgment-proof checked "), ok
            if "(symmetry " in proof:
                # The same endpoints still hold, but this citation no longer does.
                changed = proof.replace('"AB"', '"BC"', 1) if '"AB"' in proof else proof.replace('"BC"', '"AB"', 1)
                assert changed != proof
                assert run(source, f"(read-judgment {changed})") == ["(judgment-proof invalid)"]

    for v in "ABC":
        answers(equations, f'inputs ("{v}")', "ABC")
        answers(equations, f'fixed ("F" ("{v}"))', "ABC")
        answers(equations, f'inputs ("Wrap" (x. ("F" ("{v}"))))', "ABC", '("Wrap" (lam ("F" ("{}"))))')
    for v, before, earlier in [("A", "", "A"), ("B", "A", "AB"), ("C", "B", "ABC")]:
        answers(directed, f'inputs ("{v}")', before)
        answers(directed, f'prior ("{v}")', earlier)
    # Adding a recursive constructor prevents a finite source listing.
    # Genuine predecessors must still be found in the enumerated prefix.
    recursive = '(budget 3500)\n' + directed.replace(
        '(object-signature)', '(result-sort "f" "P") (congruence "f" 0 "P") (object-signature)')
    for relation, names in [("inputs", "B"), ("prior", "ABC")]:
        rows = run(recursive, f'(query {relation} ("C"))')
        assert rows[-1] == f"(queried {relation} incomplete)", rows
        assert sorted(r.split(" (evidence")[0] for r in rows if r.startswith("(answer ")) == [
            f'(answer {relation} (arguments ("{n}"))' for n in names], rows


def check(command, path):
    def run(program, commands):
        path.write_text(program + "\n" + commands + "\n")
        return subprocess.run([*command, path], text=True, capture_output=True,
                              check=True).stdout.splitlines()

    def derive(program, goal, hints=""):
        trace = run(program, f"(derive ({goal}){hints})")
        assert trace[-1] == f"(queried {goal} answered)", trace
        [proof] = [line for line in trace if line.startswith("(derivation ")]
        checked = run(program, f"(read-judgment {proof} (conclusion ({goal})))")
        assert checked[0].startswith("(judgment-proof checked "), checked
        return proof

    path.write_text("(mode a (in)) (infer A --- (a)) (Loose $x) (query a)\n")
    opened = subprocess.run([*command, path], text=True, capture_output=True)
    assert opened.returncode == 2 and "entry store as closed terms" in opened.stderr, opened
    check_inert_declarations(run)
    check_state_readings(run)
    check_observations(run)
    check_families(run, derive)
    check_delayed_input(run)
    check_endpoints(run)
    check_unknown_sources(run)

    # A complete request is independent of the two ways to write a
    # nullary result. The success requires finding Give's argument.
    outputless = """(native-binder lam)
(result-sort "Z" "Nat")
(result-sort "S" "Nat")
(congruence "S" 0 "Nat")
(mode give (in) (out $p) (sorts "Nat"))
(mode test (in) (out) (sorts))
(infer Give (($n "Nat")) --- (give $n))
(infer Test (give ("Z")) --- (test))
"""
    expected = derive(outputless, "test")
    for request in ("(derive test)", "(derive test (out))"):
        trace = run(outputless, request)
        assert trace[-1] == "(queried test answered)" and expected in trace, trace
    # Give has an answer for every Nat. Replay needs its typed context.
    answer, proof, evidence, status = run(outputless, "(derive give)")
    context = '(context (binding @0 "Nat"))'
    assert answer == f"(answer give (arguments @0) {context} (evidence 1))", answer
    assert evidence == "(evidence 1 Give (parents))" and status == "(queried give answered)"
    [ok] = run(outputless, f"(read-sequent {context} {proof})")
    assert ok.startswith("(sequent-proof checked "), ok
    assert run(outputless, f"(read-sequent (context) {proof})") == ["(sequent-proof invalid)"]

    # A closed argument can share a formation proof at its own sort
    # within this derivation. A change to either sort requires a new proof.
    closed_ports = """(native-binder lam)
(telescope A (result Point))
(telescope B (result Other))
(mode both (in $f $g) (sorts (Arrow Point Point) (Arrow Point Point)))
(mode root (in))
(infer Pair ($f $g) --- (both $f $g))
(infer Root (both (x. A) (y. A)) --- (root))
"""
    proof = derive(closed_ports, "root")
    for changed in (closed_ports.replace("Point Point)))", "Point Other)))"),
                    closed_ports.replace("A (result Point)", "A (result Other)")):
        assert run(changed, "(derive (root))")[-1] == "(queried root refused)"
        assert run(changed, f"(read-judgment {proof})") == ["(judgment-proof invalid)"]

    # Two uses of one local name must agree about its sort.
    open_ports = """(telescope A (result Point))
(mode first (in $v) (sorts Point))
(mode second (in $v) (sorts Other))
(mode result (in))
(infer G ($x) --- (first $x))
(infer B ($x) --- (second $x))
(infer Bound (fresh $p (first $p) (second $p)) --- (result))
"""
    proof = derive(open_ports.replace("(sorts Other)", "(sorts Point)"), "result")
    assert run(open_ports, "(derive (result))")[-1] == "(queried result refused)"
    assert run(open_ports, f"(read-judgment {proof})") == ["(judgment-proof invalid)"]

    for name in ("later", "shadow", "shared", "nested"):
        proof = derive(SCOPES, name)
        if name == "later":
            # Use the first sibling's name in the second sibling's proof.
            forged = proof.replace("(arguments @1)", "(arguments @0)")
            assert forged != proof
            result = run(SCOPES, f"(read-judgment {forged})")
            assert result == ["(judgment-proof invalid)"], result
    for name in ("crossed", "formal"):
        trace = run(SCOPES, f"(derive ({name}))")
        assert trace[-1] == f"(queried {name} refused)", trace
        assert not any(line.startswith("(answer ") for line in trace), trace

    # The suggested identity may use the visible second name only.
    listed = SCOPES + """
(mode token (in $v) (sorts Point))
(family local token)
(mode emit (in) (out $w) (sorts Point))
(mode listed (in))
(infer Choose (($w Point)) --- (emit $w))
(infer Listed
  (fresh ($a Point) (copy $a $a))
  (fresh ($b Point) (with (local $b) (emit $y)) (check (= $y $b))) --- (listed))
"""
    proof = derive(listed, "listed", " (suggest (x. x))")
    binding = '("w" @1)'
    assert binding in proof, proof
    forged = proof.replace(binding, binding.replace("@1", "@0"))
    assert run(listed, f"(read-judgment {forged})") == ["(judgment-proof invalid)"]

    early = LATE + "(infer Early (fresh $f (apply (@apply $f A))) --- (through))"
    assert run(early, "(derive (root))")[-1] == "(queried root undecided)"
    late = early + "\n(infer Known (second) --- (through))"
    joint = LATE + "(infer Joint (fresh $f (apply (@apply $f A)) (function $f)) --- (through))"
    for hints in ("", " (suggest A)"):
        proof = derive(late, "root", hints)
        assert "@apply" not in proof and "(parents 1)" in proof, proof
        proof = derive(joint, "root", hints)
        assert "@apply" in proof and "(parents 1 2)" in proof, proof

    # Neither subproof knows the sort of f. They impose different
    # conditions on its result. Only the caller can separate them.
    tied = LATE.replace("(mode through (in))", "(mode through (in $f))").replace(
        "(infer Root (through) --- (root))",
        "(infer Root (fresh $f (through $f) (function $f)) --- (root))")
    tied += """
(telescope B (result Other))
(mode bad (in $v) (sorts Other))
(infer Bad ($v) --- (bad $v))
(infer Cycle (through $f) --- (through $f))
"""
    wrong = "(infer Wrong (bad (@apply $f A)) --- (through $f))"
    right = "(infer Right (apply (@apply $f A)) --- (through $f))"
    for order in ((wrong, right), (right, wrong)):
        proof = derive(tied + "\n".join(order), "root")
        assert "@apply" in proof and "(parents 1 2)" not in proof, proof
    assert run(tied + wrong, "(derive (root))")[-1] == "(queried root refused)"

    for test in ("(= $x A)", "(/= $x A)", "(= (Box $x) (Box A))"):
        source = NEGATIVE + f"(infer Test (check {test}) --- (possible))"
        proof = derive(source, "possible", " (suggest A B)")
        assert "(instance " in proof, proof

    closed = NEGATIVE + "(infer Test (check (= A B)) --- (possible))"
    proof = derive(closed, "missing")
    # Equality determines x. A witness for possible invalidates the
    # earlier negative proof and prevents publication.
    for guard in ("(= $x A)", "(= (Box $x) (Box A))"):
        program = NEGATIVE + f"(infer Test (check {guard}) --- (possible))"
        result = run(program, "(query possible)\n(query missing)\n(fire publish)")
        assert result == ["(answer possible arguments (evidence 1))", "(evidence 1 Test (parents))",
                          "(queried possible answered)", "(queried missing refused)", "(fired publish refused)"], result
        assert run(program, f"(read-judgment {proof})") == ["(judgment-proof invalid)"]
    for guard in ("(/= $x B)", "(apart $x B)", "(< $x 2)", "(<= 1 $x)", "(kind $x name)"):
        program = NEGATIVE + f"(infer Test (check {guard}) --- (possible))"
        result = run(program, "(query possible)\n(query missing)\n(fire publish)")
        assert result == ["(queried possible undecided)", "(queried missing undecided)",
                          "(fired publish undecided)"], (guard, result)
        replay = run(program, f"(read-judgment {proof})")
        assert replay == ["(judgment-proof undecided)"], (guard, replay)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "scope.tcalc"
        check([sys.argv[1], "--lang", "tcalc", "--space-engine", "native"], source)
        if len(sys.argv) > 2:
            check([sys.argv[2]], source)
    print("PASS: lexical ancestry, alternative proofs, sibling replay and open guards at publication")
