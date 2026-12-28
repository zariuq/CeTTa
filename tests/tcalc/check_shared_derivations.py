#!/usr/bin/env python3
"""Replay ordinary and shared receipts through the same judgment checker."""

import argparse
from pathlib import Path
import re
import subprocess

from guest_derivations import (
    ComputationError, computed, fold_table, forms, proof_statement, proposals, shared as write_table,
)


APART = """(mode apart (in $x $y))
(infer apart (check (/= $x $y)) --- (apart $x $y))
"""

# The proof of `all` has a judgment for each member of a set, that of `some` the place of one member of a bag.
MEMBERS = """(step one)
(native-binder lam)
(result-sort "Red" "Item")
(result-sort "Blue" "Item")
(result-sort "Done" "Item")
(result-sort "Items" "Members")
(result-sort "All" "Item")
(congruence "All" 0 "Members")
(result-sort "Some" "Item")
(congruence "Some" 0 (HashBag "Item"))
(collection "Items" set (rest (HashSet "Item")) (sort "Members"))
(rewrite "All" (at "Item" ("All" ("Items" (@rest $items))) ~> ("Done")
  (when (each (HashSet "Item") $items (x. (relation "ok" (sorts "Item") x))))))
(rewrite "Some" (at "Item" ("Some" $items) ~> $item (when (relation "in" (sorts (HashBag "Item") "Item") $items $item))))
(object-signature)
(mode ok (in 0) (out) (sorts "Item"))
(mode all (in) (out) (sorts))
(mode some (in) (out) (sorts))
(collection-members "in" (sorts (HashBag "Item") "Item"))
(infer Red --- (ok ("Red")))
(infer Blue --- (ok ("Blue")))
"""

# A step to a set, a judgment about it, and one that claims that the set is not the set of the same members.
STEP = """(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "go" "S")
(result-sort "box" "S")
(congruence "box" 0 (HashSet "T"))
(rewrite "Go" (at "S" ("go") ~> ("box" ((HashSet "T") ("b") ("a")))))
(object-signature)
(mode reaches (in 0 1) (out) (sorts "S" "S"))
(mode other (in) (out) (sorts))
(infer reaches (($x "S") ($y "S")) (prove "S" $x ~> $y) --- (reaches $x $y))
(infer other (($y "S")) (prove "S" ("go") ~> $y) (check (/= $y ("box" ((HashSet "T") ("a") ("b"))))) --- (other))
"""

# Premises that read a set from the store, or a member from a set, and one that puts a set together.
READS = """(native-binder lam)
(signature (carrier set set))
(kept (set b a))
(mode has (in $x))
(infer has (read (kept (set b $x))) --- (has $x))
(mode is (in $x))
(infer is (read (kept $x)) --- (is $x))
(mode among (in $x $y))
(infer among (read (set b $x) :in $y :carrier set) --- (among $x $y))
(mode adds (in $x $y))
(infer adds (= $y (set b $x)) --- (adds $x $y))
"""

# A rule whose premise is a judgment about a set.
RELATION = """(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "c" "T")
(result-sort "ask" "S")
(congruence "ask" 0 "T")
(result-sort "done" "S")
(object-signature)
(mode ok (in 0) (out) (sorts (HashSet "T")))
(mode reaches (in 0 1) (out) (sorts "S" "S"))
(infer reaches (prove "S" $x ~> $y) --- (reaches $x $y))
(infer known (($x (HashSet "T"))) --- (ok $x))
(rewrite "Ask" (at "S" ("ask" $x) ~> ("done") (when (relation ok (sorts (HashSet "T")) ((HashSet "T") $x ("b"))))))
"""

# A bag that is flattened and has a unit. What an inference says about the parts of
# a bag is read from the bag as it is written, not from its value.
GROUPS = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Unit" "T")
(result-sort "Items" "T")
(collection "Items" bag (rest (HashBag "T")) (sort "T") flatten (unit ("Unit")))
(object-signature)
(mode ok (in 0) (out) (sorts "T"))
(infer OkB --- (ok ("B")))
(infer OkUnit --- (ok ("Unit")))
(infer OkPair (($x "T") ($y "T")) (ok $x) (ok $y) --- (ok ("Items" $x $y)))
"""

# The premise of `ok` is about its unknown alone, the conclusion applies it.
FORMS = """(native-binder lam)
(result-sort Arrow "Sort")
(congruence Arrow 0 "Sort")
(congruence Arrow 1 "Sort")
(result-sort "T" "Sort")
(telescope "g" (result (Arrow "T" "T")))
(telescope "h" (result (Arrow "T" "T")))
(telescope "all" (Pi (Arrow "T" "T") (f. (result "T"))))
(object-signature)
(mode short (in 0) (out) (sorts (Arrow "T" "T")))
(mode ok (in 0) (out) (sorts "T"))
(infer short --- (short ("g")))
(infer ok (($f (Arrow "T" "T"))) (short $f) --- (ok ("all" (x. (@apply $f x)))))
"""

PAIR = """(space set)
(native-binder lam)
(mode pair (in $u $v) (out $r))
(mode unit (in $x))
(infer leaf --- (unit $a))
(infer pair (unit $a) (unit $b) (unit $a) --- (pair $a $b (Pair $a $b)))
"""

SCOPE = """(space set)
(native-binder lam)
(mode given (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode doubled (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode packed (in))
(family local given)
(infer Twice (given $n $v) (prove (Tagged $n) $v = $v) (given $n $v) --- (doubled $n $v))
(infer Pack (fresh ($n Nat) (fresh ($v (Tagged $n))
  (with (local $n $v) (doubled $n $v)))) --- (packed))
"""


CALLS = """(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Join" "T")
(result-sort "Pair" "T")
(congruence "Join" 0 "T")
(congruence "Join" 1 "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(rewrite "First" (at "T" ("A") ~> ("a")))
(rewrite "Second" (at "T" ("B") ~> ("b")))
(rewrite "Join" (at "T" ("Join" $x $y) ~> ("Pair" $a $b) (when (step "T" $x $a) (step "T" $y $b) (step "T" $x $a))))
"""

BETA = """(step one)
(native-binder lam)
(result-sort "ULam" "T")
(congruence "ULam" 0 (Arrow "T" "T") (body "T"))
(result-sort "App" "T")
(congruence "App" 0 "T")
(congruence "App" 1 "T")
(rewrite "Beta" (at "T" ("App" ("ULam" (x. (@apply $b x))) $a) ~> (@apply (x0. (@apply $b x0)) $a)))
"""

FIELD_SORTS = """(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "S")
(result-sort "Duo" "T")
(congruence "Duo" 0 "T")
(congruence "Duo" 1 "S")
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(result-sort "Left" "T")
(congruence "Left" 0 (Arrow "T" "T") (body "T"))
(result-sort "Right" "T")
(congruence "Right" 0 (Arrow "S" "T") (body "T"))
(result-sort "Use" "T")
(congruence "Use" 0 "T")
"""


def proof_table():
    terms = []

    def add(data):
        terms.append(data)
        return str(len(terms))

    def app(head, *args):
        return add("(" + " ".join(("app", f'"{head}"', *args)) + ")")

    return terms, add, app


def doubled_proof(depth, *, indexed=False, unused=False, drop=False, change_input=False):
    """Both the subject and its derivation double at each level."""
    declarations = """(step one)
(native-binder lam)
(result-sort "T" "Sort")
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "J" "T")
(congruence "J" 0 "T")
(congruence "J" 1 "T")
"""
    if unused:
        declarations += '(telescope "Unused" (Pi "T" (x. (result "T"))))\n'
    if indexed:
        declarations += '(telescope "Pair" (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result A))))))))\n'
    else:
        declarations += """(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
"""
    argument = '("T") ' if indexed else ""
    declarations += f"""(rewrite "Here" (at "T" ("J" ("a") ("a")) ~> ("a")))
(rewrite "Both" (at "T" ("J" $t ("Pair" {argument}$p $q)) ~> ("a")
  (when (step "T" ("J" $t $p) ("a")) (step "T" ("J" $t $q) ("a")))))
"""
    terms, add, app = proof_table()
    sort, j, pair = add('"T"'), add('"J"'), add('"Pair"')
    inputs = [app("@tuple", sort)] if indexed else []
    leaf = tree = app("@tuple", add('"a"'))
    here = app("@tuple", app("at"))
    proof = app("witness", app("rewrite", add('"Here"'), here, leaf))
    both = add('"Both"')
    for i in range(depth):
        child = app("step", sort, app("@tuple", j, leaf, tree), leaf, proof)
        copies = 1 if drop and i + 1 == depth else 2
        cited = app("premises", *([child] * copies))
        proof = app("witness", app("rewrite", both, here, leaf, cited))
        tree = app("@tuple", pair, *inputs, tree, tree)
    tag = app("@tuple", add('"b"')) if change_input else leaf
    root = app("prove", sort, app("@tuple", j, tag, tree), app("~>"), leaf, proof)
    return declarations + f"(check-proof (shared (terms {' '.join(terms)}) {root}))"


def shared_comparison(*, dependent=False, unused=False, bound=False, changed=False):
    """A two-step proof over a shared tree with 131072 leaf occurrences."""
    declarations = """(step one)
(native-binder lam)
(result-sort "T" "Sort")
(result-sort "Leaf" "T")
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(result-sort "Goal" "T")
(congruence "Goal" 0 "T")
(congruence "Goal" 1 "T")
"""
    if unused:
        declarations += '(telescope "Unused" (Pi "T" (x. (result "T"))))\n'
    if dependent:
        declarations += '(telescope "Test" (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result A))))))))\n'
    else:
        declarations += """(result-sort "Test" "T")
(congruence "Test" 0 "Sort")
(congruence "Test" 1 "T")
(congruence "Test" 2 "T")
"""
    if bound:
        declarations += '(result-sort "Bind" "T")\n(congruence "Bind" 0 (Arrow "T" "T") (body "T"))\n'
    declarations += """(rewrite "Same" (at "T" ("Test" ("T") $x $x) ~> ("Leaf")))
(rewrite "Use" (at "T" ("Goal" $a $b) ~> $r (when (step "T" ("Test" ("T") $a $b) $r))))
"""
    terms, add, app = proof_table()

    sort = add('"T"')
    type_arg = app("@tuple", sort)
    leaf = app("@tuple", add('"Leaf"'))
    pair = add('"Pair"')
    tree = leaf
    for _ in range(17):
        tree = app("@tuple", pair, tree, tree)
    if bound:
        body = app("@tuple", pair, tree, add("(bound 0)"))
        tree = app("@tuple", add('"Bind"'), add(f"(lam {body})"))
    other = leaf if changed else tree
    here = app("@tuple", app("at"))
    test = app("@tuple", add('"Test"'), type_arg, tree, other)
    child = app("witness", app("rewrite", add('"Same"'), here, leaf))
    cited = app("premises", app("step", sort, test, leaf, child))
    proof = app("witness", app("rewrite", add('"Use"'), here, leaf, cited))
    goal = app("@tuple", add('"Goal"'), tree, other)
    root = app("prove", sort, goal, app("~>"), leaf, proof)
    return declarations + f"(check-proof (shared (terms {' '.join(terms)}) {root}))"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    opts = parser.parse_args()
    binary = opts.cetta.resolve(strict=True)
    work = opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def run(label, program, malformed=False, *, budget=None):
        source = work / f"{label}.tcalc"
        source.write_text(program + "\n")
        profile = ["--profile", f"budget={budget}"] if budget is not None else []
        result = subprocess.run([binary, "--lang", "tcalc", *profile, source], text=True, capture_output=True)
        if malformed:
            assert result.returncode == 2 and "error:" in result.stderr, (label, result)
            assert "proof checked" not in result.stdout, label
        elif result.returncode:
            raise RuntimeError(f"{label} failed: {result.stderr[:500]}")
        return result.stdout

    def derive(label, theory, goal, shared=True):
        end = " (shared)" if shared else ""
        trace = run(label, f"{theory}(derive {goal}{end})")
        [proof] = [t for t in trace.splitlines() if t.startswith("(derivation ")]
        assert proof.startswith("(derivation (terms ") == shared, (label, proof[:200])
        return proof

    def read(label, theory, proof, status="checked", observation=""):
        trace = run(label, f"{theory}(read-judgment {proof} {observation})")
        assert trace.startswith(f"(judgment-proof {status}"), (label, trace[:300])
        return trace

    # The outermost binder closes index 65535. One index farther is
    # loose. A closed term still has to be a proof to earn acceptance.
    def deeply_bound(index):
        depth = 1 << 16
        bodies = ' '.join(f'(lam {k})' for k in range(1, depth + 1))
        return ('(step one) (native-binder lam) '
                f'(check-proof (shared (terms (bound {index}) {bodies}) {depth + 1}))')

    assert "(proof invalid-witness " in run("deep-bound", deeply_bound(65535))
    run("deep-loose", deeply_bound(65536), malformed=True)

    x = "(x. (Pair x 99999999999999999999))"
    y = '"99999999999999999999"'
    goal = f"pair {x} {y}"
    plain = derive("plain", PAIR, goal, False)
    shared = derive("shared", PAIR, goal)
    claim = f"(conclusion (pair {x} {y} (Pair {x} {y})))"
    for label, receipt in (("plain", plain), ("shared", shared)):
        assert "(parents 1 2 1)" in receipt
        read(label + "-read", PAIR, receipt, observation=claim)
        read(label + "-wrong-root", PAIR, receipt, "invalid", claim.replace(y, "0"))
        for case, ids in (("order", "2 1 1"), ("omitted", "1 2"), ("different", "1 2 2")):
            read(label + "-" + case, PAIR, receipt.replace("(parents 1 2 1)", f"(parents {ids})"), "invalid")
    # A proof is written the same way whatever was asked before it.
    for label, earlier in (("operand", f'unit ({y} "a")'), ("swapped", f"pair {y} {x}")):
        trace = run("after-" + label, f"{PAIR}(derive {earlier})(derive {goal} (shared))")
        assert shared in trace.splitlines(), label
    # A guest can freely use the same head as the observation at a term position.
    derive("guest-head", PAIR, "unit (shared)", False)
    assert shared.count(y) == 1
    for tag, replacement in (("zero", "0"), ("forward", "9999"), ("wrong-kind", '"one"')):
        forged = re.sub(r"\(lam \d+\)", f"(lam {replacement})", shared, count=1)
        assert forged != shared
        run(tag, f"{PAIR}(read-judgment {forged})", malformed=True)
    unused = shared.replace(") (inference", ' (app "Unused")) (inference', 1)
    run("unused", f"{PAIR}(read-judgment {unused})", malformed=True)

    # A term of a derivation is a value. Two orders of the members of a set or
    # a bag are one value, so that nothing derives that they differ.
    for left, right, status in [
        ("set a b", "set b a", "invalid"), ("set b a", "set c b", "checked"),
        ("bag a b a", "bag b a a", "invalid"), ("bag b a", "bag b a a", "checked"),
        ("pair a b", "pair b a", "checked"), ("pair a b", "pair a b", "invalid"),
    ]:
        terms, _, app = proof_table()
        sides = [side.split() for side in (left, right)]
        members = {name: app(name) for name in sorted({name for side in sides for name in side[1:]})}
        given = app("arguments", *(app(head, *map(members.get, names)) for head, *names in sides))
        table, returned = " ".join(terms), app("arguments")
        for label, listed, sequent in [
            ("plain", "", f"(arguments ({left}) ({right})) (arguments)"),
            ("shared", f'(terms {table} (app "arguments")) ', f"{given} {returned}"),
        ]:
            step = f"(inference (sequent 0 {sequent} (context)) 0 (fresh 0 0) (parents) (reads) (members))"
            read(f"apart-{left}-{right}-{label}".replace(" ", "-"), APART, f"(derivation {listed}{step})", status)

    # The claim of a proof stays as it is written, whatever order its members
    # have. A judgment for another member, or another place, proves nothing.
    for first, second in (("Red", "Blue"), ("Blue", "Red")):
        theory = f"""{MEMBERS}
(infer all (prove "Item" ("All" ("Items" ("{first}") ("{second}"))) ~> ("Done")) --- (all))
(infer some (prove "Item" ("Some" ((HashBag "Item") ("{first}") ("{second}") ("{first}"))) ~> ("{second}")) --- (some))
"""
        for goal, cited, other in [
            ("all", r"\(judgment 1\) \(judgment 2\)", lambda found: "(judgment 2) (judgment 1)"),
            ("some", r"\(member-proof (\d)\)", lambda found: f"(member-proof {(int(found[1]) + 1) % 3})"),
        ]:
            for table in (False, True):
                label = f"{goal}-{first}-{'shared' if table else 'plain'}"
                receipt = derive(label, theory, f"({goal})", table)
                read(label + "-read", theory, receipt)
                wrong, changed = re.subn(cited, other, receipt)
                assert changed == 1, (label, receipt)
                read(label + "-wrong", theory, wrong, "invalid")

    # A computed step is cited for the values of its terms. Its own claim can
    # write the members of a set in any order, and no order of them makes the
    # set another one.
    def box(names):
        return '("box" ((HashSet "T")' + "".join(f' ("{name}")' for name in names) + "))"

    def step(claimed):
        claim = f'"S" ("go") ~> {box(claimed)}'
        return f"(arguments {claim}) (arguments)", f'(prove {claim} (witness (rewrite "Go" (at) {box(claimed)})))'

    fields = "(fresh 0 0) (parents 1) (reads) (members)"
    for claimed in ("ab", "ba"):
        sequent, proof = step(claimed)
        first = f"(computed (sequent 2 {sequent} (context)) 2 {proof})"
        for stated, status in (("ab", "checked"), ("ba", "checked"), ("aab", "checked"), ("a", "invalid")):
            goal = f'(sequent 0 (arguments ("go") {box(stated)}) (arguments) (context))'
            read(f"step-{claimed}-{stated}", STEP, f"(derivation {first} (inference {goal} 0 {fields}))", status)
        for rule in ("1", *(f'(instance 1 ("y" {box(order)}))' for order in ("ab", "ba", "bab"))):
            last = f"(inference (sequent 1 (arguments) (arguments) (context)) {rule} {fields})"
            trace = run(f"step-{claimed}-other", f"{STEP}(read-judgment (derivation {first} {last}))")
            assert trace.startswith("(judgment-proof ") and "checked" not in trace, (claimed, rule, trace)

    for stated, status in (("ab", "checked"), ("a", "invalid")):
        terms, add, app = proof_table()
        sort, go, item, box_name = add('"S"'), app("@tuple", add('"go"')), app("HashSet", add('"T"')), add('"box"')
        member = {name: app("@tuple", add(f'"{name}"')) for name in "ab"}
        written, value = (app("@tuple", box_name, app("@tuple", item, *map(member.get, order))) for order in ("ba", stated))
        given, goal, none = app("arguments", sort, go, app("~>"), written), app("arguments", go, value), app("arguments")
        read(f"step-table-{stated}", STEP, f"(derivation (terms {' '.join(terms)}) "
             f"(computed (sequent 2 {given} {none} (context)) 2 {step('ba')[1]}) "
             f"(inference (sequent 0 {goal} {none} (context)) 0 {fields}))", status)

    # What a premise reads is a value too, however the derivation writes it. The place
    # of a member that is read counts the members of the value.
    for label, judgment, given, read_at, status in (
        ("has", 0, "a", "(reads 1) (members)", "checked"),
        ("has-other", 0, "c", "(reads 1) (members)", "invalid"),
        ("is", 1, "(set a b)", "(reads 1) (members)", "checked"),
        ("is-again", 1, "(set b a b)", "(reads 1) (members)", "checked"),
        ("is-other", 1, "(set b c)", "(reads 1) (members)", "invalid"),
        ("among", 2, "a (set c (set a b))", "(reads) (members 1)", "checked"),
        ("among-first", 2, "a (set (set b a) c)", "(reads) (members 1)", "checked"),
        ("among-place", 2, "a (set (set b a) c)", "(reads) (members 0)", "invalid"),
        ("among-other", 2, "a (set c (set b c))", "(reads) (members 1)", "invalid"),
        ("adds", 3, "a (set a b)", "(reads) (members)", "checked"),
        ("adds-turned", 3, "a (set b a)", "(reads) (members)", "checked"),
        ("adds-other", 3, "a (set b c)", "(reads) (members)", "invalid"),
    ):
        read(f"value-{label}", READS, f"(derivation (inference (sequent {judgment} (arguments {given}) (arguments) (context)) "
             f"{judgment} (fresh 0 0) (parents) {read_at}))", status)
    for members, status in (("ab", "checked"), ("ba", "checked"), ("bab", "checked"), ("b", "invalid"), ("abc", "invalid")):
        fact = '((HashSet "T")' + "".join(f' ("{name}")' for name in members) + ")"
        claim = '"S" ("ask" ("a")) ~> ("done")'
        read(f"relation-{members}", RELATION, f"(derivation (inference (sequent 0 (arguments {fact}) (arguments) (context)) 1 "
             f"(fresh 0 0) (parents) (reads) (members)) (computed (sequent 2 (arguments {claim}) (arguments) (context)) 2 "
             f'(prove {claim} (witness (rewrite "Ask" (at) ("done") (premises (judgment 1))))) (parents 1)) '
             f'(inference (sequent 1 (arguments ("ask" ("a")) ("done")) (arguments) (context)) 0 (fresh 0 0) (parents 2) (reads) (members)))',
             status)

    # An inference that tells ("g") from (x. (@apply ("g") x)) says which one it is about. The step
    # is open where it does not say it, and wrong where it names another function.
    fact = f'(inference (sequent 0 (arguments ("g")) (arguments) (context)) 0 {fields.replace("(parents 1)", "(parents)")})'
    for label, named, body, status in (
        ("named", '(instance 1 ("f" ("g")))', "g", "checked"),
        ("unnamed", "1", "g", "undecided"),
        ("longer", '(instance 1 ("f" (x. (@apply ("g") x))))', "g", "invalid"),
        ("other", '(instance 1 ("f" ("g")))', "h", "invalid"),
    ):
        claim = f'(sequent 1 (arguments ("all" (x. (@apply ("{body}") x)))) (arguments) (context))'
        read(f"function-{label}", FORMS, f"(derivation {fact} (inference {claim} {named} {fields}))", status)

    # ("Items" ("B") ("Unit")) is ("B"), and its own proof has a parent for each of the
    # two parts. ("A") has no proof, whatever stands beside it.
    def ok(term, rule, *parents):
        return (f"(inference (sequent 0 (arguments {term}) (arguments) (context)) {rule} "
                f"(fresh 0 0) (parents {' '.join(map(str, parents))}) (reads) (members))")

    parts = f"{ok('("B")', 0)} {ok('("Unit")', 1)}"
    for label, term, parents, status in (
        ("unit", '("Items" ("B") ("Unit"))', (1, 2), "checked"),
        ("order", '("Items" ("Unit") ("B"))', (2, 1), "checked"),
        ("parents", '("Items" ("Unit") ("B"))', (1, 2), "invalid"),
        ("nested", '("Items" ("Items" ("B") ("B")) ("Unit"))', (1, 2), "invalid"),
        ("other", '("Items" ("A") ("Unit"))', (1, 2), "invalid"),
    ):
        read(f"group-{label}", GROUPS, f"(derivation {parts} {ok(term, 2, *parents)})", status)
    grouped = ok('("Items" ("B") ("Unit"))', 2, 1, 2)
    for label, term, status in (
        ("value", '("Items" ("B") ("B"))', "checked"),
        ("written", '("Items" ("Items" ("B") ("Unit")) ("B"))', "checked"),
        ("again", '("Items" ("Items" ("B") ("Unit")) ("Items" ("Unit") ("B")))', "checked"),
        ("more", '("Items" ("Items" ("B") ("B")) ("B"))', "invalid"),
    ):
        last = ok(term, 2, 3, 1)
        read(f"group-of-groups-{label}", GROUPS, f"(derivation {parts} {grouped} {last})", status)

    scoped = derive("dependent", SCOPE, "(packed)")
    assert "(parents 1 2 1)" in scoped and "(binding " in scoped
    read("dependent-read", SCOPE, scoped, observation="(conclusion (packed))")
    details = read(
        "dependent-citations", SCOPE, scoped, observation="(instances scopes computations citations)"
    )
    assert "(instances " in details and "(premises " in details and "(computations " in details
    moved = scoped.replace("(name 0)", "(name 9)")
    assert scoped != moved
    read("wrong-scope", SCOPE, moved, "invalid")

    # Force sharing through a partial assignment and replay it.
    example = Path(__file__).parent / "higher_order/apartness.tcalc"
    theory = example.read_text().split("(query ", 1)[0]
    assigned = derive("candidate", theory, "(other A B) (suggest A B)")
    assert '(instance 1 ("v" ' in assigned
    read("candidate-read", theory, assigned, observation="(conclusion (other A B))")

    # A complete claim and a witness under a separately supplied conclusion
    # both go through the ordinary sorted proof checker.
    source = '("Join" ("A") ("B"))'
    target, payload = computed(binary, CALLS, "T", source, 500000)
    assert target == '("Pair" ("a") ("b"))'
    # Sending calls directly to a shared destination yields the exact
    # same proof, even with earlier entries outside the current support.
    table = ['"earlier"']

    def append(node):
        table.append(node)
        return str(len(table))

    [(value, end)] = proposals(binary, CALLS, "T", source, 500000, add=append)
    assert (value, write_table(table, end)) == (target, payload)
    for slot in ("0", "-1", "1", "2"):
        try:
            fold_table([("lam", slot)], "1", append)
        except ValueError:
            continue
        raise AssertionError("a forward or missing reference entered the proof table")
    [links] = re.findall(r'\(app "premises" (\d+ \d+ \d+)\)', payload)
    first, second, third = links.split()
    assert first == third and first != second
    query = f'(read-proof "T" {source} ~> {target} {payload})'
    correct = run("rewrite-shared", CALLS + query)
    assert "(proof checked " in correct and correct.count('rewrite "First"') == 2
    written = f'(prove "T" {source} ~> {target} {payload})'
    [original] = forms(written)
    [statement] = forms(written, statement=True)
    assert statement == (*original[:5], ("shared",))
    for incomplete in (written[:-1], written[:-2], written + ")"):
        try:
            forms(incomplete, statement=True)
        except ValueError:
            continue
        raise AssertionError("an unbalanced receipt yielded a statement")
    # A declared operation may have several derivations of the same
    # result, as well as a genuinely different result.
    choices = (
        CALLS.split('(rewrite "Join"', 1)[0]
        + """
(rewrite "Again" (at "T" ("A") ~> ("a")))
(rewrite "Other" (at "T" ("A") ~> ("b")))
"""
    )
    alternatives = list(proposals(binary, choices, "T", '("A")', 500000))
    assert sorted(value for value, _ in alternatives) == ['("a")', '("a")', '("b")']
    assert len({proof for _, proof in alternatives}) == 3
    # A functional consumer still accepts two proofs of the same value.
    same = choices.split('(rewrite "Other"', 1)[0]
    accepted, proof = computed(binary, same, "T", '("A")', 500000)
    assert accepted == '("a")' and (accepted, proof) in alternatives
    try:
        computed(binary, choices, "T", '("A")', 500000)
    except ComputationError as reason:
        assert (reason.stage, reason.verdict) == ("proposal", "multiple")
    else:
        raise AssertionError("a functional use concealed a different answer")
    for i, (value, proof) in enumerate(alternatives):
        challenge = f'(prove "T" ("A") ~> {value} {proof})'
        assert "(proof checked " in run(f"alternative-{i}", choices + challenge)
    for label, change in (
        ("ordered", f"{second} {first} {first}"),
        ("repeated", f"{first} {second} {second}"),
    ):
        wrong = query.replace(f'(app "premises" {links})', f'(app "premises" {change})')
        assert "(proof invalid-witness " in run("rewrite-" + label, CALLS + wrong)
    [plain] = [
        s
        for s in run("rewrite-discovery", CALLS + f'(prove "T" {source} ~> {target})').splitlines()
        if s.startswith("(witness ")
    ]
    assert run("rewrite-plain", CALLS + query.replace(payload, plain)) == correct

    application = '("App" ("ULam" (x. ("ULam" (y. x)))) ("ULam" (z. z)))'
    result, body = computed(binary, BETA, "T", application, 500000)
    assert result == '("ULam" (lam ("ULam" (lam ^0))))'
    renamed = '("ULam" (a. ("ULam" (b. b))))'
    captured = '("ULam" (a. ("ULam" (b. a))))'
    pinned = f'(prove "T" {application} ~> {renamed} {body})'
    assert "(proof checked " in run("under-binders", BETA + pinned)
    assert "(proof invalid-witness " in run("capture", BETA + pinned.replace(renamed, captured))
    wrong = pinned.replace("(bound 0)", "(bound 1)")
    assert "(proof invalid-witness " in run("wrong-binder", BETA + wrong)
    for i, bad in enumerate(("(bound 2)", "(name 0)", "(lam 0)", "(lam 2)", "(lam 99)")):
        run(f"scope-{i}", BETA + pinned.replace("(bound 0)", bad), malformed=True)

    claim = (
        '(shared (terms "T" "App" "ULam" "Beta" (app "at") (bound 0) (lam 6) (app "@tuple" 3 7) '
        '(app "@tuple" 2 8 8) (app "@tuple" 5) (app "rewrite" 4 10 8) (app "witness" 11) '
        '(app "~>") (app "prove" 1 9 13 8 12)) 14)'
    )
    same = '("ULam" (z. z))'
    unfolded = f'(prove "T" ("App" {same} {same}) ~> {same} (witness (rewrite "Beta" (at) {same})))'
    for operation in ("check-proof", "read-proof"):
        reference = run(operation + "-plain", BETA + f"({operation} {unfolded})")
        assert "(proof checked " in reference
        assert run(operation + "-shared", BETA + f"({operation} {claim})") == reference
    compact_claim = f"(check-proof {claim})"
    _, _, args, arrow, reduced, _ = proof_statement(compact_claim)
    assert arrow == "~>" and args[1] is args[2] and args[1] == reduced
    for index in ("0", "13", "15"):
        invalid = "(check-proof " + claim[:-3] + index + "))"
        run("root-" + index, BETA + invalid, malformed=True)
        try:
            proof_statement(invalid)
        except ValueError:
            continue
        raise AssertionError("an invalid proof root yielded a claim")

    # Depth d denotes a complete binary tree with 2^d leaves.
    depth = 1024
    pairs = " ".join(f'(app "Pair" {i} {i})' for i in range(1, depth + 1))
    theory = "(mode value (in $u))\n(infer leaf --- (value $u))\n"
    proof = (
        f'(derivation (terms (app "seed") {pairs} (app "arguments" {depth + 1}) '
        f'(app "arguments")) (inference (sequent 0 {depth + 2} {depth + 3} (context)) '
        "0 (fresh 0 0) (parents) (reads) (members)))"
    )
    compact = read("deep", theory, proof, observation="(instances)")
    assert compact.count('(app "Pair"') == depth and len(compact) < 2 * len(proof)
    cycle = proof.replace('(app "Pair" 1 1)', '(app "Pair" 2 2)', 1)
    run("cycle", f"{theory}(read-judgment {cycle})", malformed=True)
    for title, options in [
        ("constant", {}),
        ("extension", {"unused": True}),
        ("dependent", {"dependent": True}),
        ("binder", {"dependent": True, "bound": True}),
    ]:
        for changed in (False, True):
            term = shared_comparison(**options, changed=changed)
            actual = run(f"comparison-{title}-{changed}", term, budget=20000000)
            expected = "(proof invalid-witness " if changed else "(proof checked "
            assert actual.startswith(expected), (title, changed, actual)
            if title == "dependent" and not changed:
                # The amount of work depends on sharing. Replay right at
                # the measured boundary, then with the last unit missing.
                [used] = re.findall(r"\(work (\d+)\)", actual)
                total = int(used)
                assert total > 1
                assert run("comparison-exact", term, budget=total) == actual
                short = run("comparison-pending", term, budget=total - 1)
                assert short.strip() == f"(proof unfinished (work {total - 1}))", short
    # Sharing is simultaneous in subjects and proofs. A telescope may
    # be merely present, or fix the sort of both child positions.
    for title, options in [
        ("plain", {}),
        ("unused", {"unused": True}),
        ("indexed", {"indexed": True}),
    ]:
        for edit in ("same", "drop", "change"):
            term = doubled_proof(40, drop=edit == "drop", change_input=edit == "change", **options)
            _, sort, subject, arrow, result, witness = proof_statement(term.splitlines()[-1])
            assert (sort, arrow, result, witness) == ('"T"', "~>", ('"a"',), ("shared",))
            operator, tag, branch = subject
            assert operator == '"J"' and tag == ('"b"' if edit == "change" else '"a"',)
            for _ in range(40):
                assert branch[0] == '"Pair"' and branch[-2] is branch[-1]
                branch = branch[-1]
            assert branch == ('"a"',)
            actual = run(f"doubled-{title}-{edit}", term, budget=1000000)
            expected = "(proof checked " if edit == "same" else "(proof invalid-witness "
            assert actual.startswith(expected), (title, edit, actual)

    # A constructor containing a collection inherits its equations. The
    # two orders agree in a bag, and only the set forgets repetitions.
    for carrier, permutes, repeats in [
        ("HashSet", True, True),
        ("HashBag", True, False),
        ("Vec", False, False),
    ]:
        theory = f"""(step one)
(native-binder lam)
(result-sort "a" "T")
(result-sort "b" "T")
(result-sort "Pack" "T")
(congruence "Pack" 0 ({carrier} "T"))
"""

        def pack(s):
            items = " ".join(f'("{item}")' for item in s)
            return f'("Pack" (({carrier} "T") {items}))'

        for word, valid in [("ab", repeats), ("ba", repeats), ("aab", permutes), ("aba", True)]:
            claim = f'(prove "T" {pack("aba")} = {pack(word)} (witness))'
            actual = run(f"nested-{carrier}-{word}", theory + claim)
            assert actual.startswith("(proof checked " if valid else "(proof invalid-witness "), actual
    # The second port can demand a different sort from the first. Even
    # identical binder bodies can depend on different surrounding domains.
    left = '("Left" (x. ("Use" x)))'
    right = '("Right" (x. ("Use" x)))'
    for label, good, bad in [
        ("closed-fields", '("Duo" ("a") ("b"))', '("Duo" ("a") ("a"))'),
        ("bound-fields", f'("Pair" {left} {left})', f'("Pair" {left} {right})'),
    ]:
        for value, expected in [(good, "checked"), (bad, "invalid-witness")]:
            claim = f'(prove "T" {value} = {value} (witness))'
            for mode, query in [("goal", claim), ("claim", f"(check-proof {claim})")]:
                actual = run(f"{label}-{mode}-{expected}", FIELD_SORTS + query)
                assert actual.startswith(f"(proof {expected} "), (label, mode, actual)
    print("Shared and plain receipts preserve scope, ordered repeated citations and exact conclusions.")


if __name__ == "__main__":
    main()
