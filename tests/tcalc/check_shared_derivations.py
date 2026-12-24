#!/usr/bin/env python3
"""Replay ordinary and shared receipts through the same judgment checker."""

import argparse
from pathlib import Path
import re
import subprocess

from guest_derivations import (
    ComputationError, computed, fold_table, forms, proof_statement, proposals, shared as write_table,
)


PAIR = """(store set)
(native-binder lam)
(mode pair (in $u $v) (out $r))
(mode unit (in $x))
(infer leaf --- (unit $a))
(infer pair (unit $a) (unit $b) (unit $a) --- (pair $a $b (Pair $a $b)))
"""

SCOPE = """(store set)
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
