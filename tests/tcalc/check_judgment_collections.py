"""Compare collection choices in rewrites and in scoped judgment calls."""

from collections import Counter

from guest_derivations import execute, forms


def read(binary, theory, call):
    result = execute(binary, theory, f"(derive {call})", 100000)
    rows = forms("\n".join(result))
    answers = [() if row[2] == "arguments" else row[2][1:] for row in rows if row[0] == "answer"]
    proofs = [line for line in result if line.startswith("(derivation ")]
    assert len(answers) == len(proofs), (call, result)
    assert rows[-1][-1] == ("answered" if answers else "refused"), (call, result)
    for proof in proofs:
        [checked] = execute(binary, theory, f"(read-judgment {proof})", 100000)
        assert checked.startswith("(judgment-proof checked "), (call, proof, checked)
        if '("x" ("B"))' in proof:
            changed = proof.replace('("x" ("B"))', '("x" ("A"))', 1)
            [invalid] = execute(binary, theory, f"(read-judgment {changed})", 100000)
            assert invalid.startswith("(judgment-proof invalid"), (changed, invalid)
    return Counter(answers)


def same_choices(binary, kind, pattern, result, word):
    sort = f'({kind} "T")'
    items = " ".join(f'("{x}")' for x in word)
    value = f"({sort} {items})"
    signature = f'''(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Select" "T")
(congruence "Select" 0 {sort})
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 {sort if '@rest' in pattern else '"T"'})
'''
    rewrite = signature + f'(rewrite "Choose" (at "T" ("Select" ({sort} {pattern})) ~> ("Pair" {result})))\n'
    rules = signature + f'''(mode pick (in $v) (out $a $b))
(mode give (in) (out $v))
(mode fromReply (in) (out $a $b))
(infer Choose --- (pick ({sort} {pattern}) {result}))
(infer Give --- (give {value}))
(infer Use (give ({sort} {pattern})) --- (fromReply {result}))
'''
    edges = execute(binary, rewrite, f'(derivations "T" ("Select" {value}))', 100000)
    assert edges[-1].startswith("(derivations complete "), edges
    expected = Counter(proof[4][1:] for _, proof in forms("\n".join(edges[:-1])))
    by_input = read(binary, rules, "pick " + value)
    by_reply = read(binary, rules, "fromReply")
    assert expected == by_input == by_reply, (kind, word, pattern, expected, by_input, by_reply)
    return expected


def check_remainder_turns(binary):
    """A splice larger than the current turn must get a larger turn."""
    program = '''(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "C" "S")
(congruence "C" 0 (HashBag "T"))
(mode ok (in $v) (sorts "T"))
(rewrite "ByOk" (at "T" ("A") ~> ("B") (when (relation "ok" (sorts "T") ("A")))))
(rewrite "R" (at "S" ("C" ((HashBag "T") ("B") (@rest $r))) ~> ("C" ((HashBag "T") (@rest $r)))))
'''
    def bag(n):
        return '("C" ((HashBag "T") ("A")' + ' ("B")' * n + '))'

    for n in range(1, 62):
        question = f'(successors "S" {bag(n)})'
        [short] = execute(binary, program, question, 8)
        assert short.startswith("(successors unfinished "), (n, short)
        step, status = execute(binary, program, question, 1000000)
        assert status.startswith("(successors complete "), (n, status)
        assert step.startswith(f'(successor {bag(n-1)} (derivation '), (n, step)
        assert '(rewrite "R" ' in step, (n, step)


def grouping_and_assumptions(binary):
    """A rule needs the written split but a local hypothesis supplies a value."""
    language = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Unit" "T")
(result-sort "Items" "T")
(collection "Items" bag (rest (HashBag "T")) (sort "T") flatten (unit ("Unit")))
(object-signature)
(mode ok (in $v) (out) (sorts "T"))
(family assumed ok)
(infer B --- (ok ("B")))
(infer Empty --- (ok ("Unit")))
(infer Together (($x "T") ($y "T")) (ok $x) (ok $y) --- (ok ("Items" $x $y)))
"""
    value, split, wrong = '("B")', '("Items" ("B") ("Unit"))', '("A")'

    def inference(subject, site, parents=""):
        return (f"(inference (sequent 0 (arguments {subject}) arguments (context)) {site} "
                f"(fresh 0 0) (parents{parents}) (reads) (members))")

    prefix = inference(value, 0) + " " + inference('("Unit")', 1)
    for parents, target, expected in ((" 1 2", value, "checked"), (" 2 1", value, "invalid"),
                                      (" 1 2", wrong, "invalid")):
        tree = f"(derivation {prefix} {inference(split, 2, parents)})"
        query = f"(read-judgment {tree} (conclusion (ok {target})))"
        [status] = execute(binary, language, query, 500000)
        assert status.startswith(f"(judgment-proof {expected}"), (query, status)

    def context(term):
        return f"(context (hypothesis 0 0 (arguments {term}) arguments))"

    for caller, actual, cited, expected in (
        (value, value, value, "checked"), (split, value, value, "checked"),
        (value, split, value, "checked"), (value, value, split, "checked"),
        (value, split, split, "checked"), (value, wrong, value, "invalid"),
        (value, value, wrong, "invalid"), (wrong, value, value, "invalid"),
    ):
        body = f"(derivation (assumption (sequent 0 (arguments {actual}) arguments {context(cited)}) 1))"
        query = f"(read-sequent {context(caller)} {body} (conclusion (ok {value})))"
        [status] = execute(binary, language, query, 500000)
        assert status.startswith(f"(sequent-proof {expected}"), (query, status)


def check_judgment_collections(binary):
    grouping_and_assumptions(binary)
    check_remainder_turns(binary)
    for kind in ("HashBag", "HashSet", "Vec"):
        for word in ("A", "AA", "AB", "BA", "ABA"):
            for pattern, result in (("$x $y", "$x $y"), ("$x (@rest $r)", "$x $r"),
                                    ("$x $x", "$x $x"), ('$x ("A")', '$x ("A")')):
                pairs = same_choices(binary, kind, pattern, result, word)
                if pattern == "$x $y" and word == "AB":
                    a, b = ('"A"',), ('"B"',)
                    assert pairs == Counter([(a, b)] if kind == "Vec" else [(a, b), (b, a)])
                if pattern == "$x $y" and word == "AA" and kind == "HashBag":
                    assert sum(pairs.values()) == 2, pairs
    formed_inputs(binary)
    singleton_inputs(binary)
    print("Bags, sets and vectors agree on assignments, remainders and proof counts at all three sites.")


def singleton_inputs(binary):
    """Ordinary judgment arguments still admit either spelling of a constant."""
    program = '''(step one)
(native-binder lam)
(mode atom (in $v))
(mode singleton (in $v))
(infer Bare --- (atom A))
(infer One --- (singleton (A)))
'''
    for relation in ("atom", "singleton"):
        for value in ("A", "(A)", "B"):
            result = read(binary, program, f"{relation} {value}")
            assert result == (Counter() if value == "B" else Counter([()])), (relation, value, result)

    # A proof records syntax more precisely than its ordinary premise.
    # Each input works, but neither proof can be passed off as the other.
    exact = '''(step one)
(native-binder lam)
(result-sort A T)
(result-sort B T)
(result-sort U T)
(congruence U 0 T)
(mode ok (in $v) (sorts T))
(infer Known --- (ok (A)))
(rewrite Use (at T (U $x) ~> (A) (when (relation "ok" (sorts T) $x))))
'''
    for arg, other in (("A", "(A)"), ("(A)", "A")):
        goal = f"(prove T (U {arg}) ~> (A))"
        proof, verdict = execute(binary, exact, goal, 10000)
        assert verdict.startswith("(proof proved "), (goal, verdict)
        for value, expected in ((arg, "checked"), (other, "invalid-witness")):
            claim = f"(prove T (U {value}) ~> (A) {proof})"
            [status] = execute(binary, exact, f"(check-proof {claim})", 10000)
            assert status.startswith(f"(proof {expected} "), (claim, status)
        [wrong] = execute(binary, exact, goal.replace(f"(U {arg})", "(U (B))"), 10000)
        assert wrong.startswith("(proof refused "), wrong


def formed_inputs(binary):
    # The named laws are declared last. An instantiated collection and
    # a collection passed through an ordinary argument share these laws.
    program = '''(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Bag" "G")
(result-sort "Set" "H")
(result-sort "Wrap" "G")
(congruence "Wrap" 0 "G")
(mode good (in $v))
(mode fine (in $v))
(mode nested (in $v))
(mode same (in $x $y))
(mode get (in $v) (out $ans))
(mode want (in $v))
(mode tail (in $x) (out $r))
(mode cap (in $v) (out $f $g))
(mode lacks (in $x))
(infer GB --- (good ("Bag" ("B") ("A"))))
(infer GS --- (fine ("Set" ("A") ("A"))))
(infer Nested (good $v) --- (nested ("Wrap" $v)))
(infer Same --- (same $x $x))
(infer Make --- (get $x ("Bag" $x ("A"))))
(infer Use (get $x $b) (good $b) --- (want $x))
(infer Rest (get ("B") ("Bag" $x (@rest $r))) --- (tail $x $r))
(infer Lacks (absent (tail $x ((HashBag "T") ("A")))) --- (lacks $x))
(infer Capture --- (cap (z. ("Bag" (@apply $f z) (@apply $g z))) $f $g))
(collection "Bag" bag (rest (HashBag "T")) (sort "G"))
(collection "Set" set (rest (HashSet "T")) (sort "H"))
'''
    for call in ('good ("Bag" ("A") ("B"))', 'good ("Bag" ("B") ("A"))', 'fine ("Set" ("A"))',
                 'nested ("Wrap" ("Bag" ("A") ("B")))', 'want ("B")', 'lacks ("A")',
                 'same ("Bag" ("A") ("B")) ("Bag" ("B") ("A"))'):
        assert read(binary, program, call) == Counter([()]), call
    for call in ('good ("Bag" ("A"))', 'good ("Bag" ("A") ("A"))', 'fine ("Set" ("B"))',
                 'same ("Bag" ("A") ("A")) ("Bag" ("A"))', 'want ("A")', 'lacks ("B")'):
        assert not read(binary, program, call), call
    for first, last in ("AB", "BA"):
        remainder = (("HashBag", '"T"'), (f'"{last}"',))
        assert read(binary, program, f'tail ("{first}")') == Counter([(remainder,)])
    # Both assignments abstract over the same name. The constant and
    # identity must stay distinct through sorting, matching and replay.
    for contents in ('v ("A")', '("A") v'):
        roles = read(binary, program, f'cap (v. ("Bag" {contents}))')
        assert len(roles) == 2 and all(count == 1 for count in roles.values()), roles
        for f, g in roles:
            assert f != g and (g, f) in roles, roles
