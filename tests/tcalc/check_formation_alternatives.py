"""Test choices of sorts on source terms, binders and implicit parameters."""

import json
from itertools import product

from check_contextual_gslt import run
from guest_derivations import display, execute, forms


def items(values):
    while values != "LNil":
        tag, value, values = values
        assert tag == "LCons", tag
        yield value


def claims(binary, compiler, source, theory, requests):
    prefix = f'!(import! &self {json.dumps(str(compiler))})'
    query = f'(gslt:compile-inference-claims {json.dumps(str(source))} "{theory}" LNil ({" ".join(requests)}))'
    ok, result = forms(run(binary, "-e", prefix + "\n!" + query))
    assert ok == "true" and result[0] == "Claims", result
    _, compiled, grouped = result
    assert compiled[0] == "Compiled", compiled
    groups = list(items(grouped))
    assert len(groups) == len(requests), groups
    return json.loads(compiled[-1], strict=False), groups


def readings(group, *, extensible=False):
    tag, values = group
    assert tag == ("open-readings" if extensible else "readings"), group
    texts = list(map(json.loads, items(values)))
    assert len(set(texts)) == len(texts), texts
    return texts


def proof(binary, program, request, label):
    result = execute(binary, program, request, 250000)
    if label is None:
        assert result[-1].startswith("(proof refused "), result
        return
    witness, verdict = result
    assert verdict.startswith("(proof proved ") and json.dumps(label) in witness, result
    replayed = execute(binary, program, request[:-1] + " " + witness + ")", 250000)
    assert replayed[-1].startswith("(proof checked "), replayed


def parameters(binary, compiler, examples):
    source = examples / "SortParameters.module"
    q = r'(outgoing "\"opt.none\"()")'
    same = r'(prove "\"opt.none\"()" "=" "\"opt.none\"()")'
    program, (base, extended, explicit, shared) = claims(binary, compiler, source, "Families", [
        q, f'(over ("Pair(Expr,Exprs)") {q})', f'(at "Opt(Pair(Expr,Exprs))" {q})', same,
    ])
    base = readings(base, extensible=True)
    larger = readings(extended, extensible=True)
    assert len(base) == 2 and set(larger) - set(base) == {json.loads(explicit)}, larger
    assert set(base) <= set(larger) and '("Pair" ("Expr") ("Exprs"))' in json.loads(explicit)
    for goal in larger:
        [(_, sort, value)] = forms(goal)
        assert sort == ('"Opt"', value[1]) and value[0] == '"opt.none"', goal
        output = execute(binary, program, goal, 250000)
        assert output[-1].startswith("(outgoing complete "), output
    equalities = readings(shared, extensible=True)
    assert len(equalities) == 2, equalities
    for goal in equalities:
        [(_, sort, lhs, op, rhs)] = forms(goal)
        assert op == "=" and lhs == rhs and sort == ('"Opt"', lhs[1]), goal
        output = execute(binary, program, goal, 250000)
        assert output[-1].startswith("(proof proved "), output


def nested_arguments(binary, compiler, examples, work):
    """Every use inside a formal's operand has its own arity."""
    source = (examples / "ContextualArguments.module").read_text()
    assert source.count("?g[n,m]") == 1
    valid = ("?g[n,m]", "?g[n,n]", "n")
    invalid = ("?g[n]", "g", "?g[n,m,n]", "z", "(Pair n ?g[n])")
    calls = [f'!(import! &self {json.dumps(str(compiler))})']
    for i, operand in enumerate(valid + invalid):
        path = work / f"operand-{i}.module"
        path.write_text(source.replace("?g[n,m]", operand))
        calls.append(f'''!(case (gslt:compile-inferences {json.dumps(str(path))} "Calls" LNil)
          (((Compiled $rules $frames $text) (ok $rules $frames)) ($failure $failure)))''')
    driver = work / "nested-operands.metta"
    driver.write_text("\n".join(calls) + "\n")
    ok, *results = forms(run(binary, driver))
    assert ok == "true" and len(results) == len(valid) + len(invalid), results
    assert results[:len(valid)] == [("ok", "5", "0")] * len(valid), results
    for refused in results[len(valid):]:
        assert refused[0] == "gslt:invalid" and '"Compose"' in display(refused), refused
    return len(invalid)


def alternatives(binary, compiler, examples, work):
    source = examples / "FormationAlternatives.module"
    same = '(prove "x" "~>" "x")'
    program, (both, independent, chosen) = claims(binary, compiler, source, "Values", [
        same, '(prove "x" "~>" "y")', '(at "X -> X" (prove "^a.a" "~>" "^b.b"))',
    ])
    [identity] = [r for r in forms(program) if r[0] == "rewrite"]
    assert identity[1] == '"Identity"'
    typed = readings(both, extensible=True)
    assert len(typed) == 2, typed
    for goal in typed:
        [(_, sort, lhs, op, rhs)] = forms(goal)
        assert lhs == rhs and lhs[0] == ("Free", sort), goal
        proof(binary, program, goal, "Identity")
    proof(binary, program, json.loads(chosen), "Identity")
    inferred_program, (inferred,) = claims(binary, compiler, source, "Values", [
        '(prove "^a.a" "~>" "^b.b")',
    ])
    free = readings(inferred, extensible=True)
    assert len(free) == 4 and json.loads(chosen) in free
    for goal in free:
        proof(binary, inferred_program, goal, None if "(sorts " in goal else "Identity")
    distinct = readings(independent, extensible=True)
    assert len(distinct) == 4, distinct
    for goal in distinct:
        proof(binary, program, goal, None)

    prefix = f'!(import! &self {json.dumps(str(compiler))})'
    call = f'(gslt:compile-inference-claim {json.dumps(str(source))}'
    yes, group = forms(run(binary, "-e", f'{prefix} !(collapse {call} "Values" LNil {same}))'))
    assert yes == "true" and sorted(item[0] for item in group) == ["Compiled", "Compiled", "gslt:pending"]
    separate = {json.loads(item[-1], strict=False).splitlines()[-1] for item in group if item[0] == "Compiled"}
    assert separate == set(typed)

    program, (arrows, blocks) = claims(binary, compiler, source, "Projections", [
        '(prove "^s.^t.s" "=" "^r.^z.z")', '(prove "^[s,t].s" "=" "^[r,z].z")',
    ])
    rules = [r for r in forms(program) if r[0] == "equation"]
    assert [r[1] for r in rules] == ['"Exchange"', '"Block"'] and all(len(r) == 4 for r in rules)
    assert "(x. (y. x))" in program and "(a. (b. b))" in program
    for group, label in [(arrows, "Exchange"), (blocks, "Block")]:
        variants = readings(group, extensible=True)
        assert len(variants) == 2
        for goal in variants:
            proof(binary, program, goal, label)

    program, (whole, both, captures) = claims(binary, compiler, source, "Functions", [
        '(prove "(Hold ^z.End)" "~>" "(Hold ^w.End)")',
        '(prove "(Pair (Hold ^z.End) (Bind ^u.u))" "~>" "(Hold ^w.End)")',
        '(derivations "(Bind ^a.(Hold ^b.End))")',
    ])
    proof(binary, program, json.loads(whole), "Whole")
    proof(binary, program, json.loads(both), "Together")
    choices = execute(binary, program, json.loads(captures), 250000)
    assert choices[-1].startswith("(derivations complete ") and len(choices) == 3, choices
    for label in ("Capture", "Once"):
        assert any(f'(rewrite "{label}" ' in event for event in choices[:-1])
    for line in choices[:-1]:
        [(tag, body)] = forms(line)
        assert tag == "edge", line
        [verified] = execute(binary, program, display(body), 250000)
        assert verified.startswith("(proof checked "), verified

    program, (pairs, requested, observed) = claims(binary, compiler, source, "Collections", [
        '(prove "{Seed}" "~>" "{Seed}")',
        '(at (sorts "X" "Y") (prove "{Seed}" "~>" "{Seed}"))',
        '(compatible (derivations "{Seed}"))',
    ])
    goals, observations = readings(pairs), readings(observed)
    terms = set()
    for query in observations:
        [(wrapper, (op, sort, value))] = forms(query)
        assert (wrapper, op) == ("compatible", "derivations")
        terms.add((sort, value))
        result = execute(binary, program, query, 250000)
        assert result[-1].startswith("(compatible-derivations complete ") and len(result) == 2, result
        for line in result[:-1]:
            [(tag, witness)] = forms(line)
            assert tag == "edge", line
            replayed = execute(binary, program, display(witness), 250000)
            assert replayed[-1].startswith("(compatible-proof checked "), replayed
    assert len(terms) == 3 and json.loads(requested) in goals, goals
    seen = set()
    for goal in goals:
        [(_, sorts, lhs, op, rhs)] = forms(goal)
        a, b = sorts[1:] if sorts[0] == "sorts" else (sorts, sorts)
        seen.add(((a, lhs), (b, rhs)))
        # A question may name any two endpoints. The update itself keeps
        # the constructor chosen for its input, including a structural bag.
        proof(binary, program, goal, "Retain" if (a, lhs) == (b, rhs) else None)
    assert seen == set(product(terms, repeat=2)), seen

    # A constructor written around a literal fixes that occurrence.
    # An unwrapped query can still ask for the raw or the other reading.
    program, (fixed, targets) = claims(binary, compiler, source, "Named", [
        '(prove "(Left {Seed})" "~>" "(Left {Seed})")',
        '(prove "(Left {Seed})" "~>" "{Seed}")',
    ])
    [chosen] = [r for r in forms(program) if r[0] == "rewrite"]
    assert len(chosen) == 3 and chosen[2][1] == '"X"', chosen
    requested = readings(targets)
    assert len(requested) == 3 and json.loads(fixed) in requested
    for goal in requested:
        proof(binary, program, goal, "Chosen" if goal == json.loads(fixed) else None)

    # A local declaration of one sort is an equality constraint. Neither
    # a call under a scope nor a Box context admits a change to Y.
    program, (good, bad, wrapped) = claims(binary, compiler, source, "Homogeneous", [
        '(at "X" (prove "(Box {Seed})" "~>" "{Seed}"))',
        '(at (sorts "X" "Y") (prove "(Box {Seed})" "~>" "{Seed}"))',
        '(compatible (derivations "(Box {Seed})"))',
    ])
    proof(binary, program, json.loads(good), "Open")
    proof(binary, program, json.loads(bad), None)
    witness, _ = execute(binary, program, json.loads(good), 250000)
    mismatch = witness.replace('(step "X" ', '(step "Y" ', 1)
    assert mismatch != witness
    [invalid] = execute(binary, program, json.loads(good)[:-1] + " " + mismatch + ")", 250000)
    assert invalid.startswith("(proof invalid-witness "), invalid
    edges = execute(binary, program, json.loads(wrapped), 250000)
    assert edges[-1].startswith("(compatible-derivations complete ") and len(edges) == 3, edges
    assert all(line.startswith('(edge (compatible (prove "X" ') for line in edges[:-1]), edges
    assert any('(rewrite "Retain" (at 0)' in line for line in edges), edges

    failures = [
        ('Values', f'(at (sorts "X" "Y") {same})'),
        ('Arrows', '(at "X -> Y" (prove "^s.s" "=" "^r.r"))'),
        ('Arrows', '(at "Unknown -> Unknown" (prove "^s.s" "=" "^r.r"))'),
        ('Arrows', '(prove "^s.#1" "=" "^r.r")'),
        ('Arrows', '(compatible (prove "^x.x" "=" "^y.y"))'),
        ('Collections', '(at "Item" (derivations "{Seed}"))'),
        ('Collections', '(at (sorts "X" "Y") (prove "{Seed}" "=" "{Seed}"))'),
        ('Named', '(at "HashBag(Item)" (derivations "(Left {Seed})"))'),
        ('Named', '(at "Y" (derivations "(Left {Seed})"))'),
        ('Functions', '(prove "(Hold ^z.z)" "~>" "(Hold ^w.End)")'),
    ]
    driver = "\n".join([prefix, *(f'!{call} "{theory}" LNil {query})' for theory, query in failures)])
    ok, *bad = forms(run(binary, "-e", driver))
    assert ok == "true" and len(bad) == len(failures) and all(t[0] == "gslt:invalid" for t in bad), bad
    parameters(binary, compiler, examples)
    return len(failures) + nested_arguments(binary, compiler, examples, work)
