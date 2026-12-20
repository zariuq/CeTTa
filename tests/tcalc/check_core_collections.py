#!/usr/bin/env python3
"""Compare the carrier chosen at a declaration, a direct call and a scoped query."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import execute, forms


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
SINGLE = '"Group"({"Seed"})'
DOUBLE = '"Group"({"Seed", "Seed"})'


def grammar(kind):
    return f'''Module Groups {{
  Theory Objects() {{
    Types {{ Item; }}
    Terms {{
      Seed . |- "seed" : Item;
      Chosen . |- "chosen" : Item;
      Group . xs:Hash{kind}(Item) |- "{{" xs sep(",") "}}" : Item ![bare];
    }}
    Rewrites {{
      Select . |- "Group"({{"Seed"}}) ~> "Chosen";
    }}
  }}
  theory Objects()
}}
'''


def quote(text):
    return json.dumps(str(text))


def driver(binary, work, name, expressions):
    script = work / f"{name}.metta"
    imports = [f'!(import! &self {quote(ROOT / "lib" / filename)})' for filename in
               ("tcalc_gslt.metta", "tcalc_gslt_transform.metta")]
    script.write_text("\n".join([*imports, *expressions, ""]))
    return run(binary, script).splitlines()[len(imports):]


def single(binary, work, kind):
    source = work / f"{kind}.module"
    source.write_text(grammar(kind))
    expressions = []
    for reading in ("by-kind", "by-sort"):
        destination = work / f"{kind}-{reading}.tcalc"
        expressions.append(f'''!(let* (((gslt:language $lang)
      (gslt:read-module-in {reading} {quote(source)} "" LNil))
    ((language $n $types $terms $laws (LCons (rewrite $label $ctx $ps $left $right $spec) LNil)) $lang)
    ($term (gslt:read-term (gslt:pattern-reader) $lang {quote(SINGLE)}))
    ((Compiled $rules $frames $text) (gslt:transform-language $lang))
    ($write (fs:write {quote(destination)} $text)))
    (reading $rules $frames (== $term $left)))''')
    for count, term in enumerate((SINGLE, DOUBLE), 1):
        output = work / f"{kind}-{count}.tcalc"
        expressions.append(f'''!(tcalc:gslt-reach-write-with LNil {quote(source)} "" LNil "Item"
    {quote(term)} 2 (LCons {quote('"Chosen"')} LNil) LNil {quote(output)})''')
    results = driver(binary, work, kind, expressions)
    expected = '(reading 1 0 true)'
    assert results[:2] == [expected] * 2, (kind, results)
    assert len(results) == 4 and all(s.startswith("(tcalc:gslt-written ") for s in results[2:]), results
    program = (work / f"{kind}-by-sort.tcalc").read_text()
    assert program == (work / f"{kind}-by-kind.tcalc").read_text(), kind
    assert program.count('(rewrite "Select"') == 1, program
    for count in (1, 2):
        reaches = count == 1 or kind == "Set"
        query = (work / f"{kind}-{count}.tcalc").read_text()
        answers = "\n".join(execute(binary, query, "", 1000000))
        assert "(finished true)" in answers, answers[-4:]
        assert ("(reached 1)" in answers) == reaches, (kind, count, answers[-4:])
        items = ' ("Seed")' * count
        edge(binary, program, f'("Group"{items})', reaches)


def edge(binary, program, source, expected, sort='"Item"'):
    goal = f'(prove {sort} {source} ~> ("Chosen"))'
    result = execute(binary, program, goal, 100000)
    if expected:
        witness, verdict = result
        assert verdict.startswith("(proof proved "), (goal, result)
        [checked] = execute(binary, program, goal[:-1] + " " + witness + ")", 100000)
        assert checked.startswith("(proof checked "), checked
    else:
        assert len(result) == 1 and result[0].startswith("(proof refused "), (goal, result)


def reach(binary, work, name, cases):
    calls = []
    for index, (source, start, goals, expected, search, depth) in enumerate(cases):
        targets = "LNil"
        for term in reversed(goals):
            targets = f"(LCons {quote(term)} {targets})"
        policies = "LNil" if search == "raw" else "(LCons (search canonical) LNil)"
        output = work / f"{name}-{index}.tcalc"
        calls.append(f'''!(tcalc:gslt-reach-write-with {policies} {quote(source)} "" LNil "Item"
    {quote(start)} {depth} {targets} LNil {quote(output)})''')
    written = driver(binary, work, name, calls)
    assert len(written) == len(calls) and all(x.startswith("(tcalc:gslt-written ") for x in written), written
    for index, (source, start, goals, expected, search, depth) in enumerate(cases):
        script = (work / f"{name}-{index}.tcalc").read_text()
        answers = "\n".join(execute(binary, script, "", 2000000))
        assert "(finished true)" in answers, (name, index, answers[-200:])
        actual = {i for i in range(1, len(goals) + 1) if f"(reached {i})" in answers}
        assert actual == expected, (source.name, search, start, goals, expected, actual)


def scoped_edges(binary, work, kind, sources, plain):
    """The two names have identical signatures. Only an unmarked use has a choice."""
    one, two = SINGLE, SINGLE.replace("Group", "More")
    cases = []
    for rule in ("Group", "More", "open"):
        for head, start in (("Group", one), ("More", two), ("open", plain)):
            expected = {1} if rule == head or "open" in (head, rule) else set()
            cases.append((sources[rule], start, ['"Chosen"'], expected, "raw", 1))
    # A closed target can have more than one reading, at the same target number.
    cases.append((sources["More"], two, [one, plain, two], {2, 3}, "raw", 0))
    reach(binary, work, f"{kind}-scope", cases)


def roles(binary, work, kind):
    # Each entry changes precisely one occurrence in the same declared grammar.
    plain = '#{"Seed"}' if kind == "Set" else '{"Seed"}'
    structural = work / f"{kind}-literal.module"
    structural.write_text(grammar(kind).replace(SINGLE, plain))
    extra = f'      More . items:Hash{kind}(Item) |- "{{" items sep(";") "}}" : Item ![bare];\n'
    pair = grammar(kind).replace("      Group .", extra + "      Group .")
    probes = {"literal": structural}
    mixed = work / f"{kind}-open.module"
    mixed.write_text(pair.replace(SINGLE, plain))
    probes["open"] = mixed
    for name in ("Group", "More"):
        source = work / f"{kind}-{name}.module"
        source.write_text(pair.replace(SINGLE, f'"{name}"({{"Seed"}})'))
        probes[name] = source
    outputs = {name: work / f"{kind}-{name}.tcalc" for name in probes}
    commands = [compile_theory(source, "", outputs[name]) for name, source in probes.items()]
    replies = driver(binary, work, f"{kind}-read", commands)
    assert replies == ['(compiled "" 1 0)'] * len(commands), replies
    literal = outputs["literal"].read_text()
    applied = (work / f"{kind}-by-sort.tcalc").read_text()
    structural_goal = f'((Hash{kind} "Item") ("Seed"))'
    endpoints = f'(sorts (Hash{kind} "Item") "Item")'
    edge(binary, literal, structural_goal, False, endpoints)
    edge(binary, applied, structural_goal, False, endpoints)
    edge(binary, literal, '("Group" ("Seed"))', True)
    # Chosen supplies the expected result sort. Both marked operations fit.
    anonymous = outputs["open"].read_text()
    assert anonymous.count('(rewrite "Select"') == 1, anonymous
    edge(binary, anonymous, structural_goal, False, endpoints)
    for result in ("Group", "More"):
        edge(binary, anonymous, f'("{result}" ("Seed"))', True)
        program = outputs[result].read_text()
        for head in ("Group", "More"):
            edge(binary, program, f'("{head}" ("Seed"))', head == result)
    scoped_edges(binary, work, kind, probes, plain)
    observed_choices(binary, work, kind, probes['Group'], plain)


def observed_choices(binary, work, kind, source, plain):
    """A query over all readings is issued once, even when their observations differ."""
    path = quote(source)
    raw = quote(plain)
    chosen = quote('"Chosen"')
    script = work / f"{kind}-observation.metta"
    run_file = work / f"{kind}-run.tcalc"
    type_file = work / f"{kind}-type.tcalc"
    obs_file = work / f"{kind}-observe.tcalc"
    arguments = f'{path} "" LNil "Item" {raw} LNil'
    queries = [
        f'!(tcalc:gslt-run-write {arguments} {quote(run_file)})',
        f'!(tcalc:gslt-type-write-with LNil {path} "" LNil {raw} "Item" {quote(type_file)})',
        f'!(tcalc:gslt-observe-write (observe (target (term {raw}))) {arguments} {quote(obs_file)})',
    ]
    cases = [
        (f'(target (term {chosen})) (returned path)', None),
        (f'(target (term {chosen})) (modality must)', '(observed no)'),
        (f'(target (term {raw})) (returned count)', '(observed yes (counted 2))'),
        (f'(target (term {raw})) (modality must)', '(observed yes)'),
        (f'(target (term {raw})) (modality invariant)', '(observed no)'),
        (f'(ltl (eventually (term {chosen}))) (modality must)', '(observed no)'),
        (f'(ltl (eventually (term {chosen})))', '(observed yes)'),
        (f'(ltl (eventually (term {raw}))) (modality must)', '(observed yes)'),
        (f'(target (term {raw})) (target (term {chosen})) (combine all) (returned count)',
         '(observed yes (counted 3))'),
    ]
    # Reversing set idempotence can enumerate unboundedly many raw presentations.
    search = "canonical" if kind == "Set" else "raw"
    queries.extend(f'!(tcalc:gslt-observe (observe {spec} (search {search}) (fuel 1000)) {arguments})'
                   for spec, _ in cases)
    if kind == "Set":
        queries.append(f'!(tcalc:gslt-observe (observe (target (term {raw})) (returned count) '
                       f'(search raw) (fuel 125)) {arguments})')
    script.write_text("\n".join([
        f'!(import! &self {quote(ROOT / "lib/tcalc_gslt_observe.metta")})', *queries, ""]))
    rows = run(binary, script).splitlines()[1:]
    assert len(rows) == len(queries), (kind, rows)
    if kind == "Set":
        assert rows[-1] == "(observed unknown (bound fuel))", rows[-1]
    for result, output in zip(rows, (run_file, type_file, obs_file)):
        assert result == f'(tcalc:gslt-written {quote(output)})', result
    for (spec, expected), result in zip(cases, rows[3:]):
        if expected is None:
            assert result.startswith('(observed yes (path ((ap "Group"') and '"Chosen"' in result, result
        else:
            assert expected == result, (kind, spec, result)
    names = ("Group", "More")
    # Stop on entry, before a move, so the two starting choices are observable separately.
    current = [f'(current (at nil (tc "Item") (ap "{name}" (cell (coll {kind.lower()} '
               f'(cell (ap "Seed" nil) nil) none) nil))))' for name in names]
    stops = "\n".join(f"(halt {x})" for x in current)
    answers = execute(binary, run_file.read_text(), stops, 100)
    assert {v for v in answers if v.startswith("(outcome ")} == {f"(outcome {x})" for x in current}, answers
    assert "(finished true)" in answers[-1], answers[-1]
    typed = type_file.read_text()
    assert all(f'(demand typed (, nil (ap "{name}"' in typed for name in names), kind
    assert any("(typed)" in x for x in execute(binary, typed, "", 100000))


def laws_source(kind):
    return f'''Module Operators {{
  Theory Shared() {{
    Types {{ Item; }}
    Terms {{
      A . |- "a" : Item;
      B . |- "b" : Item;
      C . |- "c" : Item;
      Idle . |- "idle" : Item;
      Zero . |- "zero" : Item;
      Group . xs:Hash{kind}(Item) |- "{{" xs sep(",") "}}" : Item ![bare, flatten, unit "Idle"];
      More . ys:Hash{kind}(Item) |- "{{" ys sep(";") "}}" : Item ![bare, flatten, unit "Zero"];
    }}
  }}
  theory Shared()
}}
'''

def collection(head, *args):
    return quote(head) + "({" + ", ".join(args) + "})"

def laws(binary, work, kind):
    """Nested applications obey precisely the laws of their own head."""
    a, b, c, idle, zero = map(quote, ["A", "B", "C", "Idle", "Zero"])
    source = work / f"{kind}-laws.module"
    source.write_text(laws_source(kind))

    def group(*args):
        return collection("Group", *args)

    def more(*args):
        return collection("More", *args)

    cases = [
        (group(a, group(b, c)), [group(a, b, c), more(a, b, c)], {1}),
        (group(a, more(b, c)), [group(a, b, c), more(a, b, c)], set()),
        (more(a, more(b, c)), [group(a, b, c), more(a, b, c)], {2}),
        (group(a, idle, b), [group(a, b), more(a, b)], {1}),
        (group(a, zero, b), [group(a, b), more(a, b)], set()),
        (more(a, zero, b), [group(a, b), more(a, b)], {2}),
        (group(), [idle, zero], {1}),
        (more(), [idle, zero], {2}),
        (group(a), [a, b], {1}),
    ]
    reach(binary, work, f"{kind}-law", [
        (source, start, targets, yes, search, depth)
        for search, depth in (("raw", 1), ("canonical", 0))
        for start, targets, yes in cases
    ])


def growth(binary, work, library):
    """Adding a second bag operation preserves both units and data fields."""
    calls = []
    language = HERE / "carrier_growth.module"
    for theory in ("Initial", "Extended"):
        for reading in ("by-kind", "by-sort"):
            dest = work / f"{theory}-{reading}.tcalc"
            calls.append(f'''!(let* (((gslt:language $lang)
      (gslt:read-module-in {reading} {quote(language)} "{theory}" (LCons {quote(library)} LNil)))
    ((Compiled $rules $frames $text) (gslt:transform-language $lang))
    ($write (fs:write {quote(dest)} $text)))
    (compiled $rules $frames))''')
    compiled = driver(binary, work, "growth", calls)
    assert compiled == ["(compiled 1 0)"] * len(calls), compiled
    for theory in ("Initial", "Extended"):
        program = (work / f"{theory}-by-kind.tcalc").read_text()
        assert program == (work / f"{theory}-by-sort.tcalc").read_text()
        record = '("Record" ((HashBag "Proc") ("Stop")) ((HashBag "Guard") ("Quiet")))'
        tests = [
            ('Proc', '("Par" ("Ready") ("Stop"))', '("Ready")'),
            ('Proc', record, record),
        ]
        if theory == "Extended":
            tests.append(('Guard', '("Join" ("Mark") ("Quiet"))', '("Mark")'))
            [bad] = execute(binary, program, '(canonical "Proc" ("Join" ("Ready") ("Stop")))', 100000)
            assert bad.startswith("(canonical refused "), bad
        for sort, subject, expected in tests:
            value, status = execute(binary, program, f'(canonical "{sort}" {subject})', 100000)
            assert value == f"(canonical-value {expected})", (theory, subject, value)
            assert status.startswith("(canonical checked "), status


def round_trip(binary, work):
    source = work / "Set-Group.module"
    examples = [
        '"Group"(#{"Seed"})', '"More"(#{"Seed", ...xs})', '"Group"(#{...xs})',
        '^x."Group"(#{x})', '^x.^x."More"(#{#1, x})', '^[x, y]."Group"(#{x, y})',
        '^[2].[#1, #0, ...xs]', '^x.[x/#0]#0', '^x.?f[x]', '[...xs]', '{...xs}',
    ]
    calls = [f'''!(let* (((gslt:language $lang) (gslt:read-module {quote(source)}))
      ($reader (gslt:pattern-reader))
      ($p (gslt:read-term $reader $lang {quote(text)}))
      ($text (gslt:show (gslt:decode (gslt:encode $p))))
      ($q (gslt:read-term $reader $lang $text)))
    (roundtrip (== $p $q) (== $text {quote(text)})))''' for text in examples]
    results = driver(binary, work, "printing", calls)
    assert results == ["(roundtrip true true)"] * len(calls), list(zip(examples, results))


def relation_fields(binary, work):
    """The operation chosen in a provider tuple must agree with the rule."""
    text = grammar("Bag").replace('Select . |-', 'Select . | live("Group"({"Seed"})) |-')
    text = text.replace('|- "Group"({"Seed"}) ~>', '|- "Seed" ~>')
    other = '      Other . xs:HashBag(Item) |- "{" xs sep(";") "}" : Item ![bare];\n'
    ambiguous = text.replace("      Group .", other + "      Group .")
    separate = ambiguous.replace("Types { Item; }", "Types { Item; V; }").replace(
        "Other . xs:HashBag(Item)", 'Value . |- "value" : V;\n      Other . xs:HashBag(V)')
    for key, module, facts in (
        ("unique", text, [(SINGLE, True), ('{"Seed"}', True), ('"Seed"', False)]),
        ("overlap", ambiguous, [(SINGLE, True), ('{"Seed"}', None), ('"Other"({"Seed"})', False)]),
        ("by-element", separate, [(SINGLE, True), ('{"Seed"}', True), ('{"Value"}', False)]),
    ):
        source = work / f"relation-{key}.module"
        source.write_text(module)
        paths = [work / f"fact-{key}-{i}.tcalc" for i in range(len(facts))]
        for path in paths:
            path.write_text("unchanged")
        calls = [f'''!(tcalc:gslt-reach-write-with LNil {quote(source)} "" LNil "Item"
            {quote('"Seed"')} 2 (LCons {quote('"Chosen"')} LNil)
            (LCons ("live" (LCons {quote(fact)} LNil)) LNil) {quote(out)})'''
                 for (fact, _), out in zip(facts, paths)]
        responses = driver(binary, work, f"fact-{key}", calls)
        assert len(responses) == len(paths), responses
        for response, (fact, wanted), out in zip(responses, facts, paths):
            program = out.read_text()
            if wanted is None:
                assert 'several carrier readings' in response and '(field "live" 0 ' in response, response
                assert program == "unchanged"
                continue
            assert response.startswith("(tcalc:gslt-written "), response
            observed = "\n".join(execute(binary, program, "", 100000))
            assert "(finished true)" in observed and ("(reached 1)" in observed) == wanted, (fact, observed)
        if key != "overlap":
            assert paths[0].read_text() == paths[1].read_text(), key
        if key == "by-element":
            placed = driver(binary, work, "by-element", [
                f'!(tcalc:gslt-place-text {quote(source)} "" "Item" {quote(value)})'
                for value in ('{"Seed"}', '{"Value"}')
            ])
            assert len(placed) == 2, placed
            assert '(ap "Group" ' in json.loads(placed[0]), placed
            assert '(ap "Other" ' in json.loads(placed[1]), placed


def repeated_visits(binary, work):
    """Two premises can select different readings of one authored instruction."""
    source = HERE / "collection_alternatives.module"
    output = work / "collection-alternatives.tcalc"
    assert driver(binary, work, "choices", [compile_theory(source, "", output)]) == ['(compiled "" 6 0)']
    program = output.read_text()
    for name in ("Select", "Mark", "UseBoth", "WrongHead", "Under", "Remainder"):
        assert program.count(f'(rewrite "{name}"') == 1, name
    goal = '(prove "Item" ("Both") ~> ("Chosen")'
    witness, proved = execute(binary, program, goal + ")", 5000)
    assert proved.startswith("(proof proved ") and witness.count('(rewrite "Select"') == 2, witness
    assert witness.index('("Group"') < witness.index('("More"'), witness
    checked, = execute(binary, program, f"{goal} {witness})", 5000)
    assert checked.startswith("(proof checked "), checked
    for wrong in (witness.replace('"More"', '"Group"'), witness.replace('"Group"', '"More"')):
        refused, = execute(binary, program, f"{goal} {wrong})", 5000)
        assert refused.startswith("(proof invalid-witness "), refused
    edge(binary, program, '("Cross")', False)

    # Inserting an operation above a literal also moves each occurrence
    # address. The inner binder must leave a reference to the outer one.
    for head in ("Group", "More"):
        for rule, box, elements, result, wrong in (
            ("Under", "Box", ('v', '("Keep" (t. v))'), '("Keep" (r. w))', '("Keep" (r. r))'),
            ("Remainder", "Wrap", ('("Seed")', 'v'),
             '("Pack" ((HashBag "Item") w))', '("Pack" ((HashBag "Item") ("Seed")))'),
        ):
            for x, y in (elements, elements[::-1]):
                source_term = f'("{box}" (v. ("{head}" {x} {y})))'
                ask = f'(prove "Item" {source_term} ~> ("Keep" (w. '
                goal = ask + result + '))'
                witness, proved = execute(binary, program, goal + ")", 5000)
                assert proved.startswith("(proof proved ") and f'(rewrite "{rule}"' in witness, (goal, witness)
                checked, = execute(binary, program, f"{goal} {witness})", 5000)
                assert checked.startswith("(proof checked "), checked
                denied, = execute(binary, program, ask + wrong + ")))", 5000)
                assert denied.startswith("(proof refused "), (goal, denied)


def frame_choices(binary, work):
    """Each literal update gives a frame for each head. Only a named rule can switch heads."""
    source = work / "mixed-collection.module"
    declarations, _ = (HERE / "collection_alternatives.module").read_text().split("      Select .", 1)
    source.write_text(declarations + '''      Leaf . |- Seed ~> Chosen;
      Context : if p ~> u then {p,...rest} ~> {u,...rest};
      Change . |- "Group"({"Seed"}) ~> "More"({"Chosen"});
    }
  }
  theory Choices()
}
''')
    output = work / "mixed-collection.tcalc"
    assert driver(binary, work, "mixed", [compile_theory(source, "", output)]) == ['(compiled "" 2 3)']
    program = output.read_text()
    assert '(rewrite "Context"' not in program
    explicit = '(prove "Item" ("Group" ("Seed")) ~> ("More" ("Chosen"))'
    proof, verdict = execute(binary, program, explicit + ")", 30000)
    assert verdict.startswith("(proof proved ") and '(rewrite "Change"' in proof, proof
    checked, = execute(binary, program, f"{explicit} {proof})", 30000)
    assert checked.startswith("(proof checked "), checked
    heads = {'"Group"': '"Item"', '"More"': '"Item"', '(HashBag "Item")': '(HashBag "Item")'}
    for first, a in heads.items():
        for last, b in heads.items():
            sort = a if a == b else f"(sorts {a} {b})"
            subject = f'({first} ("Cross") ("Seed") ("Seed"))'
            target = f'({last} ("Chosen") ("Cross") ("Seed"))'
            statement = f'(prove {sort} {subject} ~> {target}'
            answer = execute(binary, program, statement + ")", 30000)
            if first != last:
                assert len(answer) == 1 and answer[0].startswith("(proof refused "), (statement, answer)
                continue
            proof, verdict = answer
            assert verdict.startswith("(proof proved "), (statement, verdict)
            assert '(rewrite "Leaf"' in proof, proof
            assert '(rewrite "Context"' not in proof, proof
            checked, = execute(binary, program, f"{statement} {proof})", 30000)
            assert checked.startswith("(proof checked "), checked
            altered = statement.replace(target, f'({last} ("Chosen") ("Cross"))')
            wrong, = execute(binary, program, f"{altered} {proof})", 30000)
            assert wrong.startswith("(proof invalid-witness "), wrong


def nested_readings(binary, work):
    # Both constructors return P. Only Par can contain A, only Store
    # can contain B. Naming the outer operation fixes just that port.
    source = work / "Nested.module"
    source.write_text('''Module Choices {
  Theory Nested() {
    Types { P; D; }
    Terms {
      A . |- "a" : P;
      B . |- "b" : D;
      Par . xs:HashBag(P) |- "par" xs : P ![bare];
      Store . xs:HashBag(D) |- "store" xs : P ![bare];
    }
    Rewrites {
      Inner . |- {{"A"()}} ~> {{"B"()}};
      Wrap . |- "Par"({{"A"()}}) ~> "Par"({{"B"()}});
    }
  }
  theory Nested()
}''')
    [result] = driver(binary, work, "scope-nested", [
        f'''!(let (gslt:language $lang) (gslt:read-module-theory {quote(source)} "Nested")
                 (let (language $_n $_t $_ts $_es $rules) (gslt:clause-declarations $lang)
                   (gslt:list-to-tuple $rules)))''',
    ])
    [rows] = forms(result)

    def wrap(head, member):
        bag = ('coll', 'bag', ('LCons', member, 'LNil'), 'none')
        return ('apply', head, ('LCons', bag, 'LNil')) if head else bag

    left = wrap('"Par"', ('apply', '"A"', 'LNil'))
    right = wrap('"Store"', ('apply', '"B"', 'LNil'))
    expected = [('rewrite', label, 'LNil', 'LNil', wrap(head, left), wrap(head, right), 'none')
                for label, head in [('"Inner"', None), ('"Inner"', '"Par"'), ('"Wrap"', '"Par"')]]
    assert sorted(rows) == sorted(expected), rows


def declaration_scope(binary, work):
    """Later constructors cannot take over an earlier literal."""
    # The second branch also introduces a rule. Each arm keeps its own
    # notation even when a join places its other arm first.
    text = '''Module Scoped {
 Theory Base() {
   Types { P; D; }
   Terms {
     A . |- "a" : P;
     B . |- "b" : P;
     C . |- "c" : P;
   }
 }
 Theory Left(b:Base) {
   b
   Terms { Par . xs:HashBag(P) |- "{" xs sep("|") "}" : P ![bare]; }
   Rewrites { Comm . r:HashBag(P) |- {"A"(), "B"(), ...r} ~> {"C"(), ...r}; }
 }
 Theory Right(b:Base) {
   b
   Terms { Store . xs:HashBag(P) |- "store" xs : D ![bare]; }
   Rewrites { Read . r:HashBag(P) |- {"A"(), "B"(), ...r} ~> {"A"(), ...r}; }
 }
 Theory LR() { let b = Base() in (Left(b) \\/ Right(b)) }
 Theory RL() { let b = Base() in (Right(b) \\/ Left(b)) }
 Theory Added() { Left(Base()) Terms { Store . xs:HashBag(P) |- "store" xs : D ![bare]; } }
 Theory Local() {
   Base()
   Terms {
     Par . xs:HashBag(P) |- "{" xs sep("|") "}" : P ![bare];
     Store . xs:HashBag(P) |- "store" xs : D;
   }
   Rewrites { Comm . r:HashBag(P) |- {"A"(), "B"(), ...r} ~> {"C"(), ...r}; }
 }
 theory LR()
}'''
    queries = []
    outputs = {}
    for mode in ("marked", "implicit"):
        program = text if mode == "marked" else text.replace(" ![bare]", "").replace(" : D;", " : P;")
        source = work / f"Scope-{mode}.module"
        source.write_text(program)
        for theory in ("LR", "RL", "Added"):
            out = work / f"Scope-{mode}-{theory}.tcalc"
            outputs[mode, theory] = out
            queries.append(compile_theory(source, theory, out))
    results = driver(binary, work, "scope-join", queries)
    assert len(results) == len(queries) and all(r.startswith("(compiled ") for r in results), results
    local = work / "Scope-Local.tcalc"
    outputs["marked", "Local"] = local
    collisions = work / "Scope-conflict.module"
    collisions.write_text(text.replace(" ![bare]", ""))
    ambiguous = work / "Scope-ambiguous.tcalc"
    success, conflict = driver(binary, work, "scope-local", [
        compile_theory(work / "Scope-marked.module", "Local", local),
        compile_theory(collisions, "Local", ambiguous),
    ])
    assert success.startswith("(compiled "), success
    assert "ambiguous collection literal" in conflict and all(f'"{name}"' in conflict for name in
                                                              ("Comm", "Store", "Par")), conflict
    # The demand compiler needs one carrier per occurrence. Changing
    # the join order must leave both endpoints in the declaring scope.
    both = work / "Scope-both.module"
    both.write_text(text.replace(' : D;', ' : D ![bare];'))
    roots = [
        '(= (root (apply $head $_args)) $head)',
        '(= (root (coll $kind $_members $_rest)) $kind)',
    ]
    clauses = [
        *roots,
        '(= (pairs LNil) LNil)',
        '''(= (pairs (LCons (rewrite $name $_types $_ps $left $right $_binding) $more))
              (LCons ($name (root $left) (root $right)) (pairs $more)))''',
        '''(= (read-pairs $source $theory)
              (let (gslt:language $lang) (gslt:read-module-theory $source $theory)
                (let (language $_name $_types $_terms $_laws $rules) (gslt:clause-declarations $lang)
                  (gslt:list-to-tuple (pairs $rules)))))''',
    ]
    expected = []
    left = [('"Comm"', head, head) for head in ('"Par"', 'bag')]
    right = [('"Read"', head, head) for head in ('"Store"', 'bag')]
    for mode, theory in outputs:
        path = work / f"Scope-{mode}.module"
        clauses.append(f'!(read-pairs {quote(path)} "{theory}")')
        expected.append(left + right if theory in ("LR", "RL") else left)
    clauses.append(f'!(read-pairs {quote(both)} "Local")')
    expected.append([*left, ('"Comm"', '"Store"', '"Store"')])
    answers = driver(binary, work, "scope-clauses", clauses)
    for result, wanted in zip(answers, expected, strict=True):
        [rows] = forms(result)
        assert sorted(rows) == sorted(wanted), (result, wanted)

    # The rest variable has its own address on each side. Selecting
    # a named carrier inserts a port above both original addresses.
    site = work / "Scope-binder.module"
    site.write_text(text.replace('A . |- "a" : P;', 'A . |- "a" : P; Wrap . ^a.p:[P -> P] |- "wrap" p : P;'))
    paths = driver(binary, work, "scope-addresses", [
        *roots,
        '''(= (addresses LNil) LNil)
           (= (addresses (LCons (rewrite $_name $_types $_ps $left $_right
                 (spec $_deps (LCons (occurrence "r" left $before LNil)
                         (LCons (occurrence "r" right $after LNil) LNil)))) $more))
              (LCons ((root $left) (gslt:list-to-tuple $before) (gslt:list-to-tuple $after))
                (addresses $more)))''',
        '(= (locate flat $p) $p)',
        '(= (locate nested $p) (apply "Wrap" (LCons (lambda (some "a") $p) LNil)))',
        '(= (slot flat $i) (LCons $i LNil))',
        '(= (slot nested $i) (LCons 0 (LCons 0 (LCons $i LNil))))',
        f'''(= (written $mode $index)
            (let* (((gslt:language (language $n $t $ts $es (LCons (rewrite $label $ctx $ps $l $r none) LNil)))
                      (gslt:read-module-theory {quote(site)} "Added"))
                   ($binding (spec (LCons ("r" LNil) LNil)
                              (LCons (occurrence "r" left (slot $mode $index) LNil)
                               (LCons (occurrence "r" right (slot $mode 1) LNil) LNil)))))
              (language $n $t $ts $es (LCons (rewrite $label $ctx $ps
                (locate $mode $l) (locate $mode $r) $binding) LNil))))''',
        '(= (placed $mode $index) (gslt:clause-declarations (written $mode $index)))',
        '''(= (selected $mode)
              (let (language $_n $_t $_terms $_es $rules) (placed $mode 2)
                (gslt:list-to-tuple (addresses $rules))))''',
        '!(selected flat)',
        '!(selected nested)',
        '!(gslt:bad-in (placed flat 0))',
        '!(gslt:bad-in (placed nested 0))',
        '!(gslt:compile-unchecked LNil (written flat 0) LNil)',
        '!(gslt:compile-unchecked LNil (written nested 0) LNil)',
        '!(collapse (match &gslt-term-index-store (ref-entry $i $k $vs) leaked))',
        '!(collapse (match &gslt-term-index-store (ref-terms $i $ts) leaked))',
    ])
    [rows] = forms(paths[0])
    assert sorted(rows) == [('"Par"', ('0', '2'), ('0', '1')), ('bag', ('2',), ('1',))], paths
    [nested] = forms(paths[1])
    assert nested == (('"Wrap"', ('0', '0', '0', '2'), ('0', '0', '0', '1')),), paths
    for bad in paths[2:4]:
        assert bad.startswith('(some (gslt:bad "a collection choice lost a declared occurrence" '), paths
    assert paths[4:6] == ['(Refusal declaredBinding "Comm")'] * 2, paths
    assert paths[6:] == ["()", "()"], paths

    for (mode, theory), out in outputs.items():
        pg = out.read_text()
        for head, sort in (("Par", "P"), ("Store", "P" if mode == "implicit" else "D")):
            def operand(members):
                if f'(congruence "{head}" 0 (HashBag "P"))' in pg:
                    members = f'((HashBag "P") {members})'
                return f'("{head}" {members})'

            original = operand('("A") ("B")')
            for dest in ("C", "A"):
                target = operand(f'("{dest}")')
                for term in (original, target):
                    value, _ = execute(binary, pg, f'(canonical "{sort}" {term})', 30000)
                    assert value.startswith("(canonical-value "), (term, value)
                question = f'(prove "{sort}" {original} ~> {target})'
                rows = execute(binary, pg, question, 30000)
                if (head == "Par" and dest == "C") or (head == "Store" and theory in ("LR", "RL") and dest == "A"):
                    proof, result = rows
                    assert result.startswith("(proof proved "), rows
                    [checked] = execute(binary, pg, question[:-1] + " " + proof + ")", 30000)
                    assert checked.startswith("(proof checked "), checked
                else:
                    assert len(rows) == 1 and rows[-1].startswith("(proof refused "), (mode, theory, question, rows)


def typed_arguments(binary, work):
    """Sort-directed reading at a field, under a binder and in a judgment."""
    fixtures = HERE / "modules/gslt"
    positions = fixtures / "TypedCollectionArguments.module"
    declarations = positions.read_text()
    store = '      Store . xs:HashBag(P) |- "store" xs : D;'
    assert declarations.count(store) == 1
    other = store.replace("Store", "Other")
    with_choice = work / "ExtraStore.module"
    with_choice.write_text(declarations.replace(store, store + "\n" + other))
    with_mark = work / "MarkedStore.module"
    with_mark.write_text(declarations.replace(store, store + "\n" + other.replace("D;", "D ![bare];")))
    calls = [(src, work / (src.stem + ".tcalc")) for src in (
        positions, with_choice, with_mark, fixtures / "ScopedCollectionJudgments.module")]
    results = driver(binary, work, "typed-positions",
                     [compile_theory(src, "", path) for src, path in calls])
    assert len(results) == 4, results
    assert results[1] == '(gslt:refused "ambiguous collection literal" ("D" (LCons "Store" (LCons "Other" LNil))))', results
    for index, owner in ((0, "Store"), (2, "Other")):
        assert results[index].startswith('(compiled "" 8 0)'), results
        program = calls[index][1].read_text()
        # A step condition has exactly the same signature as the corresponding inference.
        arg = f'("{owner}" ("B") ("A"))'
        [ask] = [row for row in program.splitlines() if row.startswith('(rewrite "Ask" ')]
        assert ask.count('(at ') == 1 and f'(relation "stored" (sorts "D") {arg})' in ask, ask
        for sort, left, right in (
            ('"D"', arg, '("DoneD")'),
            ('"P"', '("Par" ("A") ("B"))', '("DoneP")'),
            ('"P"', f'("Check" {arg})', '("DoneP")'),
            ('"P"', f'("Under" (x. ("{owner}" ("A") x)))', '("DoneP")'),
            ('"P"', '("Raw" ((HashBag "P") ("A") ("B")))', '("DoneP")'),
            ('"P"', f'("Par" ("A") ("Check" ("{owner}" ("B"))))', '("Par" ("B"))'),
            ('(sorts "D" "P")', '("DoneD")', '("DoneP")'),
        ):
            goal = f"(prove {sort} {left} ~> {right}"
            proof, verdict = execute(binary, program, goal + ")", 30000)
            assert verdict.startswith("(proof proved "), (goal, verdict)
            [checked] = execute(binary, program, f"(check-proof {goal} {proof}))", 30000)
            assert checked.startswith("(proof checked "), (goal, checked)
        [denied] = execute(binary, program, '(prove "D" ("Store" ("A")) ~> ("DoneD"))', 30000)
        assert denied.startswith("(proof refused "), denied

    assert results[3].startswith('(compiled "" 3 0)'), results
    clauses = calls[3][1].read_text()
    for name in ("early", "later"):
        for head in ("Par", "Save"):
            query = f'(derive {name} ("{head}" ("A")))'
            trace = execute(binary, clauses, query, 30000)
            if name == "early" and head == "Save":
                assert trace == ["(queried early refused)"], trace
                continue
            assert trace[-1] == f"(queried {name} answered)", trace
            [proof] = [line for line in trace if line.startswith("(derivation ")]
            [checked] = execute(binary, clauses, f"(read-judgment {proof})", 30000)
            assert checked.startswith("(judgment-proof checked "), (query, checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.binary.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    for kind in ("Set", "Bag"):
        single(binary, work, kind)
        roles(binary, work, kind)
        laws(binary, work, kind)
    declaration_scope(binary, work)
    nested_readings(binary, work)
    typed_arguments(binary, work)
    relation_fields(binary, work)
    repeated_visits(binary, work)
    frame_choices(binary, work)
    round_trip(binary, work)
    growth(binary, work, args.library.resolve(strict=True))
    print("Collection roles, scoped calls, readback and algebra laws agree in both executions.")


if __name__ == "__main__":
    main()
