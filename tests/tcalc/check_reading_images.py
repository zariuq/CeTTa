#!/usr/bin/env python3
"""Check every source reading, then transport the one selected at each proof site."""

import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import display, execute, forms


def declaration(name, bare, cases, *, equation=False, omit=None, wrapped_call=False):
    heads = ("Group",) if equation else ("Group", "More")
    mode = "bare" if bare else "wrapped"
    lines = [f"  Theory {name}() {{", "    Types { Item; }", "    Terms {",
             '      A . |- "a" : Item; B . |- "b" : Item; C . |- "c" : Item;']
    for head in heads:
        lines.append(f'      {head} . xs:HashBag(Item) |- "{{" xs sep(",") "}}" : Item ![{mode}];')
    if not equation:
        lines.append('      Wrap . a:Item |- "wrap" a : Item;')
    lines.extend(["    }", "    Equations {" if equation else "    Rewrites {"])
    if not equation:
        lines.append('      Lift : if p ~> u then "Wrap"(p) ~> "Wrap"(u);')
    symbol = "=" if equation else "~>"
    for head in cases:
        def literal(atom, rest=""):
            text = '{"' + atom + '"()' + rest + "}"
            return f'"{head}"({text})' if head in heads else text
        lines.append(f'      Flip{head} . r:HashBag(Item) |- {literal("A", ", ...r")} {symbol} {literal("B", ", ...r")};')
        if not equation and head != omit:
            body = '"Wrap"("A"()) ~> "Wrap"("B"())' if wrapped_call else '"A"() ~> "B"()'
            lines.append(f'      Use{head} . | "live"({literal("A")}) |- {body};')
    return "\n".join([*lines, "    }", "  }"])


def indexed_replay(binary):
    """Declaration order and local ordinals agree in both replay scans."""
    program = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort C T)
(rewrite Flip (at T (A) ~> (B)) (at T (B) ~> (C)))
(equation Eq (at T (A) = (B)) (at T (B) = (C)))
"""
    for size in (0, 40):
        extra = "".join(f"(rewrite R{i} (at T (A) ~> (B)))\n" for i in range(size))
        for kind, name, x, y in (("rewrite", "Flip", "B", "C"), ("forward", "Eq", "B", "C"),
                                 ("reverse", "Eq", "C", "B")):
            relation = "~>" if kind == "rewrite" else "="
            claim = f'(prove T ({x}) {relation} ({y}) (witness ({kind} {name} (at) ({y}))))'
            result, status = execute(binary, extra + program, f"(read-proof {claim} (citations occurrences))", 40000)
            assert f'(occurrence 1 "{name}")' in result and status.startswith("(proof checked "), (result, status)
            for index in (-1, 0, 1, 2):
                selected = claim.replace(f" {name} ", f" (occurrence {index} {name}) ")
                [status] = execute(binary, extra + program, f"(check-proof {selected})", 40000)
                expected = "checked" if index == 1 else "invalid-witness"
                assert status.startswith(f"(proof {expected} "), (selected, status)


def programs(binary, module, probes, profile="budget=40000"):
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_modal_maps.metta"
    path = json.dumps(str(module))
    setup = f'''!(import! &self {json.dumps(str(library))})
(= (mapping $mode $target)
   (gslt:check-transform-map-in (receipts $mode) ({path} "Source") ({path} $target)
     LNil (interpret (sorts) (operators) (judgments)) {json.dumps(profile)}))
'''
    source, target = module.with_suffix(".source.tcalc"), module.with_suffix(".target.tcalc")
    commands = [compile_theory(module, "Source", source), compile_theory(module, "Target", target)]
    script = module.with_suffix(".metta")

    def batch(requests):
        script.write_text(setup + "\n".join(requests) + "\n")
        return run(binary, script).splitlines()[1:]

    answers = batch(commands + probes)
    return source.read_text(), target.read_text(), batch, answers


def check_reading_images(binary, work):
    work.mkdir(parents=True, exist_ok=True)
    indexed_replay(binary)
    receipt_dependencies(binary, work)
    for wrapped_call in (False, True):
        cases = work / ("inside" if wrapped_call else "direct")
        cases.mkdir(exist_ok=True)
        rule_images(binary, cases, wrapped_call)
    equation_images(binary, work)
    derived_images(binary, work)
    domain_images(binary, work)
    print("All readings carried their selected proofs. Incomplete receivers stayed pending.")


def rule_images(binary, work, wrapped_call):
    module = work / "reading-images.module"
    # The receiver lists the three roles in reverse order. In Use even
    # the endpoints agree, so only the cited premise distinguishes them.
    choices = ["Raw", "More", "Group"]
    module.write_text("\n".join([
        "Module ReadingImages {", declaration("Source", True, [""], wrapped_call=wrapped_call),
        declaration("Target", False, choices),
        *(declaration("No" + head, False, [x for x in choices if x != head]) for head in choices),
        *(declaration("NoUse" + head, False, choices, omit=head) for head in choices),
        "  theory Source()", "}", "",
    ]))
    incomplete = choices + ["Use" + h for h in choices]
    probes = [f'!(mapping {mode} "No{head}")' for head in incomplete for mode in ("steps", "paths")]
    src, dst, batch, answers = programs(binary, module, probes)
    assert answers[:2] == ['(compiled "Source" 2 1)', '(compiled "Target" 6 1)'], answers[:2]
    assert len(answers) == 14 and all(x.startswith('(TransportPending ') for x in answers[2:]), answers[2:]
    commands, claims = [], []
    for name in choices:
        sort = '(HashBag "Item")' if name == "Raw" else '"Item"'

        def term(a, wrap, rest=''):
            items = f'("{a}"){rest}'
            bag = f'((HashBag "Item") {items})'
            return bag if name == "Raw" else f'("{name}" {bag if wrap else items})'

        def fact(wrap):
            return f'(relation-table "live" (sorts {sort}) (tuple {term("A", wrap)}))'

        for label in ("Flip", "Use"):
            x, y = ('("A")', '("B")') if label == "Use" else (term("A", False, ' ("C")'), term("B", False, ' ("C")'))
            if label == "Use" and wrapped_call:
                x, y = f'("Wrap" {x})', f'("Wrap" {y})'
            kind = '"Item"' if label == "Use" else sort
            before, after = fact(False), fact(True)
            goal = f'(prove {kind} {x} ~> {y}'
            witness, ok = execute(binary, src + before + "\n", goal + ")", 40000)
            assert ok.startswith("(proof proved "), (goal, ok)
            claim = f"{goal} {witness})"
            issued = src + before + "\n"
            [reading, checked] = execute(binary, issued, f"(read-proof {claim} (citations occurrences))", 40000)
            assert checked.startswith("(proof checked "), (label, checked)
            [(_, (_, _, marked))] = forms(reading)
            edge = marked[-1][1]
            tag, index, key = edge[1]
            assert tag == "occurrence" and key == f'"{label}"' and int(index) < 3, marked
            correct = claim.replace(f"(rewrite {key} ", f"(rewrite {display(edge[1])} ", 1)
            [admit] = execute(binary, issued, f"(check-proof {correct})", 40000)
            assert admit.startswith("(proof checked "), (label, admit)
            for i in {0, 1, 2, 3} - {int(index)}:
                altered = correct.replace(display(edge[1]), f"(occurrence {i} {key})")
                [refuse] = execute(binary, issued, f"(check-proof {altered})", 40000)
                assert refuse.startswith("(proof invalid-witness "), (label, altered, refuse)
            for request in (claim, f"(compatible {claim})"):
                commands.append(f'!(gslt:transport-theory-path-in (mapping steps "Target") {request} '
                                f'(relations {before}) (relations {after}) "budget=40000")')
                claims.append((label + name, after))
    sent = batch(commands)
    for result, (label, fact) in zip(sent, claims, strict=True):
        assert result.startswith("(Transported ") and f'(rewrite "{label}"' in result, (label, result)
        proof = result.removeprefix("(Transported ")[:-1]
        [verified] = execute(binary, dst + fact + "\n", f"(check-proof {proof})", 40000)
        status = "compatible-proof" if proof.startswith("(compatible ") else "proof"
        assert verified.startswith(f"({status} checked "), (label, verified)


def equation_images(binary, work):
    module = work / "equation-readings.module"
    groups = []
    # The equation of bare bags holds inside Group, too. The one of Group says nothing about a bare bag.
    for name, names in (("Source", [""]), ("Target", ["Raw", "Group"]), ("Inside", ["Raw"]), ("Missing", ["Group"])):
        groups.append(declaration(name, name == "Source", names, equation=True))
    module.write_text("\n".join(["Module ReadingImages {", *groups, "  theory Source()", "}", ""]))
    src, dst, batch, answers = programs(binary, module, ['!(mapping steps "Missing")', '!(mapping steps "Inside")'])
    assert answers[2].startswith("(TransportPending "), answers[2]
    assert answers[3].startswith("(TheoryMapWitnesses "), answers[3]
    commands, claims = [], []
    for head, kind, label in (('"Group"', '"Item"', "Group"), ('(HashBag "Item")', '(HashBag "Item")', "Raw")):
        for x, y, op in (("A", "B", "forward"), ("B", "A", "reverse")):
            goal = f'(prove {kind} ({head} ("{x}") ("C")) = ({head} ("{y}") ("C"))'
            witness, ok = execute(binary, src, goal + ")", 40000)
            assert ok.startswith("(proof proved "), (goal, ok)
            claim = f"{goal} {witness})"
            commands.append(f'!(gslt:transport-theory-computation (mapping steps "Target") {claim} "budget=40000")')
            claims.append((op, label))
    sent = batch(commands)
    for result, (op, label) in zip(sent, claims, strict=True):
        assert result.startswith("(Transported ") and f'({op} "Flip{label}"' in result, (op, label, result)
        proof = result.removeprefix("(Transported ")[:-1]
        [verified] = execute(binary, dst, f"(check-proof {proof})", 40000)
        assert verified.startswith("(proof checked "), (label, verified)


def receipt_dependencies(binary, work):
    """The submitted proof can need a tuple that a fresh proof omits."""
    module = work / "receipt-dependencies.module"
    child = 'Use . | ok("A"()) |- "X"() ~> "Y"();'
    parent = 'Run . | "X"() ~> "Y"(), "X"() ~> "Y"() |- "Next"("X"()) ~> "Next"("Y"());'
    module.write_text(f"""Module Dependencies {{
  Theory Base() {{
    Types {{ T; }}
    Terms {{
      A . |- "a" : T; B . |- "b" : T;
      X . |- "x" : T; Y . |- "y" : T;
      Next . x:T |- "next" x : T;
      Bind . ^x.p:[T -> T] |- "bind" p : T;
    }}
    Equations {{ Link . |- "B"() = "A"(); }}
    Rewrites {{ Under : if p ~> u then "Bind"(^.p) ~> "Bind"(^.u); }}
  }}
  Theory Source() {{ Base() Rewrites {{ {child} {parent} }} }}
  Theory Target() {{ Base() Terms {{ D . |- "d" : T; }} Rewrites {{ {parent} {child} }} }}
  theory Source()
}}
""")
    profile = "internal=equational,budget=40000"
    src, dst, batch, _ = programs(binary, module, [], profile)

    def table(name):
        return f'(relation-table "ok" (sorts "T") (tuple ("{name}")))'

    original = table("B") + '\n(relation-table "unused" (sorts "T") (tuple ("X")))'

    def read(program, facts, query, mode=profile):
        path = work / "reply.tcalc"
        path.write_text(f"{program}\n{facts}\n{query}\n")
        return run(binary, "--lang", "tcalc", "--profile", mode, path).splitlines()

    for under in (False, True):
        start, stop = ('("Next" ("X"))', '("Next" ("Y"))')
        if under:
            start, stop = (f'("Bind" (k. {x}))' for x in (start, stop))
        goal = f'(prove "T" {start} ~> {stop})'
        proof, ok = read(src, original, goal)
        assert ok.startswith("(proof proved ") and "presented-fact" in proof, proof
        [denied] = read(src, original, goal, "internal=presentation,budget=40000")
        assert denied.startswith("(proof refused "), denied
        # The target can derive the same step from A alone. This is
        # insufficient to reproduce the actual B-to-A comparison.
        assert read(dst, table("A"), goal)[-1].startswith("(proof proved ")
        claim = f"{goal[:-1]} {proof})"
        result = batch([f'!(collapse (gslt:transport-theory-path-in (mapping steps "Target") {claim} '
                        f'(relations {original}) (relations {table(x)}) "{profile}"))' for x in ("B", "A", "X")])
        carried, swapped, unrelated = result
        [((tag, moved),)] = forms(carried)
        assert tag == "Transported" and '(fact "ok" (sorts "T") (tuple ("B")))' in carried, carried
        expanded, valid = read(dst, table("B"), f"(read-proof {display(moved)})")
        assert valid.startswith("(proof checked ") and expanded.count('"Link"') == 2, (valid, expanded)
        for change in (swapped, unrelated):
            [(fault,)] = forms(change)
            assert fault[0] == "gslt:invalid" and "does not replay" in fault[1], change
    print("Both child calls keep the original tuple and conversion through transport.")


def nested_domains(binary, src, dst, batch):
    """Two uses of one bag rule require different evidence at the same scope."""
    for under in (False, True):
        v = 'x' if under else '((Free "V") "a")'
        result = f'("Hold" {v} ((Free "V") "b") ((Free "H") "c"))'
        subject = f'("Both" {result})'
        if under:
            subject, result = (f'("Bind" (x. {term}))' for term in (subject, result))
        goal = f'(prove "Item" {subject} ~> {result}'
        text, status = execute(binary, src, goal + ")", 50000)
        assert status.startswith("(proof proved "), status
        values = []
        for term in ['^0' if under else v, '((Free "V") "b")', '((Free "H") "c")']:
            closed = f'(scope (sorts "V") (lam {term}))' if under else term
            values.append(("inhabitant", forms(closed)[0]))
        [(tag, edge)] = forms(text)

        def unwrap(receipt):
            return receipt[2][1] if under else receipt

        def supply(receipt):
            # Neither child endpoint mentions the input or the three witnesses.
            step = unwrap(receipt)
            move = step[4][1]
            child = (*step[:4], ("witness", (*move[:4], ("premises", *values))))
            return ("scope", receipt[1], ("lam", child)) if under else child

        _, group, more = edge[4]
        assigned = (tag, (*edge[:4], ("premises", supply(group), supply(more))))
        claim = f"{goal} {display(assigned)})"
        read, ok = execute(binary, src, f"(read-proof {claim} (citations occurrences))", 50000)
        assert ok.startswith("(proof checked "), (ok, claim)
        [(_, (_, (_, first, second), _))] = forms(read)
        selected = [unwrap(r)[4][1][1] for r in (first, second)]
        assert selected == [("occurrence", str(i), '"Flip"') for i in (0, 1)], selected
        for line in batch([f'!(collapse (gslt:transport-theory-path (mapping {level} "Target") '
                           f'{claim} "budget=50000"))' for level in ("steps", "paths")]):
            [((transported, proof),)] = forms(line)
            assert transported == "Transported", line
            [checked] = execute(binary, dst, f"(check-proof {display(proof)})", 50000)
            assert checked.startswith("(proof checked "), (line, checked)
            outer = proof[5][1][5][1]
            _, left, right = outer[4]
            first, second = [unwrap(r)[4][1] for r in (left, right)]
            assert first[1] == '"FlipGroup"' and first[4] == ("premises", values[2], values[0]), first
            assert second[1] == '"FlipMore"' and len(second) == 4, second
    print("Both child occurrences retain their readings in open and bound proof trees.")


def domain_images(binary, work):
    """Transport each reading with its own order of unused parameters."""
    choices = {"Raw": "VHVV", "More": "", "Group": "HV"}
    atoms = ['((Free "V") "a")', '((Free "V") "b")', '((Free "H") "c")']
    holder = '("Hold" ' + " ".join(atoms) + ")"
    expected = {"Raw": [0, 2, 1, 0], "More": [], "Group": [2, 0]}

    def theory(name, cases, equation):
        mode = "bare" if name == "Source" else "wrapped"
        lines = [f"  Theory {name}() {{", "    Types { Item; V; H; K; }", "    Terms {",
                 '      A . |- "a" : Item; B . |- "b" : Item;',
                 '      Hold . u:V, v:V, w:H |- "hold" u v w : Item;']
        if not equation:
            lines.extend(['      Both . x:Item |- "both" x : Item;',
                          '      Bind . ^x.p:[V -> Item] |- "bind" p : Item;'])
        for head in (["Group"] if equation else ["Group", "More"]):
            lines.append(f'      {head} . xs:HashBag(Item) |- "{{" xs sep(",") "}}" : Item ![{mode}];')
        lines.extend(["    }", "    Equations {" if equation else "    Rewrites {"])
        op = "=" if equation else "~>"
        if not equation:
            lines.extend(['      Run . x:Item | "Group"({"A"()}) ~> "Group"({"B"()}), '
                          '"More"({"A"()}) ~> "More"({"B"()}) |- "Both"(x) ~> x;',
                          '      Under : if p ~> u then "Bind"(^.p) ~> "Bind"(^.u);'])
        for head, domains in cases.items():
            def term(value):
                xs = '{"' + value + '"(), ...r}'
                return f'"{head}"({xs})' if head in ("Group", "More") else xs
            fields = "".join(f", p{i}:{ty}" for i, ty in enumerate(domains))
            lines.append(f'      Flip{head} . r:HashBag(Item){fields} |- {term("A")} {op} {term("B")};')
        return "\n".join([*lines, "    }", "  }"])

    for equation in (False, True):
        targets = {h: choices[h] for h in expected if not equation or h != "More"}
        # Nothing is of sort K, so this reading of Missing is never there. The equation of bare bags would replace Group's.
        lost = "Raw" if equation else "Group"
        module = work / ("domains-law.module" if equation else "domains-step.module")
        module.write_text("\n".join([
            "Module DomainImages {", theory("Source", {"": "VVH"}, equation),
            theory("Target", targets, equation), theory("Missing", {**targets, lost: "K"}, equation),
            "  theory Source()", "}", "",
        ]))
        probe = '!(collapse (let $answer (mapping steps "Missing") (car-atom $answer)))'
        src, dst, batch, answers = programs(binary, module, [probe])
        assert len(answers) == 3 and answers[-1] in ("(TransportPending)", "(gslt:invalid)"), answers
        if not equation:
            nested_domains(binary, src, dst, batch)
        requests, checks = [], []
        for head in targets:
            sort = '(HashBag "Item")' if head == "Raw" else '"Item"'
            label = sort if head == "Raw" else f'"{head}"'
            for a, b, action in ([("A", "B", "forward"), ("B", "A", "reverse")] if equation
                                 else [("A", "B", "rewrite")]):
                op = "=" if equation else "~>"
                x, y = (f'({label} ("{v}") {holder})' for v in (a, b))
                goal = f'(prove {sort} {x} {op} {y}'
                text, ok = execute(binary, src, goal + ")", 40000)
                assert ok.startswith("(proof proved "), (goal, ok)
                # Search can reuse the same V twice. Submit distinct witnesses.
                [(tag, edge)] = forms(text)
                values = [("inhabitant", forms(atom)[0]) for atom in atoms]
                offered = display((tag, (*edge[:4], ("premises", *values))))
                claim = f"{goal} {offered})"
                [checked] = execute(binary, src, f"(check-proof {claim})", 40000)
                assert checked.startswith("(proof checked "), checked
                transport = "computation" if equation else "path"
                requests.append(f'!(collapse (gslt:transport-theory-{transport} (mapping steps "Target") '
                                f'{claim} "budget=40000"))')
                checks.append((head, action, [values[i] for i in expected[head]]))

        for line, (head, action, values) in zip(batch(requests), checks, strict=True):
            [((tag, proof),)] = forms(line)
            assert tag == "Transported", line
            [checked] = execute(binary, dst, f"(check-proof {display(proof)})", 40000)
            assert checked.startswith("(proof checked "), (line, checked)
            step = proof if equation else proof[5][1]
            edge = step[5][1]
            assert edge[:2] == (action, f'"Flip{head}"'), line
            assert edge[4:] == ((("premises", *values),) if values else ()), line
    print("Replayed all seven readings with distinct witnesses, reordering and repetition.")


def derived_images(binary, work):
    module = work / "path-readings.module"
    sig = '''    Types { T; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; C . |- "c" : T;
      Group . xs:HashBag(T) |- "{" xs sep(",") "}" : T ![bare];
    }
'''
    module.write_text('Module ReadingPaths {\n  Theory Source() {\n' + sig + '''
    Rewrites { Flip . |- {"A"()} ~> {"B"()}; }
  }
  Theory Target() {
''' + sig.replace('![bare]', '![wrapped]') + '''
    Rewrites {
       StartRaw . |- {"A"()} ~> {"C"()};
       EndRaw . |- {"C"()} ~> {"B"()};
       StartGroup . |- "Group"({"A"()}) ~> "Group"({"C"()});
       EndGroup . |- "Group"({"C"()}) ~> "Group"({"B"()});
    }
  }
  theory Source()
}
''')
    src, dst, batch, answers = programs(binary, module, ['!(mapping steps "Target")'])
    expected = '(gslt:invalid "the target cannot derive one step for the rewrite" "Flip")'
    assert len(answers) == 3 and answers[2] == expected, answers[:3]
    commands = []
    for head, kind in (('"Group"', '"T"'), ('(HashBag "T")', '(HashBag "T")')):
        goal = f'(prove {kind} ({head} ("A")) ~> ({head} ("B"))'
        witness, ok = execute(binary, src, goal + ")", 40000)
        assert ok.startswith("(proof proved "), (goal, ok)
        commands.append(f'!(gslt:transport-theory-path (mapping paths "Target") {goal} {witness}) "budget=40000")')
    sent = batch(commands)
    for result, label in zip(sent, ["Group", "Raw"], strict=True):
        assert result.startswith("(Transported ") and f'"Start{label}"' in result and f'"End{label}"' in result, result
        proof = result.removeprefix("(Transported ")[:-1]
        [verified] = execute(binary, dst, f"(check-proof {proof})", 40000)
        assert verified.startswith("(proof checked "), (label, verified)
