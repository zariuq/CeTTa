#!/usr/bin/env python3
"""Carry addressed firings through authored binary-to-collection replacements."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run


def arities(binary, work, lib):
    """Check each occurrence before moving any operand by name."""
    template = '''Module Arity {
      Theory Raw() {
        Types { Point; Flag; }
        Terms {
          A . |- "a" : Point;
          Pair . l:Point, r:Point |- "pair" l r : Flag;
        }
        BLOCK
      }
      Theory Rename(b:Raw) {
        b Replacements { Pair => Link . r:Point, l:Point |- "link" r l : Flag; }
      }
      Theory Main() { Rename(Raw()) }
      theory Main()
    }'''
    blocks = {
        "rewrite": 'Rewrites { Before . x:Point, r:Point |- "Pair"(ARGS) ~> "Pair"(x,r); }',
        "equation": 'Equations { Before . x:Point, r:Point |- "Pair"(x,r) = "Pair"(ARGS); }',
        "predicate": 'Judgments { Pair(Flag); } Inferences { Before . x:Point, r:Point |- Pair("Pair"(ARGS)); }',
        "local": '''Judgments { Pair(Flag); check(Point); }
            Inferences { Before . x:Point, r:Point |
              with Pair("Pair"(ARGS)) in {Pair("Pair"(x,r))} |- check(x); }''',
    }
    script = work / "arities.metta"
    commands = [f'!(import! &self {json.dumps(str(lib))})']
    cases = []
    for kind, body in blocks.items():
        for variant, arguments in (("ordered", "x,r"), ("short", "x"), ("long", "x,r,x")):
            source = work / f"{kind}-{variant}.module"
            source.write_text(template.replace("BLOCK", body.replace("ARGS", arguments)))
            result = source.with_suffix(".tcalc")
            commands.append(compile_theory(source, "Main", result))
            cases.append((variant == "ordered", result))
    commands += [
        '(= (check-image $op $xs) (gslt:stage-application '
        '(gslt:interp-replace "X" "Y" $op) "X" (gslt:tuple-list $xs)))',
        '!(check-image (byname (LCons "p" LNil) (LCons "p" LNil)) (a))',
        '!(check-image (byname (LCons "p" LNil) (LCons "p" LNil)) (a b))',
        '(= (bag-packing) (gslt:stage-packing binary (some (grule "Y" (tbase "Flag") '
        '(LCons (psimple "xs" (tcoll bag (tbase "Point"))) LNil) LNil bare))))',
        '!(check-image (bag-packing) (a b))',
        '!(check-image (bag-packing) (a))',
        '!(check-image (gathered bare) (a b))',
        '!(check-image (members bare) (a b c))',
        '!(check-image (members bare) ())',
    ]
    script.write_text("\n".join(commands) + "\n")
    answers = run(binary, script).splitlines()
    assert answers[0] == "true" and len(answers) == 1 + len(cases) + 7, answers
    for (good, result), answer in zip(cases, answers[1:-7], strict=True):
        if good:
            assert answer.startswith("(compiled ") and '("Link" $r $x)' in result.read_text(), (result.name, answer)
        else:
            assert answer.startswith('(gslt:invalid "a replaced constructor has the wrong number of operands"'), answer
    ordered, extra, packed, missing, malformed, many, empty = answers[-7:]
    assert (ordered, packed, many, empty) == ('("Y" a)', '("Y" a b)', '("Y" a b c)', '("Y")'), answers[-7:]
    assert extra.startswith('(gslt:bad "a transported constructor occurrence has the wrong arity"'), extra
    assert missing.startswith('(gslt:bad "a transported binary constructor needs two operands"'), missing
    assert malformed.startswith('(gslt:bad "this constructor replacement has no argument map"'), malformed
    print("Source arity verified for replacements in judgments, local assumptions, equations and rewrites.")


def algebras(binary, work, lib):
    """A named permutation preserves all carrier laws and follows unit renaming."""
    source = work / "carrier-laws.module"
    source.write_text('''Module CarrierLaws {
      Theory Data() {
        Types { Point; }
        Terms {
          Seed . |- "seed" : Point;
          Empty . |- "empty" : Point;
          Together . items:Vec(Point) |- "[" items sep(",") "]" : Point ![flatten, unit "Empty"];
        }
      }
      Theory Plain() {
        Types { Point; }
        Terms {
          Seed . |- "seed" : Point;
          Together . items:Vec(Point) |- "[" items sep(",") "]" : Point;
        }
      }
      Theory Change(base:Data) { base Replacements {
        Together => Row . items:Vec(Point) |- "row" items : Point ![flatten, unit "Empty"];
        Empty => Blank . |- "blank" : Point;
        Blank => Zero . |- "z" : Point;
        Row => Rows . items:Vec(Point) |- "rows" items : Point ![flatten, unit "Zero"];
      } }
      Theory Drop(base:Data) { base Replacements {
        Together => Row . items:Vec(Point) |- "row" items : Point;
      } }
      Theory Added(base:Plain) { base Replacements {
        Together => Row . items:Vec(Point) |- "row" items : Point ![flatten];
      } }
      Theory Partial(base:Data) { base Replacements {
        Together => Row . items:Vec(Point) |- "row" items : Point ![unit "Empty"];
      } }
      Theory Substitute(base:Data) { base Replacements {
        Together => Row . items:Vec(Point) |- "row" items : Point ![flatten, unit "Seed"];
      } }
      Theory Stale(base:Data) { base Replacements {
        Empty => Blank . |- "blank" : Point;
        Together => Row . items:Vec(Point) |- "row" items : Point ![flatten, unit "Empty"];
      } }
      Theory Good() { Change(Data()) }
      Theory Missing() { Drop(Data()) }
      Theory Extra() { Added(Plain()) }
      Theory Unflat() { Partial(Data()) }
      Theory Wrong() { Substitute(Data()) }
      Theory Old() { Stale(Data()) }
      theory Data()
    }''')
    commands = [f'!(import! &self {json.dumps(str(lib))})']
    names = ("Good", "Missing", "Extra", "Unflat", "Wrong", "Old")
    for name in names:
        commands.append(compile_theory(source, name, work / f"carrier-{name}.tcalc"))
    commands.append(f'''!(let* (((CompiledRoute $actual $begin $end)
             (gslt:compile-inference-route {json.dumps(str(source))} "Data" "Change" LNil))
          ($declared (gslt:interp-with-judgments
             (gslt:interp-stage LNil
               (LCons ("Together" (Ctor "Rows" (members bare)))
               (LCons ("Empty" (Ctor "Zero" (byname LNil LNil))) LNil))
               LNil LNil LNil)
             (gslt:interp-judgments $actual)))
          ($left ("Together" ("Empty") ("Seed")))
          ($goal (prove "Point" $left = ("Seed") (witness (structural ("Seed"))))))
      (carried (gslt:stage-term $actual $left) (gslt:stage-term $declared $left)
        (gslt:transport-transform-proof (CompiledRoute $actual $begin $end) $goal "")
        (gslt:transport-transform-proof (CompiledRoute $declared $begin $end) $goal "")))''')
    script = work / "carrier-laws.metta"
    script.write_text("\n".join(commands) + "\n")
    loaded, good, *bad, carried = run(binary, script).splitlines()
    assert loaded == "true" and good.startswith('(compiled "Good" '), (loaded, good, bad)
    assert len(bad) == len(names) - 1 and all(
        s.startswith('(gslt:invalid "a replacement changes the declared collection algebra"') for s in bad
    ), bad
    expected_term = '("Rows" ("Zero") ("Seed"))'
    assert carried.startswith(f"(carried {expected_term} {expected_term} "), carried
    assert carried.count('(Transported (prove "Point" ') == 2, carried
    program = (work / "carrier-Good.tcalc").read_text()
    assert '(collection "Rows" ' in program and ' flatten (unit ("Zero"))' in program, program
    for head, expected in (("Zero", "checked"), ("Seed", "invalid-witness")):
        test = work / f"carrier-{head}.tcalc"
        claim = f'(prove "Point" ("Rows" ("{head}") ("Seed")) = ("Seed") (witness (structural ("Seed"))))'
        test.write_text(program + "\n" + claim + "\n")
        result = run(binary, "--lang", "tcalc", test).splitlines()[-1]
        assert result.startswith(f"(proof {expected} "), result
    print("Carrier laws survive a named replacement and two later unit renamings.")


def under_binders(binary, work, lib):
    """Retain the applied operation and all visits of the repeated members."""
    source = work / "applied-field.module"
    source.write_text('''Module AppliedField {
      Theory Calls() {
        Types { T; }
        Terms {
          A . |- "letter" : T;
          B . |- "letter" : T;
          Same . x:T, y:T |- "same" x y : T;
          Send . xs:HashBag(T), ^x.p:[T -> T -> T] |- "send" xs p : T;
        }
        Rewrites {
          Agree . t:T |- (Same t t) ~> t;
          Exchange . xs:HashBag(T), f:T -> T -> T |
            forAll(xs,m,scopedStep([T,T],T,(Same ?f[#1,#0] #1),#1))
            |- (Send {...xs} ^x.^y.?f[y,x]) ~> A;
        }
      }
      Theory Changed(b:Calls) {
        b Replacements {
          Send => Offer . ^x.p:[T -> T -> T], xs:HashBag(T) |- "offer" p xs : T;
        }
      }
      theory Calls()
    }''')
    bag = '((HashBag "T") ("A") ("A") ("B"))'
    script = work / "applied-field.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(lib))})
(= (carry (CompiledRoute $map $before $after))
   (let* (($left ("Send" {bag} (lam (lam ^0))))
          (($w (proof proved (work $_))) (gslt:run-stage-goal $before (prove "T" $left ~> ("A")) ""))
          ($claim (prove "T" $left ~> ("A") $w))
          ((Transported $goal) (gslt:transport-transform-proof (CompiledRoute $map $before $after) $claim ""))
          (((proof-reading (prove $t $image ~> $to $expanded)) (proof checked (work $_)))
           (gslt:run-stage-goal $after (read-proof $goal) "")))
      (applied $w $image $expanded
        (gslt:run-stage-goal $after (prove $t ("Offer" (lam (lam ^1)) {bag}) ~> $to $expanded) "")
        (gslt:run-stage-goal $after (prove $t ("Offer" (lam (lam ^0)) ((HashBag "T") ("A") ("B")))
                                      ~> $to $expanded) ""))))
!(carry (gslt:compile-inference-route {json.dumps(str(source))} "" "Changed" LNil))
''')
    answers = run(binary, script).splitlines()
    assert len(answers) == 2 and answers[1].startswith("(applied "), answers
    evidence = answers[1]
    assert '("Offer" (lam (lam ^0)) ' in evidence, evidence
    assert evidence.count('(rewrite "Agree"') == 6, evidence
    assert evidence.count("(proof invalid-witness ") == 2, evidence
    print("A moved binding field retains both bound positions and all three bag visits.")

def carrier_fields(binary, work, lib):
    """Both the module reader and equation analysis see the field's whole type."""
    source = work / "collection-fields.module"
    specs = {
        "Plain": ("[x : Term, y : Term] Term", False),
        "Domain": ("[xs : HashBag Term] Term", True),
        "Codomain": ("[x : Term] HashBag Term", True),
        "Nested": ("[f : HashBag Term -> Term] Term", True),
        "Other": ("[x : HashSet Term] Term", False),
        "Indexed": ("[a : Type] Box (HashBag a)", True),
        "Simple": ("Box Term", False),
        "Family": ("Box(HashBag(Term))", True),
    }
    declarations = ['''Module CollectionFields {
      Theory Binary() {
        Types { Term; }
        Terms {
          Zero . |- "0" : Term;
          Pair . x:Term, y:Term |- x "+" y : Term;
        }
        Equations {
          Assoc . |- "Pair"("Pair"(x,y),z) = "Pair"(x,"Pair"(y,z));
          Comm . |- "Pair"(x,y) = "Pair"(y,x);
          Left . |- "Pair"("Zero"(),x) = x;
          Right . |- "Pair"(x,"Zero"()) = x;
        }
      }''']
    for name, (field, _) in specs.items():
        if name == "Family":
            use = f'''Types {{ Box(A); }}
                      Terms {{
                        MkBox[A] . x:A |- "make" x : Box(A);
                        Use . x:{field} |- "use" x : Term;
                      }}'''
        else:
            use = f"Operations {{ Use (body : {field}) : Term; }}"
            if "Box" in field:
                use = '''Inductives { Box parameters (a : Type) indices () : Type {
                      MkBox (x : a) : Box a;
                    } } Terms { coercions Term 2; Seed . |- "s" : Term2; } ''' + use
        declarations.append(f'''Theory {name}() {{
          Binary() {use}
          Replacements {{ Pair => Tokens . ps:HashBag(Term) |- "{{" ps sep(",") "}}" : Term; }}
        }}''')
    source.write_text("\n".join(declarations + ["theory Plain()", "}"]))
    driver = work / "collection-fields.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(lib.parent / "tcalc_gslt.metta"))})
(= (fields $entry $policy)
   (let* (((gslt:theory-document $_ $value $_) (gslt:read-theory-in {json.dumps(str(source))} $entry LNil))
          ((Flat $_ $terms $equations $_) (gslt:flatten-value $policy $value))
          ((some (grule "Tokens" $_ $_ $laws $repr)) (gslt:find-rule "Tokens" $terms))
          ((some $field) (gslt:find-rule "Use" $terms)))
     (field $entry $policy (gslt:uses-collection (LCons $field LNil) bag)
       $repr (== $laws none) (gslt:length $equations))))
''' + "\n".join(f'!(fields "{name}" {policy})' for name in specs for policy in ("by-kind", "by-sort")))
    # The other field forms must survive lexical precedence declarations.
    # Only the canonical spelling of a declared level is a coercion.
    cases = ("Term", "Term0", "Term1", "Term10", "Term11", "Term01", "TermTrue", "Term1e0", "Term1.5", "T")
    with driver.open("a") as out:
        for category in cases:
            out.write(f'\n!(base (gslt:coercion-base (LCons (coercionsOf "Term" 10) LNil) "{category}"))\n')
    observed = run(binary, driver).splitlines()
    assert [line for line in observed if line.startswith("(base ")] == [
        f'(base "{("Term" if name in ("Term1", "Term10") else name)}")' for name in cases
    ], observed
    expected = []
    for name, (_, contains_bag) in specs.items():
        for policy in ("by-kind", "by-sort"):
            shape = "wrapped true 4" if policy == "by-kind" and contains_bag else "bare false 2"
            expected.append(f'(field "{name}" {policy} {json.dumps(contains_bag)} {shape})')
    assert [line for line in observed if line.startswith("(field ")] == expected, observed


def communication_addresses(binary, program):
    """Match the address fibres of BagAddresses.fixed_iff and framed_count."""
    from itertools import combinations
    from guest_derivations import display, execute, forms

    receive = '("Receive" ("Quote" ("Nil")) (x. (y. y)))'
    send = '("Send" ("Quote" ("Nil")) ("Nil"))'
    for inputs, outputs in ((1, 1), (1, 2), (2, 2), (2, 3)):
        members = [receive] * inputs + [send] * outputs
        subject = '("Par" ' + " ".join(members) + ")"
        size = len(members)
        for framed in (False, True):
            code = program + ('\n(context "Par" each)' if framed else "")
            one, done = execute(binary, code, f'(outgoing "Proc" {subject})', 50000)
            assert done.startswith("(outgoing complete "), (one, done)
            *edges, done = execute(binary, code, f'(derivations "Proc" {subject})', 50000)
            assert done.startswith("(derivations complete "), done
            # Every untouched occurrence may be outside the rule when
            # the enclosing parallel composition admits a contextual step.
            expected = set()
            for n in range(2 if framed else size, size + 1):
                for part in combinations(range(size), n):
                    cut = () if n == size else (("cut", *map(str, part)),)
                    for i, receiver in enumerate(part):
                        for j, sender in enumerate(part[:i] + part[i + 1:]):
                            if receiver < inputs <= sender:
                                digits = (str(i),) if n == 2 else (str(i), str(j))
                                expected.add(("at", *cut, ("choose", *digits)))
            [(_, endpoint)] = forms(one)
            found = []
            for edge in edges:
                [(_, claim)] = forms(edge)
                assert claim[:5] == endpoint[:5], (claim, endpoint)
                found.append(claim[5][1][2])
                [reply] = execute(binary, code, display(claim), 50000)
                assert reply.startswith("(proof checked "), reply
            assert len(edges) == inputs * outputs * (2 ** (size - 2) if framed else 1)
            assert sorted(found) == sorted(expected), (subject, found, expected)


def member_program(binary, work, kind, ports):
    from guest_derivations import compile_source

    carrier, literal = {"set": ("HashSet", "#"), "bag": ("HashBag", "")}[kind]
    source = work / f"{kind}-{ports}.module"
    source.write_text('''Module Members {
      Theory Main() {
        Types { T; }
        Operations { Zero () : T; A () : T; B () : T; X () : T; Y () : T; Done () : T; }
        Terms {
          Members . xs:CARRIER(T) |- "{" xs sep(",") "}" : T ![flatten, unit "Zero"];
        }
        Rewrites {
          Act . r:CARRIER(T) |- "Members"(LITERAL{PORTS,...r}) ~> "Members"(LITERAL{"Done"(),...r});
          Ctx : if x ~> y then LITERAL{x,...rest} ~> LITERAL{y,...rest};
        }
      }
      theory Main()
    }'''.replace("CARRIER", carrier).replace("LITERAL", literal)
       .replace("PORTS", ",".join(f'"{p}"()' for p in ports)))
    return compile_source(binary, source, work)


def compare_addresses(binary, work):
    """Compare every address together with its result, then replay each claim."""
    from collections import Counter
    from collection_choices import rule_in_context
    from guest_derivations import display, execute, forms

    def members(names):
        terms = " ".join(f'("{x}")' for x in names)
        return terms if len(names) == 1 else f'("Members" {terms})'

    names = "ABXY"
    subjects = [(kind, n, ports) for n in range(1, 5)
                for ports in ((0,), (0, 0), (0, 1), (1, 0), (0, 1, 0), (2, 1, 0), (0, 2, 0, 1), (1, 2, 3, 0))
                if max(ports) < n
                for kind in ("set", "bag") if kind == "set" or len(ports) == len(set(ports)) > 1]
    programs = {}
    total = 0
    for kind, n, ports in subjects:
        answers = Counter((place, members(sorted(["Done"] + [names[i] for i in left])))
                          for place, left in rule_in_context(kind, n, ports))
        key = kind, "".join(names[i] for i in ports)
        if key not in programs:
            programs[key] = member_program(binary, work, *key)
        code = programs[key]
        source = members(names[:n][::-1])
        *edges, status = execute(binary, code, f'(derivations "T" {source})', 10000000)
        assert status.startswith("(derivations complete "), (key, n, status)
        found = Counter()
        for edge in edges:
            [(_, claim)] = forms(edge)
            found[claim[5][1][2], display(claim[4])] += 1
            [reply] = execute(binary, code, display(claim), 50000)
            assert reply.startswith("(proof checked "), (claim, reply)
        assert found == answers, (key, n, list((answers - found).items())[:3], list((found - answers).items())[:3])
        total += len(edges)
    print(f"Compared {total} addressed results in {len(subjects)} subjects. All claims replayed.")


def nested_program(binary, work, outer, inner, unit, repeated):
    from guest_derivations import compile_source

    def declaration(head, kind, zero):
        carrier = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[kind]
        return f'{head} . xs:{carrier}(T) |- "{head}(" xs sep(",") ")" : T ![bare, flatten, unit "{zero}"];'

    def literal(kind, left, right):
        start, end = {"bag": ("{", "}"), "set": ("#{", "}"), "vec": ("[", "]")}[kind]
        return start + left + "," + right + end

    name = "f" if repeated else "g"
    nested = '"D"(' + literal(inner, '?f[x]', f'?{name}[x]') + ')'
    pattern = '"C"(' + literal(outer, nested, '?h[x]') + ')'
    middle = "" if repeated else "g:T -> T, "
    source = work / f"Nested-{outer}-{inner}-{unit}-{name}.module"
    source.write_text(f'''Module Nested {{
      Theory Main() {{
        Types {{ T; }}
        Operations {{ E () : T; F () : T; A () : T; B () : T; L () : T; }}
        Terms {{
          Wrap . ^a.p:[T -> T] |- "wrap" p : T;
          Answer . ^a.p:[T -> T], ^b.q:[T -> T], ^c.r:[T -> T] |- "answer" p q r : T;
          {declaration("C", outer, "E")}
          {declaration("D", inner, unit)}
        }}
        Rewrites {{
          Split . f:T -> T, {middle}h:T -> T
            |- "Wrap"(^x.{pattern}) ~> "Answer"(^y.?f[y],^z.?{name}[z],^w.?h[w]);
        }}
      }}
      theory Main()
    }}''')
    return compile_source(binary, source, work)


def nested_inclusions(binary, work, lib):
    """Carry each selection across growth. An address is more than an endpoint."""
    from guest_derivations import display, execute, forms

    code = nested_program(binary, work, "bag", "bag", "E", False)
    module = work / "Nested-bag-bag-E-g.module"
    route = work / "NestedStages.module"
    route.write_text(module.read_text().replace("theory Main()", """Theory Keep(m:Main) { m }
      Theory Grow(m:Main) { m Operations { Other () : T; } }
      Theory Renamed(m:Main) { m Replacements { A => Zed . |- "zed" : T; } }
      Theory Changed() { Renamed(Main()) }
      Theory Back(m:Changed) { m Replacements { Zed => A . |- "A" : T; } }
      theory Main()"""))
    script = work / "nested-stages.metta"
    lines = [f"!(import! &self {json.dumps(str(lib))})"]
    lines.append(f'(= (back (Transported $c)) (gslt:transport-transform-proof '
                 f'(gslt:compile-inference-route {json.dumps(str(route))} "Changed" "Back" LNil) $c ""))')
    for stage in ("Keep", "Grow", "Renamed"):
        lines.append(f'(= (through-{stage} $claim) (gslt:transport-transform-proof '
                     f'(gslt:compile-inference-route {json.dumps(str(route))} "" "{stage}" LNil) $claim ""))')
    checks = []
    for last in ("A", "B"):
        subject = f'("Wrap" (z. ("C" ("D" z ("L")) ("A") ("{last}"))))'
        *edges, done = execute(binary, code, f'(derivations "T" {subject})', 50000)
        assert done.startswith("(derivations complete ") and edges, done
        for line in edges:
            ((_, claim),) = forms(line)
            for stage in ("Keep", "Grow", "Renamed"):
                call = f"(through-{stage} {display(claim)})"
                if stage == "Renamed":
                    call = f"(back {call})"
                lines.append(f"!(collapse {call})")
                checks.append((stage, claim))
    script.write_text("\n".join(lines) + "\n")
    answers = run(binary, script).splitlines()[1:]
    assert len(answers) == len(checks), answers[-3:]
    for result, (stage, claim) in zip(answers, checks):
        ((answer,),) = forms(result)
        assert answer[0] == "Transported", (stage, answer)
        # Compare normalized endpoints and the exact selected proof.
        given = execute(binary, code, f"(read-proof {display(claim)} (citations occurrences))", 50000)
        result = execute(binary, code, f"(read-proof {display(answer[1])} (citations occurrences))", 50000)
        assert given[-1].startswith("(proof checked ") and result[-1].startswith("(proof checked "), result
        assert given[0] == result[0], (stage, given, result)
    print(f"Checked {len(checks)} nested proof images through identity, extension and reordering.")


def nested_choices(outer, inner, unit, repeated):
    """Give the normal form of each subject and the answer at every place.

    The rule matches C(D(f,g),h) under a binder, with g the same as f if `repeated`.
    """
    from collection_choices import matches

    def collect(head, zero, items):
        return zero if not items else items[0] if len(items) == 1 else (f'"{head}"', *items)

    empty, first, second, literal, zero = ((f'"{x}"',) for x in "EABL" + unit)
    parts = ["^0", literal] if inner == "vec" else [literal, "^0"]
    nested = collect("D", zero, parts)
    subjects = {"empty": [], "atom": [first], "single": [nested]}
    for name, others in (("nested", [first, second]), ("copies", [first] if outer == "set" else [first, first])):
        subjects[name] = [nested, *others] if outer == "vec" else [*others, nested]
    result = {}
    for name, items in subjects.items():
        answers = {}
        for digits, (group, rest) in matches(outer, len(items), ("nested", "group")):
            value = collect("C", empty, [items[i] for i in group])
            # The inner pattern sees the members of D. Its unit has none, and any other value is one.
            inside = parts if value == nested else [] if value == zero else [value]
            for more, slots in matches(inner, len(inside), ("group", "group")):
                left, right = (collect("D", zero, [inside[i] for i in slot]) for slot in slots)
                if repeated and left != right:
                    continue
                word = tuple(map(str, digits + more))
                place = ("at", ("choose", *word)) if word else ("at",)
                assert place not in answers
                answers[place] = ('"Answer"', ("lam", left), ("lam", right),
                                  ("lam", collect("C", empty, [items[i] for i in rest])))
        result[name] = ('"Wrap"', ("lam", collect("C", empty, items))), answers
    return result


def nested_addresses(binary, work):
    """Compare every choice and its terminal value, including empty answer sets."""
    from itertools import product
    from guest_derivations import display, execute, forms

    subjects = {
        "empty": '("E")',
        "atom": '("A")',
        "single": '("D" z ("L"))',
        "nested": '("C" ("D" z ("L")) ("A") ("B"))',
        "copies": '("C" ("D" z ("L")) ("A") ("A"))',
    }
    kinds = ("bag", "set", "vec")
    expected = {(*shape, name): row for shape in product(kinds, kinds, ("E", "F"), (False, True))
                for name, row in nested_choices(*shape).items()}
    programs = {}
    total = damaged = 0
    for key, (canonical, answers) in expected.items():
        if key[:4] not in programs:
            programs[key[:4]] = nested_program(binary, work, *key[:4])
        code = programs[key[:4]]
        source = f'("Wrap" (z. {subjects[key[-1]]}))'
        *edges, status = execute(binary, code, f'(derivations "T" {source})', 1000000)
        assert status.startswith("(derivations complete "), (key, status)
        found = {}
        for edge in edges:
            [(label, claim)] = forms(edge)
            assert label == "edge" and len(claim[5]) == 2, edge
            step = claim[5][1]
            assert step[:2] == ("rewrite", '"Split"'), edge
            place = step[2]
            assert place not in found, edge
            found[place] = claim[4]
            reply = execute(binary, code, display(claim), 20000)[-1]
            assert reply.startswith("(proof checked "), (key, edge, reply)
            def at(path):
                altered = (*step[:2], path, *step[3:])
                return display((*claim[:5], ("witness", altered)))

            digits = place[1][1:] if len(place) > 1 else ()
            for bad in [digits + ("0",), *([digits[:-1]] if digits else [])]:
                query = at(("at", ("choose", *bad)))
                reply = execute(binary, code, query, 20000)[-1]
                assert reply.startswith("(proof invalid-witness "), (key, edge, query, reply)
                damaged += 1
            # Omitting the selector requests a match. Its expansion can
            # choose any address supporting the same checked conclusion.
            if digits:
                plain = at(("at",))
                read = f"(read-proof {plain} (citations occurrences))"
                graph, checked = execute(binary, code, read, 50000)
                assert checked.startswith("(proof checked "), (key, graph, checked)
                [(kind, (graph_tag, refs, expanded))] = forms(graph)
                assert (kind, graph_tag, refs) == ("proof-reading", "proof-graph", ("citations",))
                position = expanded[5][1][2]
                assert expanded[:2] == claim[:2] and expanded[3:5] == claim[3:5], graph
                assert expanded[2] == canonical, (key, graph)
                assert answers.get(position) == claim[4], graph
                assert expanded[5][1][1] == ("occurrence", "0", '"Split"'), graph
                replay = f"(read-proof {display(expanded)} (citations occurrences))"
                again, state = execute(binary, code, replay, 50000)
                assert graph == again and state.startswith("(proof checked "), (graph, again, state)
                if key[-1] == "empty":
                    # The written representative has different syntax from
                    # the normalized source. Keep it alongside the selection.
                    written = ('"Wrap"', ("lam", ('"C"', ('"E"',), ('"E"',))))
                    described = ("in", written)
                    via = at(("at", described))
                    text, status = execute(binary, code, f"(read-proof {via} (citations occurrences))", 50000)
                    assert status.startswith("(proof checked "), status
                    root = forms(text)[0][1][-1]
                    assert root[5][1][2] == ("at", described, *position[1:]), text
        assert found == answers, (key, list(answers.items() - found.items())[:3], list(found.items() - answers.items())[:3])
        total += len(edges)
    print(f"Nested selection under binders agrees on {total} addressed results in {len(expected)} subjects "
          f"from {len(programs)} programs. Replay rejected {damaged} altered addresses.")
    renamed_addresses(binary, work, programs)


def carry_claims(binary, work, route, start, stage, claims):
    """Compile the route once and replay each source and target claim."""
    from guest_derivations import display, forms

    if not claims:
        return []
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    driver = work / "move-selections.metta"
    values = " ".join(display(c) for c in claims)
    driver.write_text(f"""!(import! &self {json.dumps(str(library))})
!(let $route (gslt:compile-inference-route {json.dumps(str(route))} "{start}" "{stage}" LNil)
   (map-atom ({values}) $claim (collapse (gslt:transport-transform-proof $route $claim ""))))
""")
    loaded, batch = run(binary, driver).splitlines()
    [moved] = forms(batch)
    assert loaded == "true" and len(moved) == len(claims), (route, batch[:300])
    for result in moved:
        assert len(result) == 1 and result[0][0] == "Transported", (route, result)
    return [result[0][1] for result in moved]


def scoped_cuts(binary, work):
    """Opening a binder can change the order of the carrier seen at a cut."""
    from guest_derivations import compile_source, display, execute, forms

    route = Path(__file__).with_name("stage_transport.module")
    code = compile_source(binary, route, work)
    final = work / "Full.module"
    final.write_text(route.read_text().replace("theory Initial()", "theory Full(Initial())"))
    target = compile_source(binary, final, work)

    def reading(claim):
        trace = execute(binary, target, f"(read-proof {display(claim)} (citations occurrences))", 500000)
        assert trace[-1].startswith("(proof checked "), trace
        return trace[0]

    def box(term):
        return f'("Box" ((Free "Token") "header") ((Free "Token") "marker") (lam {term}))'

    samples = [
        ('("PoolBag" ("A") ("A") ("B") ("C"))', 4),
        ('("PoolSet" ("A") ("B") ("C"))', 4),
        (box(box('("PoolBag" ("A") ("Tag" ^1) ("Tag" ^0))')), 48),
        (box('("PoolBag" ("A") ("B") ^0)'), 4),
        (box('("PoolSet" ("A") ("B") ^0)'), 8),
    ]
    for term, count in samples:
        *edges, status = execute(binary, code, f'(derivations "Term" {term})', 500000)
        assert status.startswith("(derivations complete ") and len(edges) == count, status
        claims = [forms(edge)[0][1] for edge in edges]
        for claim in claims:
            reply = execute(binary, code, f"(check-proof {display(claim)})", 500000)
            assert reply[-1].startswith("(proof checked "), (claim, reply)
        if term == box('("PoolBag" ("A") ("B") ^0)'):
            # The opened variable sorts first, the bound index last.
            # Only the written representative uses cut 0 1 here.
            written = [display(c) for c in claims if "(in " in display(c[5][1][2])]
            assert len(written) == 3
            for witness in written:
                assert "(cut 0 1)" in witness
                bad = witness.replace("(cut 0 1)", "(cut 1 2)")
                reply = execute(binary, code, f"(check-proof {bad})", 500000)
                assert reply[-1].startswith("(proof invalid-witness "), (bad, reply)
        mid = carry_claims(binary, work, route, "", "Later", claims)
        end = carry_claims(binary, work, route, "Middle", "Final", mid)
        direct = carry_claims(binary, work, route, "", "Full", claims)
        assert len(set(mid)) == len(set(end)) == len(set(direct)) == count, term
        assert list(map(reading, end)) == list(map(reading, direct)), term
    print(f"Checked {sum(n for _, n in samples)} scoped cuts through direct and successive maps.")


def returned_values(binary, work):
    """A later pattern can be a previously supplied collection value."""
    import re
    from guest_derivations import compile_source, display, execute, forms

    route = work / "ReturnedCollections.module"
    route.write_text('''Module ReturnedCollections {
  Theory Main() {
    Types { T; }
    Operations { A () : T; B () : T; Many () : T; Deep () : T; UB () : T; US () : T; }
    Terms {
      Tag . x:T |- "tag" x : T;
      Box . x:T |- "box" x : T;
      Out . x:T |- "out" x : T;
      Wrap . ^a.p:[T -> T] |- "wrap" p : T;
      Bag . items:HashBag(T) |- "bag" items sep(",") : T ![bare, flatten, unit "UB"];
      Set . items:HashSet(T) |- "set" items sep(",") : T ![bare, flatten, unit "US"];
    }
    Rewrites {
      Body : if p ~> q then "Wrap"(^.p) ~> "Wrap"(^.q);
      Part : if p ~> q then {p,...rest} ~> {q,...rest};
      Strip . x:T |- "Tag"(x) ~> x;
      Give . |- "A"() ~> "Bag"({"A"(),"Tag"("B"())});
      GiveSet . |- "B"() ~> "Set"(#{"A"(),"Tag"("B"())});
      GiveMany . |- "Many"() ~> "Bag"({"A"(),"A"(),"Tag"("B"())});
      GiveDeep . |- "Deep"() ~> "Set"(#{"Bag"({"A"(),"A"(),"Tag"("B"())}),"B"()});
      Repeat . z:T, y:T | z ~> y, z ~> y |- "Out"(z) ~> y;
      Capture . y:T | "A"() ~> y |- "Box"(y) ~> "Out"(y);
      Literal . |- "Bag"({"A"(),"Tag"("B"())}) ~> "Box"("B"());
    }
  }
  Theory Later(m:Main) {
    m Replacements { A => ZZ_A . |- "zz" : T; B => MM_B . |- "mm" : T; }
  }
  theory Main()
}''')
    source = compile_source(binary, route, work)
    target_file = work / "ReceivingCollections.module"
    target_file.write_text(route.read_text().replace("theory Main()", "theory Later(Main())"))
    target = compile_source(binary, target_file, work)
    # The +1 displacement in the literal pattern follows its written
    # order. A value from an earlier read moves on both sides. A swap
    # of equal copies then appears one field later in the new address.
    cases = [
        ('("Out" ("A"))', "Repeat", {"0": "0"}),
        ('("Out" ("B"))', "Repeat", {"0 0": "0 0"}),
        ('("Out" ("Many"))', "Repeat", {"0 0": "0 0", "1 0": "0 1"}),
        ('("Out" ("Deep"))', "Repeat", {"0 0 0 0": "0 0 0 0", "0 0 1 0": "0 0 0 1"}),
        ('("Box" ("Bag" ("A") ("Tag" ("B"))))', "Capture", {"0": "0"}),
        ('("Bag" ("A") ("Tag" ("B")))', "Literal", {"0": "1"}),
        ('("Wrap" (x. ("Out" ("Bag" x ("Tag" ("A")) ("Tag" ("B"))))))', "Repeat", {"0 0": "0 0"}),
    ]
    total = 0
    for term, name, expected in cases:
        *edges, done = execute(binary, source, f'(derivations "T" {term})', 200000)
        assert done.startswith("(derivations complete "), done
        claims = [forms(edge)[0][1] for edge in edges if f'(rewrite "{name}"' in edge]
        assert len(claims) == (2 if "Wrap" in term else len(expected)), (term, claims)
        images = carry_claims(binary, work, route, "", "Later", claims)
        found = {}
        for claim, image in zip(claims, images):
            [before] = re.findall(r"\(choose ([0-9 ]+)\)", display(claim))
            [after] = re.findall(r"\(choose ([0-9 ]+)\)", display(image))
            assert expected[before] == after, (claim, image)
            found[before] = after
            result = execute(binary, target, f'(read-proof {display(image)} (citations selections))', 200000)
            assert result[-1].startswith("(proof checked "), result
            assert ("(instance " in result[0]) == (name != "Literal"), result[0]
            total += 1
        assert found == expected
    print(f"Checked {total} repeated and literal choices in two presentations.")


def supplied_sets(binary, work):
    """Transport a shared result used as a pattern in the next premise."""
    import re
    from guest_derivations import compile_source, display, execute, forms

    module = Path(__file__).with_name("supplied_sets.module")
    lib = module.parents[2] / "lib/tcalc_gslt_ind.metta"
    before = compile_source(binary, module, work)
    renamed = work / "RenamedSets.module"
    renamed.write_text(module.read_text().replace("theory Main()", "theory Renamed()"))
    after = compile_source(binary, renamed, work)

    def app(name, *args):
        return f'("{name}"' + "".join(" " + x for x in args) + ")"

    def wrap(value):
        return f'("Wrap" (x. {value}))'

    def choices(claim):
        words = re.findall(r"\(choose ([0-9 ]+)\)", display(claim))
        assert len(words) <= 1, claim
        return tuple(map(int, words[0].split())) if words else ()

    a, b, c, d, e, z = map(app, "ABCDEZ")
    twin = app("Bag", d, d, e)
    pair = app("Set", app("Pair", a, twin), app("Pair", b, twin))
    basic = app("Set", a, b)

    def inner(x):
        return app("Bag", app("Tag", x), app("Tag", c), app("Tag", c))

    flat = app("Bag", app("Set", inner(a), inner(b)), app("Tag", c))
    unequal = app("Set", app("Bag", basic, d, d), app("Bag", z, d, d), c)
    new_tie = app("Set", app("Bag", a, b, d), app("Bag", a, a, d), c)
    # Each tuple lists the image of every source proof in enumeration
    # order. None marks incompatible assignments to a single target copy.
    repeated = [(0, 0), None, None, (1, 0)]
    samples = [
        ("single", basic, [()]),
        ("alpha", app("Set", wrap(app("Tag", a)), wrap(app("Tag", b))), [()]),
        ("two", app("Set", a, b, c), [(0, 0)]),
        ("inside", app("Bag", basic, c), [(0,)]),
        ("agreement", pair, repeated),
        ("vector", app("Row", basic, pair), repeated),
        ("fields", app("Pair", twin, basic), [(0, 0), (1, 0)]),
        ("unequal", unequal, [(0, 0, 0, 0), None, None, (0, 0, 1, 0)]),
        ("new-tie", new_tie, [(0, 0, 0, 0), None]),
        ("flat", flat, [(0, 0, 0), None, None, (1, 0, 0)]),
    ]
    cases = [(name, app("Twice", term), want) for name, term, want in samples]
    cases.append(("scope", wrap(app("Twice", pair.replace(d, "x"))), repeated))
    # Consumption and retention of members that are identified combine
    # into retention. The first two bits are replaced by their join.
    rest = app("Remainder", app("Set", a, b, c, d), app("Set", a, b, d))
    cases.append(("rest", rest, [(0, k, j, 0, 0) for j in (1, 2, 2, 2) for k in (1, 2)]))
    # The result Done hides the difference between consuming and
    # retaining the sole member. Its selected position is observable.
    cases.append(("consume", app("Select", basic, basic), [(0,), (1,), (1,), (1,)]))
    cases.append(("far", app("Select", app("Set", a, b, c, d), basic), [(4,), (5,), (5,), (5,)]))

    def requests(examples):
        for name, term, want in examples:
            *edges, done = execute(binary, before, f'(derivations "T" {term})', 500000)
            assert done.startswith("(derivations complete ") and len(edges) == len(want), (name, done)
            for edge, expected in zip(edges, want, strict=True):
                yield name, forms(edge)[0][1], expected

    rows = list(requests(cases))

    driver = work / "supplied-sets.metta"
    prelude = f'''!(import! &self {json.dumps(str(lib))})
(= (main) (stage {json.dumps(str(module))} "Main"))
(= (later) (stage {json.dumps(str(module))} "Renamed"))
''' + r'''(= (collapse-names) (interpret (sorts) (operators ("A" "\"Z\"()") ("B" "\"Z\"()")) (judgments)))
(= (erase $u) (interpret (sorts) (operators ("A" $u) ("B" $u)) (judgments)))
(= (drop-a $u) (interpret (sorts) (operators ("A" $u)) (judgments)))
(= (direct) (interpret (sorts) (operators ("A" "\"Z\"()") ("B" "\"Z\"()") ("Set" "\"Union\"(xs)") ("Tag" "\"Label\"(x)") ("Pair" "\"View\"(y,x)")) (judgments)))
(= (send $next $change $cs)
   (case (ind:receipt-action (main) $next $change LNil "budget=500000")
     (((Action $act $src $dst)
       (map-atom $cs $c (collapse (ind:proof-image path $act $src $dst $c "budget=500000"))))
      ($bad $bad))))
'''
    claims = " ".join(display(c) for _, c, _ in rows)
    small = " ".join(display(c) for name, c, _ in rows if name in ("single", "inside"))
    via = '(LCons (to (later) (extend "Rename")) (LCons (to (later) (collapse-names)) LNil))'
    together = [(claim, want) for name, claim, want in rows if name == "flat"]
    # Removing A can shrink a supplied group to one member or a
    # supplied member to the unit. A forced vector head that vanishes
    # becomes a group selecting the empty prefix of the remaining row.
    changed = []
    commands = []
    for head, kind, unit, group, single in (
        ("Select", "Set", "US", [(0,), (1,), (0,), (1,)], [(0, 0), (0, 0)]),
        ("Divide", "Bag", "UB", [(0,)], [(0, 0)]),
        ("Prefix", "Row", "UV", [()], [(0,)]),
    ):
        whole = app(kind, a, b, c)
        moves = list(requests([(head, app(head, whole, app(kind, a, b)), group),
                               (head, app(head, whole, a), single)]))
        values = " ".join(display(claim) for _, claim, _ in moves)
        target = json.dumps(f'"{unit}"()')
        commands.append(f'!(send (main) (drop-a {target}) ({values}))\n')
        changed.append(moves)

    driver.write_text(prelude + f'''!(send (main) (collapse-names) ({claims}))
!(send (later) (direct) ({claims}))
!(send (main) (erase "\\"US\\"()") ({small}))
!(send (main) (erase "\\"UB\\"()") ({small}))
''' + "".join(commands) + "".join(f'!(ind:carry path (main) {via} {display(claim)} LNil "budget=500000")\n'
              for claim, _ in together))
    loaded, simple, direct, empty, dropped, *paths = run(binary, driver).splitlines()
    assert loaded == "true", loaded

    def verify(code, result, want, tag="Transported"):
        if want is None:
            assert result[:2] == ("TransportPending", "choice-order"), result
            return
        assert result[0] == tag and choices(result[-1]) == want, (want, result)
        verdict = execute(binary, code, f"(check-proof {display(result[-1])})", 500000)
        assert verdict[-1].startswith("(proof checked "), verdict

    for code, answers in ((before, simple), (after, direct)):
        [images] = forms(answers)
        for (name, _, want), [result] in zip(rows, images, strict=True):
            verify(code, result, want)
            if name == "consume":
                def read(claim):
                    text, status = execute(binary, code, f"(read-proof {claim} (citations occurrences selections))",
                                           500000)
                    assert status.startswith("(proof checked "), status
                    return text
                claim = display(result[-1])
                assert f"((supplied member 1) (0 {want[0] + 1}))" in read(claim), claim
                if want == (0,):
                    wrong = claim.replace("(choose 0)", "(choose 1)")
                    assert "((supplied member 1) (0 2))" in read(wrong), wrong
    for answers, goals in ((empty, [(), (0,)]), (dropped, [(), ()])):
        [images] = forms(answers)
        for [result], want in zip(images, goals, strict=True):
            verify(before, result, want)

    for moves, text in zip(changed, paths[:len(changed)], strict=True):
        [images] = forms(text)
        for (name, _, want), [result] in zip(moves, images, strict=True):
            verify(before, result, want)
            if name == "Prefix" and want == (0,):
                target = app("Prefix", app("Row", b, c), app("UV"))
                [(_, independent, _)] = list(requests([(name, target, [want])]))
                assert choices(independent) == want
                wrong = display(result[-1]).replace("(choose 0)", "(choose 1)")
                [refusal] = execute(binary, before, f"(check-proof {wrong})", 500000)
                assert refusal.startswith("(proof invalid-witness "), refusal
    paths = paths[len(changed):]

    # A direct map keeps the two inner C occurrences first. The first
    # leg of the composite moves them after the outer C before flattening.
    for text, (_, want) in zip(paths, together, strict=True):
        [result] = forms(text)
        verify(after, result, (0, 1, 0) if want == (1, 0, 0) else want, "Arrived")
    print(f"Checked {len(rows)} supplied matches twice, five unit maps and a composite with different copy order.")


def scoped_selections(binary, work):
    """Keep local indices, occurrence identities and field boundaries on a map."""
    import re
    from guest_derivations import compile_source, display, execute, forms

    src = Path(__file__).with_name("scoped_selections.module")
    code = compile_source(binary, src, work)
    lib = src.parents[2] / "lib/tcalc_gslt_ind.metta"

    def app(name, *args):
        return f'("{name}"' + "".join(" " + x for x in args) + ")"

    def wrap(value, name="p"):
        return f'("Wrap" ({name}. {value}))'

    def digits(proof):
        words = re.findall(r"\(choose ([0-9 ]+)\)", display(proof))
        assert len(words) <= 1, proof
        return tuple(map(int, words[0].split())) if words else ()

    def read(proof):
        text, checked = execute(binary, code, f"(read-proof {proof} (citations occurrences selections))", 500000)
        assert checked.startswith("(proof checked "), checked
        return text

    a, b, c, d, z = map(app, "ABCDZ")
    pair = app("Set", c, d)
    twin = app("Bag", pair, pair)
    tail = app("Bag", app("Set", a, b), z)
    moved = app("Bag", c, app("Set", a, b))
    data = app("Pair", app("Row", twin, pair), app("Row", pair, tail))
    both = app("Both", data, twin, tail)
    bound = app("Bound", wrap(wrap(app("Set", a, "p", "q", "v", c), "q")), "v")
    # Two positions can use the same subterm. The first vector must
    # retain its prefix digit while the second loses its own. Losing
    # the wrong digit can leave a well-formed proof of the same result.
    prefix = [(1, swap, 0, 0, 0, 0, x, y) for swap in range(2) for x in range(3) for y in range(3)]
    cases = [
        ("literal", app("Look", wrap(app("Set", a, app("View", b), app("View", c)))),
         {"A": "US"}, [(i,) for i in range(4)]),
        ("copy", app("Copy", wrap(app("Bag", a, z, z)), z), {"A": "UB"}, [(0,), (1,)]),
        ("scope", wrap(bound, "v"), {"A": "US"},
         [(p, v, q + 2 * v) for p in (6, 7) for v in (0, 1) for q in (2, 3)]),
        ("identity", both, {"C": "C"}, [word + (1, 0, 0, 0) for word in prefix]),
        ("shrink", both, {"A": "E", "B": "E"}, [word + (0,) for word in prefix]),
        ("start", app("Start", app("Row", moved, z), moved), {"C": "Z"}, [(1, 0, 0, 0)]),
        ("finish", app("Finish", app("Row", pair, moved), moved), {"C": "Z"}, [(1, 0, 0, 0)]),
        ("forced", app("Start", app("Row", a, c), a), {"A": "UV"}, [(0,)]),
    ]
    text = f'''!(import! &self {json.dumps(str(lib))})
(= (main) (stage {json.dumps(str(src))} "Main"))
(= (send $change $cs)
   (case (ind:receipt-action (main) (main) $change LNil "budget=500000")
     (((Action $act $src $dst)
       (map-atom $cs $c (collapse (ind:proof-image path $act $src $dst $c "budget=500000"))))
      ($bad $bad))))
'''
    for name, term, operations, expected in cases:
        *edges, done = execute(binary, code, f'(derivations "T" {term})', 500000)
        assert done.startswith("(derivations complete ") and len(edges) == len(expected), (name, done)
        proofs = [forms(edge)[0][1] for edge in edges]
        if name == "forced":
            assert not digits(proofs[0])
            assert '(vector 0 ("Row" ("A") ("C")) ((supplied member 1) (0 1)))' in read(display(proofs[0]))
        if name == "identity":
            assert list(map(digits, proofs)) == expected
        fields = " ".join(f'("{x}" {json.dumps(json.dumps(y) + "()")})' for x, y in operations.items())
        text += f'!(send (interpret (sorts) (operators {fields}) (judgments)) ({" ".join(map(display, proofs))}))\n'

    driver = work / "scoped-selections.metta"
    driver.write_text(text)
    loaded, *answers = run(binary, driver).splitlines()
    assert loaded == "true", loaded
    for (name, _, _, expected), answer in zip(cases, answers, strict=True):
        [rows] = forms(answer)
        for [result], word in zip(rows, expected, strict=True):
            assert result[0] == "Transported" and digits(result[-1]) == word, (name, word, result)
            proof = display(result[-1])
            observation = read(proof)
            if name == "scope":
                assert '(set 1 (scope (sorts "T") (lam (lam (lam ("Set" ^2 ("C") ^0 ^1)))))' in observation
            if name == "shrink" and word == (1, 1, 0, 0, 0, 0, 0, 0, 0):
                assert "(member (1 1)) (member (0 1))" in observation
                stale = proof.replace("(choose 1 1 0 0 0 0 0 0 0)", "(choose 1 0 0 0 0 0 0 1 0)")
                switched = read(stale)
                assert "(member (1 1)) (member (0 1))" not in switched
                assert '(set 0 ("Set" ("C") ("D")) (group (1 1)))' in switched

    print(f"Checked {sum(len(row[-1]) for row in cases)} images under local binders and nested vector matches.")


def premise_sources(binary, work):
    """Either premise proof gives Done. The map must carry the cited one."""
    from guest_derivations import compile_source, display, execute, forms

    src = Path(__file__).with_name("scoped_selections.module")
    lib = src.parents[2] / "lib/tcalc_gslt_ind.metta"
    module = work / "Choices.module"
    declarations = src.read_text().split("Rewrites {", 1)[0]
    offer = '. a:T, b:T, c:T |- "Pair"(a,"Pair"(b,c)) ~> "Row"(["Bag"({c,"Set"(#{a,b})}),"D"()]);'
    module.write_text(declarations + "Rewrites {\n      Left " + offer + "\n      Right " + offer + """
      Cite . a:T, b:T, c:T, r:Vec(T)
        | "Pair"(a,"Pair"(b,c)) ~> "Row"(["Bag"({c,"Set"(#{a,b})}), ...r])
        |- "Both"(a,b,c) ~> "Done"();
    }
  }
  theory Main()
}
""")
    code = compile_source(binary, module, work)
    *edges, done = execute(binary, code, '(derivations "T" ("Both" ("A") ("B") ("C")))', 500000)
    assert done.startswith("(derivations complete ") and len(edges) == 2, done
    claims = [display(forms(edge)[0][1]) for edge in edges]
    driver = work / "premise-sources.metta"
    text = f'''!(import! &self {json.dumps(str(lib))})
(= (main) (stage {json.dumps(str(module))} "Main"))
'''
    for name in ("C", "Z"):
        change = f'(interpret (sorts) (operators ("C" {json.dumps(json.dumps(name) + "()")})) (judgments))'
        for claim in claims:
            text += f'!(ind:carry path (main) (LCons (to (main) {change}) LNil) {claim} LNil "budget=500000")\n'
    driver.write_text(text)
    loaded, *answers = run(binary, driver).splitlines()
    assert loaded == "true", loaded
    for original, line, digit in zip(claims * 2, answers, [0, 0, 1, 1], strict=True):
        [result] = forms(line)
        assert result[0] == "Arrived", result
        target = display(result[-1])
        assert f"(matched (choose {digit} 0 0)" in target, target
        for rule in ('"Left"', '"Right"'):
            assert (rule in target) == (rule in original), (original, target)
        [verdict] = execute(binary, code, f"(check-proof {target})", 500000)
        assert verdict.startswith("(proof checked "), verdict


def merging_images(binary, work, lib):
    """Test loss of occurrence information when maps identify distinct terms."""
    from guest_derivations import execute, display, forms

    source = """(step one)
(native-binder lam)
(sort "T")
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "U" "T")
(result-sort "Tag" "T")
(result-sort "Out" "T")
(result-sort "Bag" "T")
(result-sort "Set" "T")
(congruence "Tag" 0 "T")
(congruence "Out" 0 "T")
(congruence "Out" 1 "T")
(collection "Bag" bag flatten (unit ("U")) (sort "T"))
(collection "Set" set flatten (unit ("U")) (sort "T"))
(rewrite "Select" (at "T" ("Bag" ("Tag" $x) (@rest $r)) ~> ("Out" ("Tag" $x) ("Bag" (@rest $r)))))
(rewrite "Group" (at "T" ("Set" $x (@rest $r)) ~> ("Out" $x ("Set" (@rest $r)))))
(object-signature)
"""
    target = source.replace('(result-sort "A" "T")\n(result-sort "B" "T")', '(result-sort "Z" "T")')

    def move(left, right, dest, claims):
        ops = (f'(LCons ("A" (Ctor "{left}" (byname LNil LNil))) '
               f'(LCons ("B" (Ctor "{right}" (byname LNil LNil))) LNil))')
        signature = '(LCons ("Bag" bag) (LCons ("Set" set) LNil))'
        action = f'(gslt:interp-stage LNil {ops} LNil LNil {signature})'
        script = work / "identifications.metta"
        script.write_text(f"""!(import! &self {json.dumps(str(lib))})
!(let $route (CompiledRoute {action} {json.dumps(source)} {json.dumps(dest)})
   (map-atom ({" ".join(display(c) for c in claims)}) $claim
     (collapse (gslt:transport-transform-proof $route $claim ""))))
""")
        loaded, batch = run(binary, script).splitlines()
        [moved] = forms(batch)
        assert loaded == "true" and len(moved) == len(claims), batch
        assert all(len(row) == 1 and row[0][0] == "Transported" for row in moved), moved
        return [row[0][1] for row in moved]

    def proofs(kind, name, count):
        term = f'("{kind}" ("Tag" ("A")) ("Tag" ("B")))'
        *edges, done = execute(binary, source, f'(derivations "T" {term})', 80000)
        claims = [forms(edge)[0][1] for edge in edges if f'(rewrite "{name}"' in edge]
        assert done.startswith("(derivations complete ") and len(claims) == count, (done, claims)
        return claims

    def choice(c):
        return c[5][1][2][-1][1:]

    bag = proofs("Bag", "Select", 2)
    direct = move("Z", "Z", target, bag)
    via = move("Z", "Z", target, move("B", "A", source, bag))
    assert len(set(direct)) == 2 and direct == via[::-1], (direct, via)
    assert all(choice(old) == choice(image) for old, image in zip(bag, direct))
    sets = proofs("Set", "Group", 9)
    for old, image in zip(sets, move("Z", "Z", target, sets)):
        a, b = choice(old)
        assert choice(image) == (a if a == b else "2",), (old, image)


def reordered_fields(binary, work):
    """A permutation moves whole selection blocks as well as their members."""
    from guest_derivations import compile_source, execute, forms

    module = work / "Flip.module"
    module.write_text("""Module Flip {
  Theory Main() {
    Types { T; }
    Operations { A () : T; B () : T; C () : T; }
    Terms {
      Fields . left:HashBag(T), right:HashBag(T) |- "fields" left right : T;
      Out . p:T, q:T |- "out" p q : T;
    }
    Rewrites {
      Pick . x:T, y:T, r:HashBag(T), s:HashBag(T)
          |- "Fields"({x,...r},{y,...s}) ~> "Out"(x,y);
    }
  }
  Theory Flipped(b:Main) {
    b Replacements {
      Fields => Flip . right:HashBag(T), left:HashBag(T) |- "flip" right left : T;
      A => Zed . |- "zed" : T;
    }
  }
  theory Main()
}""")
    code = compile_source(binary, module, work)
    term = '("Fields" ((HashBag "T") ("A") ("B")) ((HashBag "T") ("A") ("A") ("C")))'
    *edges, done = execute(binary, code, f'(derivations "T" {term})', 80000)
    assert len(edges) == 6 and done.startswith("(derivations complete "), done
    claims = [forms(edge)[0][1] for edge in edges]
    for claim, image in zip(claims, carry_claims(binary, work, module, "", "Flipped", claims)):
        tag, x, y = claim[5][1][2][-1]
        assert tag == "choose"
        expected = ("choose", ("1", "2", "0")[int(y)], ("1", "0")[int(x)])
        assert image[5][1][2][-1] == expected, (claim, image)


def shared_selections(binary, work):
    """Retain a single shared proof and two independently moved choices."""
    import re
    from guest_derivations import compile_source, display, execute, forms

    module = work / "SharedSelections.module"
    template = Path(__file__).with_name("reply_matching.module").read_text()
    module.write_text(template.replace('{"A","B"}', '{"A","A","B"}').replace(
        "  theory Selection()", """  Theory Turn(b:Selection) { b Replacements { A => Zed . |- "zed" : Term; } }
  theory Selection()""").replace(
        "      Guarded .", """      Twice . x:Term, y:Term, s:HashBag(Term), r:HashBag(Term) |
        "Menu" ~> {x,...s}, "Menu" ~> {y,...r} |- "PickBoth" ~> "Ok";
      Guarded .""").replace("      Choose .", '      PickBoth . |- "both" : Term;\n      Choose .'))
    code = compile_source(binary, module, work)

    def digits(proof):
        return re.findall(r"\(matched \(choose ([012])\)", display(proof))

    for name, count in (("Choose", 3), ("Eligible", 1), ("PickBoth", 9)):
        *edges, done = execute(binary, code, f'(derivations "Term" ("{name}"))', 80000)
        assert len(edges) == count and done.startswith("(derivations complete "), done
        claims = [forms(edge)[0][1] for edge in edges]
        for claim, image in zip(claims, carry_claims(binary, work, module, "", "Turn", claims)):
            expected = [("1", "2", "0")[int(i)] for i in digits(claim)]
            assert digits(image) == expected and len(expected) == (2 if name == "PickBoth" else 1)
            assert "proof-ref" not in display(image)
            if name == "PickBoth":
                assert image[5][0] == "@apply" and display(image).count('(rewrite "Offer"') == 1, image


def renamed_choices(outer, inner, unit, last):
    """Follow the choices for C(D(A,B,x),A,LAST) when A is renamed to Zed."""
    from collection_choices import matches, reordered

    def moves(kind, keys, patterns):
        # Members are kept in name order, and equal copies in their previous order.
        order = range(len(keys)) if kind == "vec" else sorted(range(len(keys)), key=keys.__getitem__)
        return reordered(kind, len(keys), patterns, order)

    others = ["Zed", "B"] if last == "B" else ["Zed"] if outer == "set" else ["Zed", "Zed"]
    names = ["D", *others] if outer == "vec" else [*others, "D"]
    around = moves(outer, names, ("nested", "group"))
    result = {}
    for digits, (group, _) in matches(outer, len(names), ("nested", "group")):
        inside = (["Zed", "B", "^0"] if [names[i] for i in group] == ["D"]
                  else [] if unit == "E" and not group else ["another member"])
        for more, later in moves(inner, inside, ("group", "group")).items():
            result[digits + more] = around[digits] + later
    return result


def renamed_addresses(binary, work, programs):
    """Move the actual selections. An equal target can hide a different proof."""
    from collections import Counter
    from guest_derivations import compile_source, display, execute, forms

    def choices(claim):
        at = claim[5][1][2]
        assert at[0] == "at" and (len(at) == 1 or len(at) == 2 and at[1][0] == "choose"), claim
        return tuple(map(int, at[1][1:])) if len(at) == 2 else ()

    def answers(code, subject):
        *edges, status = execute(binary, code, f'(derivations "T" {subject})', 200000)
        assert status.startswith("(derivations complete "), status
        claims = [forms(edge)[0][1] for edge in edges]
        indexed = {choices(c): c for c in claims}
        assert len(indexed) == len(edges)
        return indexed

    samples = []
    for (outer, inner, unit, repeated), code in programs.items():
        name = f"Nested-{outer}-{inner}-{unit}-{'f' if repeated else 'g'}"
        renamed = work / f"Renamed-{name}.module"
        renamed.write_text((work / f"{name}.module").read_text().replace("theory Main()", """Theory Renamed(m:Main) {
          m Replacements { A => Zed . |- "zed" : T; }
        }
        theory Renamed(Main())"""))
        target = compile_source(binary, renamed, work)
        for last in ("A", "B"):
            term = f'("Wrap" (lam ("C" ("D" ("A") ("B") ^0) ("A") ("{last}"))))'
            prior = answers(code, term)
            images = answers(target, term.replace('"A"', '"Zed"'))
            assert len(prior) == len(images), (name, last)
            sent = carry_claims(binary, work, renamed, "Main", "Renamed", prior.values())
            samples.append((outer, inner, unit, last, target, prior, images, sent))
    changed = shadowed = total = 0
    for outer, inner, unit, last, target, prior, images, sent in samples:
        found = Counter()
        moved = renamed_choices(outer, inner, unit, last)
        for (word, claim), image in zip(prior.items(), sent, strict=True):
            dest = moved[word]
            assert dest in images, (word, dest)
            total += 1
            found[dest] += 1
            renamed = display(claim).replace('"A"', '"Zed"')
            assert choices(image) == dest, (claim, dest, image)
            proof = display(image)
            place = display(images[dest][5][1][2])
            reference = renamed.replace(display(claim[5][1][2]), place)
            expected = execute(binary, target, f"(read-proof {reference} (citations occurrences))", 200000)
            actual = execute(binary, target, f"(read-proof {proof} (citations occurrences))", 200000)
            assert expected[-1].startswith("(proof checked ") and actual[-1].startswith("(proof checked "), actual
            assert expected[0] == actual[0], (claim, dest, actual, expected)
            if word == dest:
                continue
            changed += 1
            stale = execute(binary, target, f"(check-proof {renamed})", 200000)[-1]
            if stale.startswith("(proof checked "):
                # Only equal copies may hide this change in the present family.
                assert outer == "bag" and last == "A" and images[word][4] == images[dest][4]
                shadowed += 1
            else:
                assert stale.startswith("(proof invalid-witness "), (renamed, stale)
        assert found == Counter(images.keys()), found
    assert 0 < shadowed < changed
    print(f"Moved the choices of {total} proofs for {len(samples)} renamed subjects. "
          f"{changed} addresses changed, including {shadowed} with equal targets.")


def set_addresses(binary, work):
    """Check the covers in SetAddresses.leaving_count, including a repeated read."""
    from collections import Counter
    from itertools import product
    from guest_derivations import display, execute, forms

    for ports in ("AB", "ABA"):
        program = member_program(binary, work, "set", ports)
        question = '(derivations "T" ("Members" ("A") ("B") ("X")))'
        *edges, status = execute(binary, program, question, 50000)
        assert status.startswith("(derivations complete "), status

        # Independently assign each survivor to the context, the rule or both.
        # A and B can also be spent. X must survive.
        expected = {}
        for flags in product(range(4), range(4), range(1, 4)):
            outside = {x for x, f in zip("ABX", flags) if f & 1}
            inside = {x for x, f in zip("ABX", flags) if f & 2}
            part = sorted(set(ports) | inside)
            cut = () if not outside else (("cut", *(
                ("keep", str(i)) if x in outside else str(i) for i, x in enumerate(part))),)
            digits = []
            for i, x in enumerate(ports):
                keep = x in ports[i + 1:] or x in inside
                digits.append(str(2 * part.index(x) + keep))
                if not keep:
                    part.remove(x)
            address = ("at", *cut, ("choose", *digits))
            assert address not in expected
            expected[address] = tuple(sorted(inside | outside | {"Done"}))
        assert sorted(Counter(expected.values()).values()) == [3, 9, 9, 27]
        for edge in edges:
            [(_, claim)] = forms(edge)
            head, *items = claim[4]
            survivors = tuple(json.loads(x) for x, in items)
            assert head == '"Members"' and survivors == expected.pop(claim[5][1][2]), claim
            [reply] = execute(binary, program, display(claim), 50000)
            assert reply.startswith("(proof checked "), reply
        assert not expected, expected


def binder_in_bag(binary, work, lib):
    """Use a name and a process from the same message inside one continuation."""
    from guest_derivations import execute

    source = work / "two-binders.module"
    source.write_text('''Module TwoBinders {
      Theory Main() {
        Types { Proc; Name; }
        Operations {
          Nil () : Proc;
          Quote (p : Proc) : Name;
          Send (n : Name, p : Proc) : Proc;
          Receive (n : Name, body : [x : Name, y : Proc] Proc) : Proc;
        }
        Terms {
          Par . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
        }
        Rewrites {
          Meet . n:Name, p:Proc, k:Name -> Proc -> Proc, rest:HashBag(Proc)
            |- "Par"({"Receive"(n, ^[x,y].?k[x,y]), "Send"(n,p), ...rest})
               ~> "Par"({?k["Quote"(p),p], ...rest});
        }
      }
      theory Main()
    }''')
    subject = ('"Par"({"Receive"("Quote"("Nil"()), ^[x,y]."Send"(x,y)),'
               ' "Send"("Quote"("Nil"()),"Send"("Quote"("Nil"()),"Nil"()))})')
    wrong = subject.replace('"Send"(x,y)', '"Send"(y,x)')
    program = work / "two-binders.tcalc"
    driver = work / "two-binders.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(lib))})
!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {json.dumps(str(source))} "" LNil))
         ((Compiled 1 0 $text) (gslt:inference-language $lang))
         ($_ (fs:write {json.dumps(str(program))} $text))
         ($reader (gslt:pattern-reader))
         ($term (gslt:read-term $reader $lang {json.dumps(subject)}))
         ($bad (gslt:read-term $reader $lang {json.dumps(wrong)})))
   (case (gslt:transform-object-at $lang (tbase "Proc") LNil $bad)
     (((gslt:invalid $_ $_) (gslt:transform-object-at $lang (tbase "Proc") LNil $term)))))
''')
    lines = run(binary, driver).splitlines()
    assert len(lines) == 2, lines
    before = json.loads(lines[1])
    code = program.read_text()
    assert '(telescope "Receive" (Pi "Name"' in code and '(collection "Par" bag' in code, code
    result, status = execute(binary, code, f'(successors "Proc" {before})', 50000)
    assert status.startswith("(successors complete "), status
    message = '("Send" ("Quote" ("Nil")) ("Nil"))'
    after = f'("Send" ("Quote" {message}) {message})'
    assert result.startswith(f'(successor {after} (witness '), result
    witness = result[result.index("(witness "):-1]
    communication_addresses(binary, code)
    for target, expected in ((after, "checked"), (message, "invalid-witness")):
        reply = execute(binary, code, f'(read-proof "Proc" {before} ~> {target} {witness})', 50000)
        assert reply[-1].startswith(f"(proof {expected} "), reply


def packed_receipt(reply, normal=False):
    """Two left slots become ordered conditional uses of First, each reopening Proc."""
    proc = '"Proc"'
    request, response = ('"Request"', '^0'), (reply, '^0')

    def group(value):
        return '"Pool"', value, ('"Empty"',)

    def box(value):
        return '"Box"', ('lam', ('"Pool"', value, request))

    def lifted(site, before, after, end, inner):
        premise = 'scope', ('sorts', proc), ('lam', ('step', proc, before, after, inner))
        return 'witness', ('rewrite', '"First"', site, end, ('premises', premise))

    # Checking contracts the unit, but both source choices are made
    # against the written grouping even in the normalized reading.
    left, right = (request, response) if normal else (group(request), group(response))
    leaf = 'witness', ('rewrite', '"Advance"', ('at', ('in', request)), response)
    inside = 'at', ('in', group(request)), ('choose', '1')
    child = lifted(inside, request, response, right, leaf)
    outside = 'at', ('in', box(group(request))), '0', '0', ('choose', '1', '0', '1')
    return 'prove', proc, box(left), '~>', box(right), lifted(outside, left, right, box(right), child)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("monoids", type=Path, help="the authored CollectionIndependentMonoids.module")
    parser.add_argument("work", type=Path)
    parser.add_argument("--full", action="store_true", help="also compare every address in larger and nested collections")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    monoids = args.monoids.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    arities(binary, work, lib)
    algebras(binary, work, lib)
    under_binders(binary, work, lib)
    carrier_fields(binary, work, lib)
    nested_inclusions(binary, work, lib)
    reordered_fields(binary, work)
    scoped_cuts(binary, work)
    shared_selections(binary, work)
    returned_values(binary, work)
    from check_argument_partitions import check_packing
    check_packing(binary, work)
    supplied_sets(binary, work)
    scoped_selections(binary, work)
    premise_sources(binary, work)
    merging_images(binary, work, lib)
    binder_in_bag(binary, work, lib)
    set_addresses(binary, work)
    if args.full:
        compare_addresses(binary, work)
        nested_addresses(binary, work)
    module = Path(__file__).with_name("collection_replacement.module")
    script = work / "replacement.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(lib))})
(= (replacement-route $source $target)
   (gslt:compile-inference-route {json.dumps(str(module))} $source $target LNil))
(= (source-value) ("Box" (lam ("P" ("P" ("Request" ^0) ("Empty")) ("Request" ^0)))))
(= (target-value) ("Box" (lam ("P" ("P" ("Reply" ^0) ("Empty")) ("Request" ^0)))))
(= (written-value $rest) ("Box" (lam ("Pool" ("Pool" ("Request" ^0) ("Empty")) $rest))))
(= (source-proof) (prove "Proc" (source-value) ~> (target-value)
                     (witness (rewrite "Advance" (at 0 0 0 0) (target-value)))))
(= (checked-reading (CompiledRoute $map $before $after) (Transported (prove $sort $source $dir $target $proof)))
   (let ((proof-reading $left $right $witness) (proof checked (work $w)))
          (gslt:run-stage-goal $after (read-proof $sort $source $dir $target $proof) "")
      (proof-reading $left $right $witness)))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ((Transported (prove $sort $source ~> $target $proof))
           (gslt:transport-transform-proof (CompiledRoute $map $before $after) (source-proof) ""))
         ($later (replacement-route "PackedEntry" "Renamed"))
         ($whole (replacement-route "" "Full"))
         ($composed (gslt:transport-transform-proof $later (prove $sort $source ~> $target $proof) ""))
         ($direct (gslt:transport-transform-proof $whole (source-proof) "")))
   (packed-results (prove $sort $source ~> $target $proof)
     (gslt:run-stage-goal $after (read-proof $sort $source ~> $target $proof) "")
     $composed $direct
     (same-reading (== (checked-reading $later $composed) (checked-reading $whole $direct)))))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("P" ("P" ("Request" ("Marker")) ("Empty")) ("Marker")))
         ($right ("P" ("Request" ("Marker")) ("P" ("Empty") ("Marker")))))
   (association (gslt:transport-transform-proof (CompiledRoute $map $before $after)
     (prove "Proc" $left = $right (witness (forward "Associate" (at) $right))) "")))
!(let* (($route (replacement-route "" "OpenPacked"))
         ($left ("P" ("Request" ("Marker")) ("Empty")))
         ($right ("Request" ("Marker"))))
   (unit (gslt:transport-transform-proof $route
     (prove "Proc" $right = $left (witness (symmetry $left (forward "Unit" (at) $right)))) "")))
!(let* (($packed (replacement-route "" "Packed"))
         ((CompiledRoute $_ $_ $closed) $packed)
         ((CompiledRoute $_ $_ $open) (replacement-route "" "OpenPacked"))
         ($left ("Box" (lam ("Pool" ("Request" ^0) ("Request" ^0)))))
         ($right ("Box" (lam ("Pool" ("Reply" ^0) ("Request" ^0)))))
         ($written (written-value ("Request" ^0)))
         ($raw (prove "Proc" $left ~> $right
                 (witness (rewrite "Advance" (at (in $written) 0 0 0 0) $right))))
         ($stripped (prove "Proc" $left ~> $right
                      (witness (rewrite "Advance" (at 0 0 0 0) $right)))))
   (packed-access
     (gslt:transport-transform-proof $packed (source-proof) "")
     (gslt:run-stage-goal $closed (check-proof $raw) "")
     (gslt:run-stage-goal $open (check-proof $raw) "")
     (gslt:run-stage-goal $open (check-proof $stripped) "")))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("Box" (lam ("Pool" ("Request" ^0) ("Request" ^0)))))
         ($target ("Box" (lam ("Pool" ("Reply" ^0) ("Request" ^0)))))
         ($wrong (written-value ("Marker"))))
   (separation
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $target
       (witness (rewrite "Advance" (at (in $wrong) 0 0 0 0) $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $target
       (witness (rewrite "Advance" (at (in (written-value ("Request" ^0))) 0 0 0 1) $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left = $target (witness (structural $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $left (witness (structural $left))) "")))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("Pool" ("Pool" ("Request" ("Marker")) ("Empty")) ("Empty") ("Marker")))
         ($right ("Pool" ("Reply" ("Marker")) ("Marker"))))
   (written-cut (gslt:run-stage-goal $after (prove "Proc" $left ~> $right
     (witness (rewrite "Advance" (at (in $left) (cut 0 1)) $right))) "")
      (gslt:run-stage-goal $after (prove "Proc" $left ~> $right
     (witness (rewrite "Advance" (at (in $left) (cut 1 2)) $right))) "")))
!(let* (($route (gslt:compile-inference-route {json.dumps(str(monoids))} "Operations" "Collections" LNil))
         ($left ("Add" ("Zero") ("One"))) ($right ("Mul" ("Zero") ("One"))))
   (monoids (gslt:transport-transform-proof $route
      (prove "Number" $left ~> $right (witness (rewrite "Compute" (at) $right))) "")))
!(let* (($route (replacement-route "SingleCarrier" "DistinguishCarriers"))
         ($left ("Group" ("One") ("Three"))) ($right ("Group" ("Two") ("Three"))))
   (distinguished-carrier (gslt:transport-transform-proof $route
     (prove "Item" $left = $right (witness (forward "ReplaceOne" (at 0) $right))) "")))
''')
    result = run(binary, script).splitlines()
    from guest_derivations import forms
    [packed] = [line for line in result if line.startswith("(packed-results ")]
    [(_, first, (reading, verdict), composed, direct, agreement)] = forms(packed)
    assert first == packed_receipt('"Reply"'), first
    _, _, left, _, right, proof = packed_receipt('"Reply"', normal=True)
    assert reading == ("proof-reading", left, right, proof) and verdict[:2] == ("proof", "checked"), packed
    assert composed == ("Transported", packed_receipt('"Response"', normal=True)), composed
    assert direct == ("Transported", packed_receipt('"Response"')), direct
    assert agreement == ("same-reading", "true"), agreement
    [associate] = [line for line in result if line.startswith("(association ")]
    assert "(Transported " in associate and "(structural " in associate, associate
    [unit] = [line for line in result if line.startswith("(unit ")]
    assert "(Transported " in unit and '(symmetry ' in unit and '(forward "Unit" (at (in ' in unit, unit
    # Even without Member, First can cite the child. Direct descent
    # needs both the Member permission and the written grouping.
    [access] = [line for line in result if line.startswith("(packed-access ")]
    [(_, framed, (closed,), (opened,), (stripped,))] = forms(access)
    assert framed == ("Transported", first), framed
    assert closed[:2] == stripped[:2] == ("proof", "invalid-witness"), access
    assert opened[:2] == ("proof", "checked"), access
    [separation] = [line for line in result if line.startswith("(separation ")]
    assert separation.count("(proof invalid-witness ") == 4, separation
    [cut] = [line for line in result if line.startswith("(written-cut ")]
    assert "(proof checked " in cut and "(proof invalid-witness " in cut, cut
    [named] = [line for line in result if line.startswith("(monoids ")]
    assert '(Transported (prove "Number" ("Sum" ((HashBag "Number")' in named, named
    assert '("Product" ((HashBag "Number")' in named and '(rewrite "Compute" (at (in' in named, named
    [carrier] = [line for line in result if line.startswith("(distinguished-carrier ")]
    assert '(Transported (prove "Item" ("Group" ((HashBag "Item")' in carrier, carrier
    assert '(at (in ("Group" ((HashBag "Item") ("One") ("Three")))) 0 0)' in carrier, carrier
    print("Authored collection replacements carry selected places through normal forms and compose with renaming.")


if __name__ == "__main__":
    main()
