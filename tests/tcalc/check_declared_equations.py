#!/usr/bin/env python3
"""Search and replay typed equation witnesses from authored GSLT modules."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

from check_contextual_gslt import run


@dataclass(frozen=True)
class Goal:
    name: str
    module: str
    relation: str
    source: str
    target: str
    equations: int
    labels: tuple[str, ...]
    sort: str = "Proc"
    target_sort: str = ""


GOALS = (
    Goal("exchange", "Pi", "=",
         '"PiRep"("PiNu"(^x."PiNu"(^y."PiOut"(x,y))))',
         '"PiRep"("PiNu"(^y."PiNu"(^x."PiOut"(x,y))))',
         8, ("RestrictionExchange",)),
    Goal("extrusion", "Pi", "~>",
         '{"PiNu"(^y."PiInp"(a, ^x."PiOut"(x,y))), "PiOut"(a,b)}',
         '"PiNu"(^y."PiOut"(b,y))',
         8, ("ScopeExtrusion", "Comm")),
    Goal("replication", "Pi", "~>",
         '{"PiRep"("PiInp"(a, ^x."PiOut"(x,a))), "PiOut"(a,b)}',
         '{"PiRep"("PiInp"(a, ^x."PiOut"(x,a))), "PiOut"(b,a)}',
         8, ("ReplicationUnfold", "Comm")),
    Goal("ambient", "AmbientNu", "~>",
         '{"AAmb"(a,"ANu"(^y."AIn"(b,"AZero"))), "AAmb"(b,"AZero")}',
         '"ANu"(^y."AAmb"(b,"AAmb"(a,"AZero")))',
         9, ("AmbientBoundary", "ScopeExtrusion", "In")),
    Goal("ccs", "CCS", "~>",
         '{"CNu"(^y."CSum"({"CAct"(a,"CSum"({"CTau"("CNil")}))})), "CSum"({"CCoAct"(a,"CNil")})}',
         '"CNu"(^y."CSum"({"CTau"("CNil")}))',
         4, ("ScopeExtrusion", "React")),
    Goal("alias", "Aliased", "~>", '"A"', '"C"', 1, ("Alias", "Fire"), sort="Term"),
)


def lower_goal(goal, modules, output, *, module_path=None, theory="",
               free='(LCons ("a" (tbase "Name")) (LCons ("b" (tbase "Name")) LNil))'):
    module, library, source, target, destination, entry = map(json.dumps, (
        str(module_path or modules / f"{goal.module}.module"), str(modules), goal.source, goal.target, str(output), theory,
    ))
    sort = json.dumps(goal.sort)
    target_sort = json.dumps(goal.target_sort or goal.sort)
    written_sort = json.dumps(sort if sort == target_sort else f"(sorts {sort} {target_sort})")
    return f'''!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {module} {entry} (LCons {library} LNil)))
   ((Compiled $rules $frames $text) (gslt:transform-language $lang))
   ($free {free})
   ($reader (gslt:pattern-reader))
   ($source (gslt:transform-object-at $lang (tbase {sort}) $free (gslt:read-term $reader $lang {source})))
   ($target (gslt:transform-object-at $lang (tbase {target_sort}) $free (gslt:read-term $reader $lang {target})))
   ($written (fs:write {destination} (format-args "{{}}(prove {{}} {{}} {goal.relation} {{}})\\n" ($text {written_sort} $source $target)))))
  (lowered {json.dumps(goal.name)}))'''


def write_goal(work, name, declarations, goal, witness=None):
    result = work / f"{name}.tcalc"
    statement = goal if witness is None else f"{goal[:-1]} {witness})"
    result.write_text(f"{declarations}\n{statement}\n")
    return result


def late_firings(binary, work):
    """Test guards against settling an incomplete side of a search."""
    expand = '''(step one)
(native-binder lam)
(result-sort "a" "S")
(result-sort "b" "B")
(result-sort "f" "S")
(congruence "f" 0 "S")
(equation "expand" (at "S" ("a") = ("f" ("a"))))
(rewrite "go" (at (sorts "S" "B") ("f" ("a")) ~> ("b")))
(object-signature)'''
    # The target has no equations. The directed action still becomes
    # available after expanding the source, with a different output sort.
    conditional = '''(step one)
(native-binder lam)
(result-sort "x" "S")
(result-sort "y" "S")
(result-sort "p" "S")
(result-sort "q" "S")
(result-sort "f" "S")
(congruence "f" 0 "S")
(equation "law" (at "S" ("x") = ("y") (when (step "S" ("p") ("q")))))
(equation "expand" (at "S" ("y") = ("f" ("y"))))
(rewrite "go" (at "S" ("p") ~> ("q")))
(object-signature)'''
    # The first visit has no answer to the conditional equation yet.
    for name, rules, question in [
        ("directed", expand, '(prove (sorts "S" "B") ("a") ~> ("b"))'),
        ("directed-path", expand, '(prove (sorts "S" "B") ("a") ~>* ("b"))'),
        ("conditional", conditional, '(prove "S" ("x") = ("y"))'),
    ]:
        path = write_goal(work, f"late-{name}", rules, question)
        output = run(binary, "--lang", "tcalc", "--profile", "budget=15000", path).splitlines()
        assert len(output) == 2 and output[1].startswith("(proof proved "), (name, output)
        proof = write_goal(work, f"late-{name}-proof", rules, question, output[0])
        assert run(binary, "--lang", "tcalc", proof).startswith("(proof checked "), name
        cut = run(binary, "--lang", "tcalc", "--profile", "budget=1", path)
        assert cut.startswith("(proof unfinished "), (name, cut)


def collection_fillings(binary, work):
    """The target can forget the position and even the value chosen at a hole."""
    cases = (
        ("set", "HashSet", "", '("C" ("K"))', '("K")'),
        ("bag", "HashBag", "", '("C" ("A") ("K"))', '("A")'),
        ("bag", "HashBag", ' flatten (unit ("E"))', '("K")', '("E")'),
        ("bag", "HashBag", ' flatten (unit ("E"))', '("C" ("A") ("A") ("K"))', '("C" ("A") ("A"))'),
    )
    for n, (kind, carrier, laws, target, choice) in enumerate(cases):
        for direction, sides in (("forward", '("U" $x) = $y'), ("reverse", '$y = ("U" $x)')):
            program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "E" "T")
(result-sort "K" "T")
(result-sort "Z" "V")
(result-sort "U" "T")
(congruence "U" 0 "V")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T"){laws})
(equation "Pick" (at "T" {sides}))"""
            for bound in (False, True):
                def wrap(value):
                    return f"(lam {value})" if bound else value

                sort, place = ('(Arrow "T" "T")', "0 1") if bound else ('"T"', "1")
                # The replacement can mention the enclosing binder.
                end = target.replace('("A")', '^0') if bound else target
                picked = choice.replace('("A")', '^0') if bound else choice
                key = f"fill-{n}-{direction}-{int(bound)}"
                source = wrap('("C" ("K") ("U" ("Z")))')
                goal = f"(prove {sort} {source} = {wrap(end)})"
                path = write_goal(work, key, program, goal)
                lines = run(binary, "--lang", "tcalc", "--profile", "budget=30000", path).splitlines()
                expected = wrap(f'("C" ("K") {picked})')
                prefix = f'(witness ({direction} "Pick" (at {place}) '
                assert len(lines) == 2 and lines[1].startswith("(proof proved "), (key, lines)
                assert lines[0] == prefix + expected + "))", (key, lines)
                for label, proof in (("found", lines[0]), ("compact", prefix + wrap(end) + "))")):
                    path = write_goal(work, key + "-" + label, program, goal, proof)
                    result = run(binary, "--lang", "tcalc", path)
                    assert result.startswith("(proof checked "), (key, label, result)
                # Change the untouched member in both the goal and its certificate.
                forged = wrap(end.replace('("K")', '("A")'))
                path = write_goal(work, key + "-changed", program, f"(prove {sort} {source} = {forged})",
                                  prefix + forged + "))")
                result = run(binary, "--lang", "tcalc", path)
                assert result.startswith("(proof invalid-witness "), (key, result)

    # A proper part of a flattened collection uses the same filling law.
    for kind, carrier, cut in (("vec", "Vec", "segment 0 2"),
                               ("bag", "HashBag", "cut 0 1"), ("set", "HashSet", "cut 0 1")):
        program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "D" "T")
(result-sort "K" "T")
(result-sort "E" "T")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T") flatten (unit ("E")))
(equation "Pick" (at "T" ("C" ("A") ("B")) = $y))"""
        key = f"fill-{kind}-cut"
        source = '("C" ("A") ("B") ("K"))'
        target = '("C" ("D") ("K"))'
        goal = f'(prove "T" {source} = {target})'
        path = write_goal(work, key, program, goal)
        proof, verdict = run(binary, "--lang", "tcalc", "--profile", "budget=30000", path).splitlines()
        assert verdict.startswith("(proof proved ") and f"(at ({cut}))" in proof, (proof, verdict)
        path = write_goal(work, key + "-replay", program, goal, proof)
        assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
        wrong = target.replace('("K")', '("A")')
        path = write_goal(work, key + "-changed", program, goal.replace(target, wrong), proof.replace(target, wrong))
        assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")
        if kind == "set":
            overlap = '("C" ("A") ("D") ("K"))'
            proof = f'(witness (forward "Pick" (at (cut (keep 0) 1)) {overlap}))'
            path = write_goal(work, key + "-keep", program, goal.replace(target, overlap), proof)
            assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")


def scoped_fillings(binary, work):
    """Match the enclosing collection before choosing a value inside each binder."""
    grammar = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "K" "T")
(result-sort "U" "T")
(congruence "U" 0 "T")
(result-sort "V" "T")
(congruence "V" 0 "T")
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(result-sort "Box" "T")
(congruence "Box" 0 (Arrow "T" "T") (body "T"))
(result-sort "C" "T")
(collection "C" bag (rest (HashBag "T")) (sort "T"))
(result-sort "D" "T")
(collection "D" set (rest (HashSet "T")) (sort "T"))
(result-sort "S" "T")
(collection "S" set (rest (HashSet "T")) (sort "T") flatten)
"""

    def trial(name, start, end, ports, rhs="$y", *, index=None, changed=None):
        program = grammar + f'(equation "Pick" (at "T" ("U" $x) = {rhs}))'
        goal = f'(prove "T" {start} = {end})'

        def run_goal(label, witness=None, request=goal):
            path = write_goal(work, name + "-" + label, program, request, witness)
            return run(binary, "--lang", "tcalc", "--profile", "budget=60000", path).splitlines()

        prefix = f'(witness (forward "Pick" (at {ports}) '
        proof, verdict = run_goal("search")
        assert verdict.startswith("(proof proved ") and proof.startswith(prefix), (name, proof, verdict)
        if index is not None:
            marker = f"(lam ^{index})"
            assert marker in proof, proof
            wrong = proof.replace(marker, f"(lam ^{1 - index})")
            assert run_goal("swapped", wrong)[-1].startswith("(proof invalid-witness "), wrong
        for label, witness in (("printed", proof), ("compact", prefix + end + "))")):
            reading, verdict = run_goal(label, witness, goal.replace("(prove ", "(read-proof "))
            assert verdict.startswith("(proof checked "), (name, label, reading, verdict)
            if index is not None:
                assert marker in reading, (label, reading)
        if changed:
            wrong = prefix + changed + "))"
            result = run_goal("changed", wrong, f'(prove "T" {start} = {changed})')
            assert result[-1].startswith("(proof invalid-witness "), (name, result)
        return run_goal

    keep = '("Box" (x. ("K")))'
    hole = '("Box" (x. ("U" x)))'
    trial("member", f'("C" {keep} {hole})', f'("C" ("Box" (z. z)) {keep})',
          "1 0 0", changed='("C" ("Box" (z. z)) ("Box" (x. ("A"))))')
    fixed = f'("Box" (u. ("D" {keep})))'
    start = f'("C" {fixed} ("Box" (w. ("D" {keep} {hole}))))'
    for index, value in enumerate(("v", "w")):
        end = f'("C" ("Box" (w. ("D" ("Box" (v. {value})) {keep}))) {fixed})'
        trial(f"nested-{index}", start, end, "1 0 0 1 0 0", index=index)

    # After deduplication either member can be selected. The unchanged
    # argument of Pair determines which of those choices can work.
    pair = '("Pair" ("A") ("A")) ("Pair" ("K") ("K"))'
    trial("shared", f'("D" {pair} ("Pair" ("A") ("U" ("A"))))', f'("D" {pair})', "1 1")

    # A flattened filling can overlap the context even at equal arity.
    start, end = '("S" ("K") ("U" ("A")))', '("S" ("K") ("V" ("A")))'
    trial("overlap", start, end, "1", '("S" ("K") ("V" $y))')
    check = trial("explicit", start, end, "1")
    actual = f'(witness (forward "Pick" (at 1) ("S" ("K") {end})))'
    reading, verdict = check("retained", actual, f'(read-proof "T" {start} = {end})')
    assert verdict.startswith("(proof checked ") and actual in reading, reading


def conditional_cancellation(binary, work):
    """Erasing F(G(x)) can hide the only successful premise."""
    signature = """(step one)
(result-sort Z A)
(result-sort Done A)
(result-sort F A)
(congruence F 0 B)
(result-sort G B)
(congruence G 0 A)
(result-sort Box A)
(congruence Box 0 A)"""
    equation = '(equation Cancel (F (G $x)) = $x)'
    table = '(relation-table expanded (sorts A) (tuple (F (G (Z)))))'
    rule = '(rewrite Act (at A (Box $x) ~> (Done) (when (relation expanded (sorts A) $x))))'

    def execute(program, question):
        path = write_goal(work, "condition", program, question)
        return run(binary, "--lang", "tcalc", "--profile", "budget=5000", path).splitlines()

    for order in ((equation, table, rule), (rule, table, equation)):
        program = "\n".join((signature, *order))
        for source in ("(Box (Z))", "(Box (F (G (Z))))"):
            claim = f"(prove A {source} ~> (Done))"
            proof, verdict = execute(program, claim)
            assert verdict.startswith("(proof proved "), (proof, verdict)
            [checked] = execute(program, claim[:-1] + " " + proof + ")")
            assert checked.startswith("(proof checked "), checked
            outcomes = execute(program, source)
            assert "(finished false)" in outcomes[-1] and not any(
                line.startswith("(outcome (Box ") for line in outcomes), outcomes

    direct = "\n".join((signature, equation, "(rewrite Act (at A (Box $x) ~> (Done)))"))
    outcomes = execute(direct, "(Box (F (G (Z))))")
    assert "(finished true)" in outcomes[-1] and "(outcome (Done))" in outcomes, outcomes


def applied_premises(binary, work):
    """A premise asks its judgment about the value of an applied function."""
    program = """(step one)
(native-binder lam)
(result-sort A T) (result-sort Done T)
(result-sort G T) (congruence G 0 T)
(result-sort H T) (congruence H 0 T)
(result-sort Go T) (congruence Go 0 (Arrow T T) (body T))
(mode holds (in $t) (out) (sorts T))
(infer Fact --- (holds (G (A))))
(rewrite Act (at T (Go $f) ~> (Done) (when (relation holds (sorts T) (@apply $f (A))))))"""

    def execute(body, proof=""):
        question = f"(prove T (Go (x. {body})) ~> (Done){proof and ' ' + proof})"
        path = write_goal(work, "applied", program, question)
        return run(binary, "--lang", "tcalc", path).splitlines()

    for body in ("(G x)", "(G (A))"):
        lines = execute(body)
        assert len(lines) == 2 and lines[1].startswith("(proof proved "), (body, lines)
        proof = lines[0]
        [checked] = execute(body, proof)
        assert checked.startswith("(proof checked "), (body, checked)
        for other in ("(H x)", "(G (G x))", "x"):
            [verdict] = execute(other)
            assert verdict.startswith("(proof refused "), (other, verdict)
            [verdict] = execute(other, proof)
            assert verdict.startswith("(proof invalid-witness "), (other, verdict)


def hidden_frames(binary):
    """Erasing a singleton or a unit must preserve the permitted rewrites."""
    from subprocess import run as invoke
    from guest_derivations import display, execute, forms

    base = """(step one)
(native-binder lam)
(result-sort A T) (result-sort B T) (result-sort Z T)
(result-sort W T) (congruence W 0 T) (context W 0)
(result-sort C T) (congruence C each T)
(collection C set (rest (HashSet T)) (sort T) flatten (unit (Z)))"""
    step = '(rewrite Act (at T (A) ~> (B)))'
    ordinary = base + "\n" + step
    allowed = base + "\n(context C each)\n"
    active = allowed + step

    def check(program, term, n, *, compatible=False, complete=True, proofs=None):
        def run(question):
            if compatible:
                question = f"(compatible {question})"
            return execute(binary, program, question, 5000)

        prefix = "compatible-" if compatible else ""
        for command in ("outgoing", "derivations"):
            *edges, status = run(f"({command} T {term})")
            result = "complete" if complete else "unfinished"
            assert status.startswith(f"({prefix}{command} {result} "), (term, status)
            claims = [forms(line)[0][1] for line in edges]
            destinations = {(claim[1] if compatible else claim)[4] for claim in claims}
            if complete:
                assert len(destinations) == n, (term, destinations)
                count = proofs if proofs and command == "derivations" else n
                assert len(claims) == len(set(claims)) == count, (term, claims)
            else:
                assert len(destinations) >= n, (term, destinations)
            for claim in claims:
                reply = execute(binary, program, display(claim), 50000)[-1]
                assert reply.startswith(f"({prefix}proof checked "), (claim, reply)

    check(ordinary, "(A)", 1)
    check(ordinary, "(W (A))", 1)
    check(ordinary, "(W (A))", 4, compatible=True)
    check(active, "(A)", 2)
    check(active, "(W (W (A)))", 8)
    check(allowed + '(rewrite Act (at T (C (A) (A) (@rest $r)) ~> (C (B) (@rest $r))))',
          "(A)", 2, proofs=4)
    nested = """(result-sort Box T) (congruence Box 0 T)
(result-sort Out T) (congruence Out 0 T)
(rewrite Lift (at T (Box $x) ~> (Out $y) (when (step T $x $y))))"""
    check(active + "\n" + nested, "(Box (A))", 4)
    unit = allowed + '(rewrite Unit (at T (Z) ~> (B)))'
    check(unit, "(W (A))", 3)
    check(unit, "(Z)", 1)
    check(unit.replace("set", "bag").replace("HashSet", "HashBag"), "(A)", 1)
    check(unit.replace("set", "vec").replace("HashSet", "Vec"), "(A)", 2)
    nested_unit = unit.replace(" flatten", "")
    check(nested_unit, "(C (A))", 4, complete=False)
    check(nested_unit, "(Z)", 4, complete=False)
    check(unit.replace("(context C each)", ""), "(A)", 0)

    # A bound variable has no part for a collection in the pattern to present.
    opened = base + """
(result-sort U T) (congruence U 0 T)
(result-sort Box T) (congruence Box 0 (Arrow T T) (body T))
(rewrite Open (at T (Box (x. (U (C (A) $y)))) ~> $y))"""
    check(opened, "(Box (x. x))", 0)
    check(opened, "(Box (x. (U (A))))", 2)

    # A unit of a second bag can itself be exposed inside the first one.
    pairs = unit.replace("set", "bag").replace("HashSet", "HashBag") + """
(result-sort X T) (result-sort D T) (context D each)
(collection D bag (rest (HashBag T)) (sort T) flatten (unit (X)))"""
    check(pairs, "(A)", 4, complete=False)
    alternate = "(prove T (A) ~> (C (A) (D (Z) (C (X) (B)))))"
    answer = execute(binary, pairs, alternate, 5000)
    assert answer[-1].startswith("(proof proved "), answer

    # A second unit can supply a position twice, but cannot match A
    # and B there. An impossible view must leave a finite empty result.
    empty = allowed + """(result-sort X T) (result-sort D T) (context D each)
(collection D bag (rest (HashBag T)) (sort T) flatten (unit (X)))
(rewrite Join (at T (C (A) (B)) ~> (X)))"""
    check(empty, "(A)", 0)

    # A structural collection and its member have different sorts.
    for op, kind in (("HashSet", "set"), ("HashBag", "bag"), ("Vec", "vec")):
        bad = f"(step one) (collection ({op} T) {kind} flatten)"
        rejected = invoke([binary, "--lang", "tcalc", "/dev/stdin"],
                          input=bad, capture_output=True, text=True)
        assert rejected.returncode == 2 and "compatible result sorts" in rejected.stderr, rejected

    # Alternating the two different constructors exposes arbitrarily
    # many outcomes in a single firing. One missing permission is decisive.
    other = active + """
(result-sort D T) (congruence D each T)
(collection D set (rest (HashSet T)) (sort T) flatten)"""
    check(other, "(A)", 2)
    check(other, "(A)", 5, compatible=True, complete=False)
    both = other + "\n(context D each)"
    check(both, "(A)", 5, complete=False)
    target = "(C (A) (D (A) (C (A) (B))))"
    for program, verdict in ((both, "proved"), (other, "refused")):
        result = execute(binary, program, f"(prove T (A) ~> {target})", 5000)
        assert result[-1].startswith(f"(proof {verdict} "), (program, result)
    # The outer C merges with the visible C until a D separates them.
    visible = both.replace(step, '(rewrite Act (at T (C (A) (B)) ~> (Z)))')
    answer = '(D (C (A) (B)) (Z))'
    target = f'(C (A) (B) {answer})'
    reply = execute(binary, visible, f'(prove T (C (A) (B)) ~> {target})', 10000)
    assert reply[-1].startswith("(proof proved "), reply


def infinite_presentations(binary, work):
    """The Delay example in RedexSupport has no finite enumeration of representatives."""
    from guest_derivations import compile_source, execute

    source = work / "Delay.module"
    source.write_text('''Module Delay {
      Theory Main() {
        Types { Term; }
        Operations {
          Zero () : Term; Done () : Term; Other () : Term;
          Delay (p : Term) : Term;
        }
        Equations {
          DelayZero . |- "Delay"("Zero"()) = "Zero"();
        }
        Rewrites {
          Inside : if x ~> y then "Delay"(x) ~> "Delay"(y);
          Accept . | "Ready"() |- "Delay"("Zero"()) ~> "Done"();
          Absent . |- "Other"() ~> "Done"();
        }
      }
      theory Main()
    }''')
    program = compile_source(binary, source, work)
    extra = ('(result-sort "Contexts" "Term") '
             '(collection "Contexts" bag (rest (HashBag "Term")) (sort "Term") flatten)')
    for declaration in ("", extra):
        for table, verdict in (("", "unfinished"), ('(relation-table "Ready" (sorts))', "refused"),
                               ('(relation-table "Ready" (sorts) (tuple))', "proved")):
            code = "\n".join((program, declaration, table))
            term = '("Zero")'
            for _ in range(5):
                claim = f'(prove "Term" {term} ~> ("Done"))'
                lines = execute(binary, code, claim, 10000)
                assert lines[-1].startswith(f"(proof {verdict} "), (claim, table, lines)
                if verdict == "proved":
                    replay = execute(binary, code, claim[:-1] + " " + lines[0] + ")", 10000)
                    assert replay[-1].startswith("(proof checked "), replay
                term = f'("Delay" {term})'


def scoped_support(binary, work):
    """Rigid patterns can inspect a binder body. A beta redex can erase its argument."""
    from guest_derivations import compile_source, execute

    source = work / "Across.module"
    source.write_text('''Module Across {
      Theory Main() {
        Types { T; }
        Terms {
          Nu . ^a.p:[T -> T] |- "nu" p : T;
          Across . a:T, ^w.p:[T -> T] |- "across" a p : T;
          Hit . a:T |- "hit" a : T;
          Done . |- "done" : T;
        }
        Equations { Copy . p:T |- (Across p ^w.p) = p; }
        Rewrites { Fire . |- (Nu ^a.(Hit a)) ~> (Done); }
      }
      theory Main()
    }''')
    program = compile_source(binary, source, work)
    subject = '("Nu" (a. a))'
    goal = f'(prove "T" {subject} ~> ("Done"))'
    empty = f'(successors "T" {subject})'
    [refused] = execute(binary, program, goal, 5000)
    assert refused.startswith("(proof refused "), refused
    [none] = execute(binary, program, empty, 5000)
    assert none.startswith("(successors complete "), none
    for pattern, body in [('("Hit" a)', '("Hit" a)'), ('("Across" a (w. a))', 'a'),
                          ('(@apply (x. a) ("Hit" a))', 'a')]:
        code = program.replace('("Hit" a)', pattern)
        question = goal.replace('(a. a)', f'(a. {body})')
        proof, result = execute(binary, code, question, 5000)
        assert result.startswith("(proof proved "), result
        if pattern.startswith('("Across"'):
            assert '(reverse "Copy"' in proof and '(lam ^1)' in proof, proof
        [checked] = execute(binary, code, question[:-1] + " " + proof + ")", 5000)
        assert checked.startswith("(proof checked "), checked


def higher_order_argument(binary, work):
    """The same function can erase a constructor at one use and expose it at another."""
    from guest_derivations import execute

    code = '''(step one)
(native-binder lam)
(sort "T")
(result-sort "Zero" "T") (result-sort "Hidden" "T") (result-sort "Done" "T")
(result-sort "Box" "T") (result-sort "Call" "T") (result-sort "Out" "T")
(congruence "Box" 0 (Arrow (Arrow "T" "T") "T") (body "T"))
(congruence "Call" 0 "T") (congruence "Out" 0 "T")
(equation "Erase" (at "T" ("Box" (a. (@apply $f a))) = ("Call" (@apply $f (y. ("Zero"))))))
(equation "Reveal" (at "T" ("Box" (a. (@apply $f a))) = ("Out" (@apply $f (y. y)))))'''
    direct = code + '''
(rewrite "Use" (at "T" ("Out" ("Hidden")) ~> ("Done")))
(object-signature)'''
    question = '"T" ("Call" ("Zero")) ~> ("Done")'
    witness = '''(witness
      (symmetry ("Box" (a. (@apply a ("Hidden")))) (forward "Erase" (at) ("Call" ("Zero"))))
      (forward "Reveal" (at) ("Out" ("Hidden")))
      (rewrite "Use" (at) ("Done")))'''

    def read(proof):
        return execute(binary, direct, f"(read-proof {question} {proof})", 5000)[-1]

    assert read(witness).startswith("(proof checked ")
    changed = witness.replace('(@apply a ("Hidden"))', '(@apply a ("Zero"))')
    assert read(changed).startswith("(proof invalid-witness ")
    found, verdict = execute(binary, direct, f"(prove {question})", 5000)
    assert verdict.startswith("(proof proved "), verdict
    assert '(symmetry ' in found and read(found).startswith("(proof checked "), found

    # Only the caller mentions the argument. A different premise can
    # support the same conclusion without supporting this proof.
    wrapped = code + '''
(result-sort "Wrap" "T") (congruence "Wrap" 0 "T")
(rewrite "Lift" (at "T" ("Wrap" $x) ~> ("Done") (when (step "T" $x ("Done")))))
(object-signature)'''

    def ask(name, proof=None):
        goal = '"T" ("Wrap" ("Call" ("Zero"))) ~> ("Done")'
        query = f'(read-proof {goal} {proof})' if proof else f'(prove {goal})'
        if name:
            query = f'(under (premises (step "T" ("Out" ((Free "T") "{name}")) ("Done"))) {query})'
        path = write_goal(work, "caller-" + (name or "absent"), wrapped, query)
        return run(binary, "--lang", "tcalc", "--profile", "internal=equational,budget=40000", path).splitlines()

    old, state = ask("u")
    assert state.startswith("(conditional-proof proved ") and '(at 0)' in old, (state, old)
    assert ask("u", old)[-1].startswith("(conditional-proof checked ")
    new, state = ask("v")
    assert state.startswith("(conditional-proof proved ") and new != old, (state, new)
    assert ask("v", new)[-1].startswith("(conditional-proof checked ")
    assert ask("v", old)[-1].startswith("(conditional-proof invalid-witness ")
    assert ask(None, old)[-1].startswith("(proof invalid-witness ")
    assert ask(None)[-1].startswith("(proof unfinished ")


def inverse_proofs(binary):
    """An open equation cannot turn a direct proof from a different law into two proofs."""
    from guest_derivations import execute

    base = '''(step one)
(native-binder lam) (sort "T")
(result-sort "Zero" "T") (result-sort "Done" "T")
(result-sort "Box" "T") (result-sort "Call" "T") (result-sort "Out" "T")
(congruence "Box" 0 (Arrow "T" "T") (body "T"))
(congruence "Call" 0 "T") (congruence "Out" 0 "T")
(equation "Open" (at "T" ("Box" (a. (@apply $p a))) = ("Call" (@apply $p ("Zero")))))
(rewrite "Fire" (at "T" ("Out" ("Zero")) ~> ("Done")))
(relation-table "Ready" (sorts) (tuple))
(object-signature)'''
    # Two distinct declarations for the same endpoints still give two proofs.
    for names in (["Swap"], ["Swap", "Again"]):
        for guard in ("", ' (when (relation "Ready" (sorts)))'):
            laws = [f'(equation "{n}" (at "T" ("Call" $x) = ("Out" $x){guard}))' for n in names]
            code = "\n".join([base, *laws])
            *edges, state = execute(binary, code, '(derivations "T" ("Call" ("Zero")))', 30000)
            assert state.startswith("(derivations unfinished "), state
            assert len(edges) == len(names), edges
            for n in names:
                [edge] = [e for e in edges if f'(forward "{n}"' in e]
                assert "(symmetry " not in edge, edge
                [checked] = execute(binary, code, edge[6:-1], 5000)
                assert checked.startswith("(proof checked "), checked


def inverse_positions(binary):
    """A later occurrence may be the only one needed by a rewrite."""
    from guest_derivations import execute

    signature = '''(step one)
(native-binder lam) (sort "T")
(result-sort "Zero" "T") (result-sort "One" "T") (result-sort "Tag" "T")
(result-sort "Box" "T") (result-sort "Call" "T") (result-sort "Out" "T")
(result-sort "Done" "T") (result-sort "Pair" "T")
(congruence "Pair" 0 "T") (congruence "Pair" 1 "T")
(congruence "Box" 0 (Arrow "T" "T") (body "T"))
(congruence "Call" 0 "T") (congruence "Out" 0 "T")'''
    base = signature + '''
(equation "ZeroAt" (at "T" ("Box" (a. (@apply $p a))) = ("Call" (@apply $p ("Zero")))))'''
    call = '("Call" ("Zero"))'
    identity = '("Box" (a. a))'

    def trial(declarations, subject, redex, work):
        law = f'(rewrite "Use" (at "T" {redex} ~> ("Done")))'
        program = "\n".join([declarations, law, "(object-signature)"])
        claim = f'"T" {subject} ~> ("Done")'
        witness, state = execute(binary, program, f'(prove {claim})', work)
        assert state.startswith("(proof proved ") and "(symmetry " in witness, (state, witness)
        checked = execute(binary, program, f'(read-proof {claim} {witness})', work)[-1]
        assert checked.startswith("(proof checked "), checked
        return witness

    same = f'("Pair" {call} {call})'
    proof = trial(base, same, f'("Pair" {call} {identity})', 3000)
    assert '(forward "ZeroAt" (at 1)' in proof, proof

    laws = base + '''
(result-sort "Bag" "T") (collection "Bag" bag flatten (unit ("Zero")) (sort "T"))
(result-sort "Set" "T") (collection "Set" set flatten (unit ("Zero")) (sort "T"))
(result-sort "Vec" "T") (collection "Vec" vec flatten (unit ("Zero")) (sort "T"))
(context "Bag" each) (context "Set" each) (context "Vec" each)
(equation "OneAt" (at "T" ("Box" (a. (@apply $p a))) = ("Out" (@apply $p ("One")))))'''

    def mixed(item):
        return f'("Bag" ("Set" {call} ("Tag")) ("Vec" {item} ("Tag")))'

    marked = trial(laws, mixed(call), mixed('("Out" ("One"))'), 120000)
    assert '(forward "ZeroAt" (at 1 0)' in marked and '(forward "OneAt" (at 1 0)' in marked, marked

    # Here the unresolved application lies inside the equation's own
    # pattern. A closed redex can determine the complete preimage.
    wrapped = signature + '''
(equation "Wrapped"
  (at "T" ("Pair" ("Box" (a. (@apply $p a))) $y) = ("Pair" ("Call" (@apply $p ("Zero"))) $y)))'''
    trial(wrapped, f'("Pair" {call} ("Tag"))', f'("Pair" {identity} ("Tag"))', 5000)


def two_probes(binary, source, work):
    """The same authored example is checked by Validation.GSLT.Preimages."""
    from guest_derivations import compile_source, execute

    code = compile_source(binary, source / "examples/TwoProbes.module", work)
    start = '"T" ("Join" ("Zero") ("Zero"))'
    hint = ' (suggest ("Both" (x. ("Zero")) (y. y)) ("Both" (x. x) (y. y)))'
    for suffix in ("", hint):
        *edges, end = execute(binary, code, f"(derivations {start}{suffix})", 30000)
        assert end.startswith("(derivations unfinished "), end
        for target in ('("Done1")', '("Done2")'):
            assert any(f'~> {target} ' in e for e in edges), edges
        for edge in edges:
            assert '(symmetry ' in edge and '(forward "Eval0"' in edge, edge
            [checked] = execute(binary, code, edge[6:-1], 30000)
            assert checked.startswith("(proof checked "), checked
    for target in ('("Done1")', '("Done2")'):
        for op in ("~>", "~>*"):
            query = f'(prove {start} {op} {target})'
            proof, verdict = execute(binary, code, query, 30000)
            assert verdict.startswith("(proof proved "), verdict
            [checked] = execute(binary, code, query[:-1] + " " + proof + ")", 30000)
            assert checked.startswith("(proof checked "), checked


def recursive_support(binary, work):
    """Only the first step request on a captured input is justified by descent."""
    program = '''(step one)
(native-binder lam)
(result-sort "Zero" "T") (result-sort "Done" "T")
(result-sort "Other" "T") (result-sort "Delay" "T")
(congruence "Delay" 0 "T")
(equation "DelayZero" (at "T" ("Delay" ("Zero")) = ("Zero")))
(rewrite "Absent" (at "T" ("Other") ~> ("Done")))
(rewrite "Inside" (at "T" ("Delay" $x) ~> ("Delay" $y) (when (step (sorts "T" "T") $x $y))))'''
    goal = '(prove "T" ("Delay" ("Zero")) ~> ("Delay" ("Done")))'

    def trial(tag, code, request=goal, *, mode="presentation", result="proved", evidence=""):
        def ask(proof=None):
            suffix = "))" if request.startswith("(under ") else ")"
            line = request if proof is None else request[:-len(suffix)] + " " + proof + suffix
            path = write_goal(work, "child-" + tag, code, line)
            return run(binary, "--lang", "tcalc", "--profile", f"internal={mode},budget=7500", path).splitlines()

        *proof, status = ask()
        label = "conditional-proof" if request.startswith("(under ") else "proof"
        assert status.startswith(f"({label} {result} "), (tag, status)
        if result == "proved":
            [witness] = proof
            assert evidence and evidence in witness, (tag, witness)
            [checked] = ask(witness)
            assert checked.startswith(f"({label} checked "), (tag, checked)

    for mode in ("presentation", "equational"):
        trial(mode, program, mode=mode, result="refused")
    trial("local", program, goal.replace('("Zero")', '("Other")'), evidence='(step "T" ("Other")')
    trial("free", program.replace('$x) ~>', '$u) ~>'), evidence='(step "T" ("Other")')
    trial("erased", program.replace('$x) ~>', '(@apply (z. ("Zero")) $x)) ~>'),
          evidence='(step "T" ("Other")')
    trial("listed", program + '\n(presentations same (show "T" ("Zero") ("Other")))',
          mode="presented", evidence="(listed ")
    trial("assumed", program, f'(under (premises (step (sorts "T" "T") ("Zero") ("Done"))) {goal})',
          evidence="(hypothesis 1)")
    trial("empty-path", program.replace("(step (sorts", "(path (sorts"),
          goal.replace('("Done")', '("Zero")'), evidence="~>*")


def constructor_support(binary):
    """Check finite exclusions and cases in which an input can acquire a constructor."""
    from guest_derivations import execute

    base = """(step one)
(native-binder lam)
(result-sort "Z" "T") (result-sort "A" "T") (result-sort "B" "T")
(result-sort "Ghost" "T")
(result-sort "W" "T") (congruence "W" 0 "T")
(result-sort "C" "T") (context "C" each)
(collection "C" bag (rest (HashBag "T")) (sort "T") flatten (unit ("Z")))"""
    noise = '(equation "Alias" (at "T" ("W" ("Z")) = ("Z")))'
    ask = '(prove "T" ("A") ~> ("B"))'
    absent = '(relation-table "Check" (sorts "T"))'
    need = '(rewrite "Need" (at "T" ("A") ~> ("B") (when (relation "Check" (sorts "T") ("A")))))'

    def trial(declarations, result, question=ask, equation=noise):
        program = "\n".join((base, equation, declarations))
        reply = execute(binary, program, question, 5000)[-1]
        label = "conditional-proof" if question.startswith("(under ") else "proof"
        assert reply.startswith(f"({label} {result} "), (declarations, reply)

    # Inserting an empty component and converting it can grow forever.
    trial('(rewrite "R" (at "T" ("Ghost") ~> ("B")))', "refused")
    trial('(rewrite "R" (at "T" ("W" ("Z")) ~> ("B")))', "proved",
          '(prove "T" ("A") ~> ("C" ("A") ("B")))')
    trial(need + "\n" + absent, "refused")
    trial(need, "unfinished")
    trial(need + "\n" + absent, "proved",
          f'(under (premises (relation "Check" (sorts "T") ("A"))) {ask})')
    trial('(mode Check (in $v) (sorts "T")) (infer OK --- (Check ("A")))\n' + need + "\n" + absent, "proved")
    trial(absent + """
(rewrite "Vacuous" (at "T" ("C" ("A") (@rest $r)) ~> ("B")
 (when (each (HashBag "T") $r (x. (relation "Check" (sorts "T") x))))))""", "proved")
    trial('(rewrite "Beta" (at "T" (@apply (x. ("A")) ("Ghost")) ~> ("B")))', "proved")
    trial('(rewrite "Use" (at "T" ("W" ("Ghost")) ~> ("B")))', "proved",
          equation='(equation "Erase" (at "T" ("W" $x) = ("A")))')
    trial('(rewrite "Missing" (at "T" ("Ghost") ~> ("B")))', "proved",
          '(prove "T" ("A") ~>* ("A"))')


def binder_member_addresses(binary):
    """Rigid patterns consume one member. Nested patterns share the choice word."""
    from guest_derivations import display, execute, forms

    def check(sort, signature, pattern, result, subject, expected):
        program = f"""(step one)
(native-binder lam)
(result-sort "Zero" {sort}) (result-sort "Go" {sort})
(result-sort "A" {sort}) (result-sort "B" {sort})
(result-sort "Done" {sort}) (result-sort "Bag" {sort})
(congruence "Bag" each {sort})
(collection "Bag" bag (rest (HashBag {sort})) (sort {sort}) flatten (unit ("Zero")))
{signature}
(rewrite "Hit" (at {sort} {pattern} ~> {result}))"""
        *edges, status = execute(binary, program, f"(derivations {sort} {subject})", 10000)
        assert status.startswith("(derivations complete "), status
        assert len(edges) == len(expected), edges
        for line in edges:
            ((_, claim),) = forms(line)
            address = display(claim[-1][1][2])
            bad = expected.pop(address)
            for at, verdict in ((address, "checked"), (bad, "invalid-witness")):
                proof = display(claim).replace(address, at)
                reply = execute(binary, program, f"(read-proof {proof})", 10000)[-1]
                assert reply.startswith(f"(proof {verdict} "), (proof, reply)
        assert not expected, expected

    frame = '(context "Bag" each)'
    check('(Arrow "T" "T")', frame, '("Bag" (x. x) ("Go") (@rest $r))',
          '("Bag" ("Done") (@rest $r))', '("Bag" (y. y) ("Go") ("B"))',
          {"(at (choose 2 1))": "(at (choose 0 0 1 1))",
           "(at (cut 1 2) (choose 1))": "(at (cut 1 2) (choose 0 1))"})

    wrap = """(result-sort "Wrap" "T") (congruence "Wrap" 0 (Arrow "T" "T") (body "T"))
(congruence "Done" 0 "T")"""
    check('"T"', wrap, '("Wrap" (x. ("Bag" x ("Go"))))',
          '("Wrap" (x. ("Done" x)))', '("Wrap" (z. ("Bag" z ("Go"))))',
          {"(at (choose 1))": "(at (choose 0 1))"})

    # A variable applied to a bound index can capture any subbag of A and B.
    check('"T"', wrap, '("Wrap" (x. ("Bag" (@apply $p x) ("Go") (@rest $r))))',
          '("Wrap" (x. ("Done" (@apply $p x))))', '("Wrap" (z. ("Bag" ("B") ("Go") ("A"))))',
          {f"(at (choose {ds}))": f"(at (choose {ds} 0))"
           for ds in ("0 0 0 2", "0 1 0 1", "1 0 0 1", "1 1 0")})

    box = frame + ' (result-sort "Box" "T") (congruence "Box" 0 "T")'
    check('"T"', box, '("Bag" ("Box" ("Bag" ("A") ("B"))) ("Go") (@rest $r))',
          '("Bag" ("Done") (@rest $r))', '("Bag" ("Box" ("Bag" ("A") ("B"))) ("Go") ("B"))',
          {"(at (choose 1 1 0))": "(at (choose 1 1))",
           "(at (cut 1 2) (choose 0 0))": "(at (cut 1 2) (choose 0))"})


def singleton_under_binders(binary):
    """Collapsed collections use the domain of the selected binder."""
    from guest_derivations import display, execute, forms

    prelude = """(step one)
(native-binder lam)
(sort "T")
(result-sort "A" "T")
(result-sort "UV" "T")
(result-sort "US" "T")
(result-sort "Vec" "T")
(result-sort "Set" "T")
(result-sort "Wrap" "T")
(result-sort "Out" "T")
(congruence "Wrap" 0 (Arrow "T" "T") (body "T"))
(congruence "Out" 0 (Arrow "T" "T") (body "T"))
(congruence "Out" 1 (Arrow "T" "T") (body "T"))
(congruence "Out" 2 (Arrow "T" "T") (body "T"))
(collection "Vec" vec flatten (unit ("UV")) (sort "T"))
(collection "Set" set flatten (unit ("US")) (sort "T"))
"""
    def verify(program, subject, choices):
        *edges, status = execute(binary, program, f'(derivations "T" {subject})', 10000)
        assert status.startswith("(derivations complete "), status
        assert len(edges) == len(choices), edges
        for line in edges:
            ((_, claim),) = forms(line)
            at = display(claim[-1][1][2])
            choices.remove(at)
            for place, expected in ((at, "checked"), (at[:-2] + " 0))", "invalid-witness")):
                proof = display(claim).replace(at, place)
                result = execute(binary, program, f"(check-proof {proof})", 10000)[-1]
                assert result.startswith(f"(proof {expected} "), (proof, result)

    only = prelude + """(rewrite "Only" (at "T" ("Wrap" (x. ("Set" x (@apply $gs x))))
                                       ~> ("Wrap" (x. (@apply $gs x)))))
(object-signature)"""
    verify(only, '("Wrap" (z. z))', {"(at (choose 0))", "(at (choose 1 1))"})
    nested = prelude + """(rewrite "Split"
  (at "T" ("Wrap" (x. ("Vec" (@apply $p x) ("Set" x (@apply $gs x)) (@apply $q x))))
      ~> ("Out" (x. (@apply $p x)) (x. (@apply $gs x)) (x. (@apply $q x)))))
(object-signature)"""
    verify(nested, '("Wrap" (z. ("Vec" z ("Set" z ("A")))))',
           {f"(at (choose {xs}))" for xs in ("0 1 0", "0 1 1 1", "1 2 1", "1 3 1 1")})

    # A bound function is rigid. Infer the singleton's type after all
    # arguments in the spine, including a spine split across applications.
    for arity in (1, 2, 3):
        domain = '(Arrow "T" ' * arity + '"T"' + ')' * arity
        for curried in ((False, True) if arity > 1 else (False,)):
            app = '(@apply x' + ' ("A")' * arity + ')'
            if curried:
                app = "x"
                for _ in range(arity):
                    app = f'(@apply {app} ("A"))'
            applied = nested.replace('(Arrow "T" "T")', f'(Arrow {domain} "T")')
            applied = applied.replace('("Set" x ', f'("Set" {app} ')
            source = f'("Wrap" (x. ("Vec" {app} ("Set" {app} ("A")))))'
            verify(applied, source,
                   {f"(at (choose {xs}))" for xs in ("0 1 1 1", "0 1 1 2 1", "1 1 0 1 1", "1 1 0 2 1 1")})

    # The proof wrapper must use the same validated table as direct replay.
    for digit, expected in ((0, "checked"), (2, "invalid-witness")):
        witness = (f'(shared (terms "US" (app "@tuple" 1) (lam 2) "Wrap" (app "@tuple" 4 3) "Only" {digit} '
                   '(app "choose" 7) (app "at" 8) (app "rewrite" 6 9 5) (app "witness" 10)) 11)')
        claim = f'(prove "T" ("Wrap" (lam ^0)) ~> ("Wrap" (lam ("US"))) {witness})'
        for question in (claim, f"(check-proof {claim})", f"(read-proof {claim} (citations occurrences))"):
            result = execute(binary, only, question, 10000)[-1]
            assert result.startswith(f"(proof {expected} "), (question, result)


def retained_member_addresses(binary, work):
    """Two parallel rules at one member give two proofs for each disposition."""
    program = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "C" "T")
(result-sort "X" "T")
(collection "C" set (rest (HashSet "T")) (sort "T") flatten)
(context "C" each)"""
    source = '("C" ("A") ("B"))'
    retained = '("C" ("A") ("B") ("X"))'
    for index, (member, other) in enumerate((("A", "B"), ("B", "A"))):
        rules = ("First", "Second")
        declarations = program + "".join(
            f'\n(rewrite "{rule}" (at "T" ("{member}") ~> ("X")))' for rule in rules)
        key = f"member-address-{index}"
        path = write_goal(work, key, declarations, f'(derivations "T" {source})')
        *edges, status = run(binary, "--lang", "tcalc", path).splitlines()
        assert status.startswith("(derivations complete "), status
        for port, target in ((str(index), f'("C" ("{other}") ("X"))'), (f"(keep {index})", retained)):
            goal = f'(prove "T" {source} ~> {target})'
            for rule in rules:
                proof = f'(witness (rewrite "{rule}" (at {port}) {target}))'
                edge = f'(edge {goal[:-1]} {proof}))'
                assert edge in edges, (key, edge, edges)
                edges.remove(edge)
            proof = f'(witness (rewrite "First" (at (cut {port})) {target}))'
            path = write_goal(work, key + ("-keep" if target == retained else "-consume"),
                              declarations, goal, proof)
            verdict = run(binary, "--lang", "tcalc", path)
            assert verdict.startswith("(proof invalid-witness "), (key, verdict)
        assert not edges, (key, edges)


def nested_carriers(binary, work):
    """A second constructor may erase its singleton or share the outer unit."""
    for kind, carrier in (("vec", "Vec"), ("bag", "HashBag"), ("set", "HashSet")):
        program = f"""(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "E" "T")
(result-sort "K" "T")
(result-sort "X" "T")
(result-sort "C" "T")
(collection "C" {kind} (rest ({carrier} "T")) (sort "T") flatten (unit ("E")))
(context "C" each)
(result-sort "D" "T")
"""
        inner = '(collection "D" bag (rest (HashBag "T")) (sort "T")'
        start = '("C" ("A") ("B") ("K"))'
        result = '("C" ("X") ("K"))'
        cases = (
            ("cut", '("D" ("C" ("A") ("B")))', result),
            ("root", '("C" ("D" ("C" ("A") ("B"))) ("K"))', '("X")'),
            ("unit", '("C" ("D") ("A") ("B"))', result),
        )
        for name, pattern, target in cases:
            key = f"nested-{kind}-{name}"
            law = ' (unit ("E"))' if name == "unit" else " flatten"
            rule = f'\n(rewrite "Pick" (at "T" {pattern} ~> ("X")))'
            declarations = program + inner + law + ")" + rule
            goal = f'(prove "T" {start} ~> {target})'
            path = write_goal(work, key, declarations, goal)
            lines = run(binary, "--lang", "tcalc", "--profile", "budget=250000", path).splitlines()
            assert len(lines) == 2 and lines[-1].startswith("(proof proved "), (key, lines)
            cut = "(at (segment 0 2))" if kind == "vec" else "(at (cut 0 1))"
            place = "(at)" if name == "root" else cut
            assert place in lines[0], (key, lines)
            rigid = program + inner + ")" + rule
            for tag, text, expect in (("replay", declarations, "checked"), ("rigid", rigid, "invalid-witness")):
                path = write_goal(work, f"{key}-{tag}", text, goal, lines[0])
                status = run(binary, "--lang", "tcalc", "--profile", "budget=250000", path)
                assert status.startswith(f"(proof {expect} "), (key, tag, status)

        if kind == "bag":
            # The inner D can take the shared unit, one element, or the
            # two remaining elements. Single selections keep their own
            # addresses when the other choices become available.
            rule = '(rewrite "Pick" (at "T" ("C" ("D" $x) ("B")) ~> ("X")))'
            declarations = program + inner + ' flatten (unit ("E")))\n' + rule
            path = write_goal(work, "nested-group", declarations, f'(derivations "T" {start})')
            *proofs, status = run(binary, "--lang", "tcalc", path).splitlines()
            assert status.startswith("(derivations complete ") and len(proofs) == 4, (proofs, status)
            assert any("(cut 1 2) (choose 1 1)" in p for p in proofs), proofs
            assert any("(cut 0 1) (choose 0 1)" in p for p in proofs), proofs
            targets = set()
            for i, row in enumerate(proofs):
                assert row.startswith("(edge ") and row.endswith(")"), row
                claim = row[len("(edge "):-1]
                targets.add(claim.split(" ~> ")[1].split(" (witness ")[0])
                path = write_goal(work, f"nested-group-{i}", declarations, f"(check-proof {claim})")
                assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
            assert targets == {'("X")', '("C" ("A") ("X"))', '("C" ("K") ("X"))',
                               '("C" ("A") ("K") ("X"))'}, targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    late_firings(binary, work)
    collection_fillings(binary, work)
    scoped_fillings(binary, work)
    conditional_cancellation(binary, work)
    applied_premises(binary, work)
    hidden_frames(binary)
    constructor_support(binary)
    infinite_presentations(binary, work)
    scoped_support(binary, work)
    higher_order_argument(binary, work)
    inverse_proofs(binary)
    inverse_positions(binary)
    if options.gslt_source:
        two_probes(binary, options.gslt_source, work)
    recursive_support(binary, work)
    binder_member_addresses(binary)
    singleton_under_binders(binary)
    retained_member_addresses(binary, work)
    nested_carriers(binary, work)
    lib = Path(__file__).resolve().parents[2] / "lib"
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    driver = work / "lower-goals.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    extension = work / "pi-equation-extension.tcalc"
    growth = Path(__file__).with_name("carrier_growth.module").resolve(strict=True)
    original = next(goal for goal in GOALS if goal.name == "extrusion")
    extended = Goal("extended", original.module, original.relation, original.source,
                    original.target, original.equations + 1, original.labels)
    commands = [lower_goal(goal, modules, paths[goal.name]) for goal in GOALS]
    commands.append(lower_goal(extended, modules, extension, module_path=growth, theory="PiEquations"))
    wrong_scope = work / "BinderSorts.module"
    wrong_scope.write_text("""Module BinderSorts {
  Theory BinderSorts() {
    Types { A; B; Term; }
    Terms {
      KeepA . ^p:[A -> Term] |- "a" p : Term;
      KeepB . ^p:[B -> Term] |- "b" p : Term;
    }
    Equations {
      Wrong . P:Term |- "KeepA"(^x.P) = "KeepB"(^x.P);
    }
  }
  theory BinderSorts()
}
""")
    commands.append(f'!(gslt:compile-transform {json.dumps(str(wrong_scope))} "" LNil)')
    driver.write_text("\n".join(imports + commands) + "\n")
    observed = run(binary, driver).splitlines()
    assert [line for line in observed if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in (*GOALS, extended)
    ], observed
    assert observed[-1] == (
        '(gslt:refused "an equation binder argument has the wrong sort" ("Wrong" ("P" right (LCons 0 (LCons 0 LNil)))))'
    ), observed[-1]
    witnesses = {}
    for goal in GOALS:
        program = paths[goal.name].read_text().splitlines()
        assert sum(line.startswith("(equation ") for line in program) == goal.equations
        result = run(binary, "--lang", "tcalc", "--profile", "budget=1000000", paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert result[0].count("(rewrite ") == int(goal.relation == "~>"), result
        assert all(f'"{label}" (at' in result[0] for label in goal.labels), result
        declarations, statement = "\n".join(program[:-1]), program[-1]
        path = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert run(binary, "--lang", "tcalc", path).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    original_pi, original_goal, original_witness = witnesses["extrusion"]
    added_pi, added_goal = extension.read_text().rstrip().rsplit("\n", 1)
    assert original_goal == added_goal and set(original_pi.splitlines()).issubset(added_pi.splitlines())
    path = write_goal(work, "extended-replay", added_pi, added_goal, original_witness)
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
    path = write_goal(work, "wrong-sort-law", added_pi, added_goal,
                      original_witness.replace('"ScopeExtrusion"', '"Notes"', 1))
    assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")

    pi, statement, witness = witnesses["exchange"]
    for name, goal, altered in (
        ("wrong-place", statement, witness.replace("(at 0)", "(at)", 1)),
        ("wrong-binding", statement, witness.replace("^0 ^1", "^0 ^0", 1)),
        ("missing-rewrite", statement.replace(" = ", " ~> ", 1), witness),
    ):
        path = write_goal(work, name, pi, goal, altered)
        assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness "), name

    source = '("PiNu" (lam ("PiPar" ("PiInp" ((Free "Name") "a") (lam ("PiOut" ^0 ^1))) '
    source += '("PiOut" ^0 ((Free "Name") "b")))))'
    target = '("PiPar" ("PiNu" (lam ("PiInp" ((Free "Name") "a") (lam ("PiOut" ^0 ^1))))) '
    target += '("PiOut" ((Free "Name") "y") ((Free "Name") "b")))'
    path = write_goal(work, "escaped-name", pi, f'(prove "Proc" {source} = {target})',
                      f'(witness (reverse "ScopeExtrusion" (at) {target}))')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof invalid-witness ")

    ill_formed = '("PiRep" ((Free "Name") "a"))'
    path = write_goal(work, "ill-formed", pi, f'(prove "Proc" {ill_formed} = {ill_formed})')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof refused ")

    path = write_goal(work, "lambda", '(native-binder lam)\n(result-sort A Value)\n(result-sort B Value)\n'
                      '(equation Swap (at Value (A) = (B)))', '(prove (Arrow Value Value) (x. (A)) = (y. (B)))')
    result = run(binary, "--lang", "tcalc", path).splitlines()
    assert len(result) == 2 and result[-1].startswith("(proof proved ") and '"Swap" (at 0)' in result[0], result

    # Ordinary outcome search and a request for a proof start from the
    # same typed operand, including a redex above the outer constructor.
    machine = """(step one)
(native-binder lam)
(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "F" "T")
(result-sort "V" "U")
(congruence "F" 0 "T")
(rewrite "Next" (at "T" ("A") ~> ("B")))
(context "F" 0)
"""
    for i, (start, answer) in enumerate((
        ('(@apply (x. x) ("A"))', '("B")'),
        ('(@apply (x. ("F" x)) ("A"))', '("F" ("B"))'),
        ('("F" (@apply (x. x) ("A")))', '("F" ("B"))'),
        ('(@apply (x. ("A")) ("F" ("V")))', None),
    )):
        path = write_goal(work, f"initial-application-{i}", machine, start)
        lines = run(binary, "--lang", "tcalc", path).splitlines()
        values = [line for line in lines if line.startswith("(outcome ")]
        assert values == ([] if answer is None else [f"(outcome {answer})"]), lines
        assert ("(finished true)" in lines[-1]) == (answer is not None), lines

    generative = ('(result-sort Z Value)\n(result-sort Box Value)\n(result-sort Wrap Value)\n'
                  '(congruence Box 0 Value)\n(congruence Wrap 0 Value)\n'
                  '(equation Add (at Value (Z) = (Wrap $extra)))')
    statement = '(prove Value (Box (Z)) = (Box (Wrap (Wrap (Z)))))'
    path = write_goal(work, "generative", generative, statement)
    result = run(binary, "--lang", "tcalc", path).splitlines()
    assert result[-1].startswith("(proof proved ") and '(forward "Add" (at 0)' in result[0], result

    # The target can supply the extra parameter directly. Hide it under
    # a different head to exercise the search from the opposite side.
    hidden = generative + ('\n(result-sort Hide Value)\n'
                           '(equation Reveal (at Value (Hide) = (Wrap (Wrap (Z)))))')
    indirect = '(prove Value (Box (Z)) = (Box (Hide)))'
    path = write_goal(work, "hidden", hidden, indirect)
    back = run(binary, "--lang", "tcalc", path).splitlines()
    assert back[-1].startswith("(proof proved ") and "(symmetry " in back[0], back
    path = write_goal(work, "hidden-replay", hidden, indirect, back[0])
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
    no_step = write_goal(work, "step-free-proof", generative, '(prove Value (Z) ~> (Wrap (Z)))')
    assert run(binary, "--lang", "tcalc", "--profile", "budget=100", no_step).startswith('(proof refused ')
    no_successors = write_goal(work, "step-free-successors", generative, '(successors Value (Z))')
    assert run(binary, "--lang", "tcalc", "--profile", "budget=100", no_successors).startswith('(successors complete ')
    directed = generative + '\n(rewrite Grow (at Value (Z) ~> (Wrap (Z))))'
    one_step = write_goal(work, "with-directed-rule", directed, '(prove Value (Z) ~> (Wrap (Z)))')
    step_result = run(binary, "--lang", "tcalc", one_step).splitlines()
    assert '(rewrite "Grow" (at)' in step_result[0] and step_result[-1].startswith('(proof proved '), step_result
    path = write_goal(work, "generative-proved", generative, statement, result[0])
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")
    path = write_goal(work, "generative-replay", generative, statement,
                      '(witness (forward "Add" (at 0) (Box (Wrap (Wrap (Z))))))')
    assert run(binary, "--lang", "tcalc", path).startswith("(proof checked ")

    aliases, _, _ = witnesses["alias"]
    path = write_goal(work, "alias-outcomes", aliases, '("A")')
    output = run(binary, "--lang", "tcalc", path).splitlines()
    assert '(outcome ("C"))' in output and "(finished true) (cycle false)" in output[-1], output
    equations_only = "\n".join(line for line in aliases.splitlines() if not line.startswith("(rewrite "))
    path = write_goal(work, "alias-class", equations_only, '("B")')
    output = run(binary, "--lang", "tcalc", path).splitlines()
    assert '(outcome ("A"))' in output and "(finished true) (cycle false)" in output[-1], output

    open_class = '''(result-sort A T)
(result-sort B T)
(result-sort Wrap T)
(congruence Wrap 0 T)
(context Wrap 0)
(equation Grow (at T (A) = (Wrap (A))))
(rewrite Fire (at T (A) ~> (B)))
'''
    path = write_goal(work, "witnessed-open-class", open_class, "(successors T (A))")
    output = run(binary, "--lang", "tcalc", "--profile", "budget=300", path).splitlines()
    assert output[-1].startswith("(successors unfinished "), output
    assert any(line.startswith("(successor (B) ") for line in output[:-1]), output
    for i, line in enumerate(output[:-1]):
        value, sep, witness = line.removeprefix("(successor ").removesuffix(")").partition(" (witness ")
        assert sep, line
        replay = write_goal(work, f"open-class-{i}-replay", open_class, f"(prove T (A) ~> {value})", "(witness " + witness)
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")

    assert run(binary, "--lang", "tcalc", "--profile", "budget=3000", paths["ambient"]).startswith("(proof unfinished ")
    print("Authored equation search, replay, formation, freshness and unfinished-search controls passed.")


if __name__ == "__main__":
    main()
