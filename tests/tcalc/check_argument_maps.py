#!/usr/bin/env python3
"""Replay interpretation of step observations and typed judgment arguments."""

import argparse
import json
from pathlib import Path
import re

from check_contextual_gslt import run
from check_sort_formers import check_formers

HERE = Path(__file__).resolve().parent


def driver(binary, work, source=HERE / "argument_maps.module"):
    work.mkdir(parents=True, exist_ok=True)
    file = json.dumps(str(source))
    prelude = f'''!(import! &self {json.dumps(str(HERE.parents[1] / "lib/tcalc_gslt_ind.metta"))})
(= (am:theory $name) ({file} $name))
(= (am:stage $name) (stage {file} $name))
''' + r'''
(= (am:identity) (interpret (sorts) (operators) (judgments)))
(= (am:left) (interpret (sorts) (operators ("Wrap" "\"Fork\"(x,\"A\")")) (judgments)))
(= (am:right) (interpret (sorts) (operators ("Wrap" "\"Fork\"(\"A\",x)")) (judgments)))
(= (am:eta) (interpret (sorts) (operators ("Box" "\"Box\"(^z.?f[z])")) (judgments)))
(= (am:copy) (interpret (sorts) (operators ("Wrap" "\"Fork\"(x,x)")) (judgments)))
(= (am:ordinary) (interpret (sorts) (operators)
    (judgments ("pair" "put") ("saved" "got") ("local" "branch"))))
(= (am:image $first $second)
   (interpret (sorts) (operators)
     (judgments ("pair" "put" (ports $first $second))
                ("saved" "got" (ports "port1" "port0"))
                ("local" "branch" (ports "port1" "port0")))))
(= (am:swap) (am:image "port1" "\"Wrap\"(port0)"))
(= (am:scope $body) (interpret (sorts) (operators)
    (judgments ("hold" "bind" (ports $body))
               ("inside" "has" (ports "port0" $body)))))
(= (am:opened) (am:scope "\"Box\"(^a.\"Fork\"(a,port0))"))
(= (am:renamed) (am:scope "\"Box\"(^r.\"Fork\"(r,port0))"))
(= (am:captured) (am:scope "\"Box\"(^a.\"Fork\"(a,a))"))
(= (am:map $mode $from $to $image)
   (gslt:check-transform-map-in $mode (am:theory $from) (am:theory $to) LNil $image "budget=16000"))
(= (am:status $mode $from $to $image)
   (case (am:map $mode $from $to $image)
     (((TheoryMapWitnesses (MapSource $_ $_ $_ $_ (ComputationImages $_ $_ $_ $_ (RewriteImages $checked $_))) $_ $_ $_)
       (checked $checked))
      ($bad $bad))))
(= (am:single $stage) (diagram (stages $stage) (arrows) (cone $stage (routes (word)))))
(= (am:diagram $from $to $image)
   (along (am:single (am:stage $from)) (legs (via (to (am:stage $to) $image))) (am:single (am:stage $to))))
(= (am:ask $name $claim) (at (am:stage $name) $claim))
(= (am:ports $left $right) (am:diagram "Questions" "Answers"
    (interpret (sorts) (operators) (judgments ("joint" "result" (ports $left $right))))))
(= (am:permute) (am:ports "port1" "port0"))
(= (am:undo) (am:diagram "Answers" "Questions"
    (interpret (sorts) (operators) (judgments ("result" "joint" (ports "port1" "port0"))))))
(= (am:index $item)
   (interpret (sorts) (operators)
      (judgments ("mark" "view" (ports "\"Succ\"(port0)" $item)))))
(= (am:next) (am:index "\"Tag\"(\"Succ\"(port0))"))
(= (am:wrong) (am:index "port1"))
'''

    def evaluate(label, *commands):
        script = work / f"{label}.metta"
        script.write_text(prelude + "\n".join(f"!{cmd.strip()}" for cmd in commands) + "\n")
        lines = run(binary, script).splitlines()
        assert lines[0] == "true" and len(lines) == len(commands) + 1, (label, lines[:7])
        return lines[1:]

    return evaluate


def classes(binary, work, evaluate):
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort F T)
(congruence F 0 T)
(rewrite Left (at T (F $x) ~> (B)))
(rewrite Right (at T (F $y) ~> (B)))
(rewrite Twice (at T (A) ~> (B) (when (step T (F (A)) (B)) (step T (F (A)) (B)))))
(rewrite Forward (at T (A) ~> (B) (when (step T (F (A)) (B)) (step T (F (B)) (B)))))
(rewrite Backward (at T (A) ~> (B) (when (step T (F (B)) (B)) (step T (F (A)) (B)))))
"""
    [read] = evaluate("rule-classes", f'(tcalc:rule-classes {json.dumps(rules)})')
    assert read == '(RuleClasses (("Left" 0) ("Right" 0) ("Twice" 2) ("Forward" 3) ("Backward" 4)))', read

    # Only actual receiver labels can be chosen. Two distinct labels
    # covering different readings cannot stand in for one declaration.
    candidates = """(rewrite ImageL (at T (F $z) ~> (B)))
(rewrite ImageBoth (at T (F $z) ~> (B))
  (at T (A) ~> (B) (when (step T (F (A)) (B)) (step T (F (B)) (B)))))
(rewrite ImageOnly (at T (B) ~> (A)))
"""
    receiver = """(rewrite Whole (at T (F $z) ~> (B))
  (at T (A) ~> (B) (when (step T (F (A)) (B)) (step T (F (B)) (B)))))
"""
    def select(text, name, key):
        return f'(classes:select (classes:index "Image" {json.dumps(text)}) "{name}" "{key}")'

    table = rules + candidates
    selected = evaluate(
        "select-rule-class",
        select(table, "Right", "ImageL"),
        select(table, "Missing", "ImageL"),
        select(table, "ImageOnly", "ImageOnly"),
        select(table, "Right", "Absent"),
        select(table, "Left", "ImageBoth"),
        select(rules + receiver + candidates, "Left", "ImageBoth"),
    )
    assert selected == ['(some "Right")', '(some "Left")', 'none', 'none', 'none', '(some "Whole")'], selected

    def answers(tag, start):
        program = work / f"{tag}.tcalc"
        program.write_text(rules + f"(derivations T {start})\n")
        *results, status = run(binary, "--lang", "tcalc", program).splitlines()
        assert status.startswith("(derivations complete "), status
        return [re.findall(r'\(rewrite "([^"]+)"', proof) for proof in results]

    labels = {"Left", "Right"}
    direct = answers("direct", "(F (A))")
    assert len(direct) == 2 and {p[0] for p in direct} == labels, direct
    repeated = answers("repeated", "(A)")
    assert len(repeated) == 12, repeated
    assert {tuple(p) for p in repeated} == {
        (rule, left, right) for rule in ("Twice", "Forward", "Backward")
        for left in labels for right in labels
    }, repeated
    print("Alpha-equivalent declarations retain both origins and all ordered proof choices.")


def application_images(binary, work):
    """Expanding an identity cannot alter a frame or a computed root."""
    source = work / "IdentityImages.module"
    source.write_text("""Module IdentityImages {
  Theory Base() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      U . x:T |- "u" x : T;
      P . x:T, y:T |- "p" x y : T;
    }
  }
  Theory Below() {
    Base()
    Rewrites { Lower : if p ~> q then "U"(p) ~> "U"(q); }
  }
  Theory Left() {
    Base()
    Rewrites { Left : if p ~> q then "P"(p,z) ~> "P"(q,z); }
  }
  Theory Calls() {
    Base()
    Judgments { ok(T); }
    Inferences { Yes . |- ok((A)); }
    Equations { Swap . x:T, y:T |- (P x y) = (P y x); }
    Rewrites { Use . x:T | ok(x) |- (U x) ~> (A); }
  }
  Theory Rows() {
    Base()
    Terms { Row . xs:Vec(T) |- "[" xs sep(",") "]" : T ![bare]; }
    Rewrites { Change . r:Vec(T) |- ["A"(), ...r] ~> ["B"(), ...r]; }
  }
  theory Calls()
}
""")
    evaluate = driver(binary, work, source)

    def send(src, dst, head, template):
        image = f'(interpret (sorts) (operators ("{head}" {json.dumps(template)})) (judgments))'
        return f'(am:status steps "{src}" "{dst}" {image})'

    simple, wrapped, misplaced, ordinary, applied = evaluate(
        "applications",
        send("Below", "Left", "U", '"P"(x, "B"())'),
        send("Below", "Left", "U", '["P"(x, "B"())/#0]#0'),
        send("Below", "Left", "U", '["P"("B"(), x)/#0]#0'),
        send("Calls", "Calls", "P", '"P"(x, y)'),
        send("Calls", "Calls", "P", '(subst ^z.z "P"(x, y))'),
    )
    assert simple == wrapped == ordinary == applied == "(checked steps)", (simple, wrapped, ordinary, applied)
    assert misplaced == '(TransportPending context-image "Lower")', misplaced

    # A variable-length remainder stays in the pattern while a
    # substitution computes the head or a specific member.
    member, carrier, changed = evaluate(
        "remainder",
        send("Rows", "Rows", "A", '(subst ^z.z "A"())'),
        send("Rows", "Rows", "Row", '(subst ^z.z "Row"(xs))'),
        send("Rows", "Rows", "A", '(subst ^z.z "B"())'),
    )
    assert member == carrier == "(checked steps)", (member, carrier)
    assert changed.startswith("(TransportPending ") or changed.startswith("(gslt:invalid "), changed


def declarations(evaluate):
    yes = "(checked steps)"
    strict, requested, long, written, unused = evaluate(
        "compute",
        '(am:status steps "Immediate" "Immediate" (am:identity))',
        '(am:status paths "Immediate" "Immediate" (am:identity))',
        '(am:status paths "Immediate" "Later" (am:identity))',
        '(am:status steps "Immediate" "Written" (am:identity))',
        '(am:status steps "Immediate" "Immediate" (am:copy))',
    )
    assert strict == requested == unused == yes
    assert long.startswith('(gslt:invalid "the target cannot derive one step'), long
    assert written.startswith('(gslt:invalid "a judgment image needs its declared computation'), written
    rejected, left, misplaced, reverse, right, eta, missing, derived = evaluate(
        "frames",
        '(am:status steps "Below" "Immediate" (am:identity))',
        '(am:status steps "Below" "LeftPlace" (am:left))',
        '(am:status steps "Below" "RightPlace" (am:left))',
        '(am:status steps "Below" "LeftPlace" (am:right))',
        '(am:status steps "Below" "RightPlace" (am:right))',
        '(am:status steps "Framed" "Framed" (am:eta))',
        '(am:status steps "Framed" "Below" (am:identity))',
        '(am:status steps "Below" "Derived" (am:identity))',
    )
    assert rejected == misplaced == reverse == '(TransportPending context-image "Lower")'
    assert missing == '(TransportPending context-image "Open")', missing
    assert left == right == eta == derived == yes, (left, right, eta, derived)
    [closed] = evaluate("no-frame", """
(let (Ok (StageProgram $_ $_ $program)) (gslt:compile-probe-stage (am:stage "Immediate") LNil)
   (gslt:run-stage-goal $program (derive (under ("Box" (lam ("A"))) ("Box" (lam ("B"))))) "budget=20000"))
""")
    assert closed == "((queried under refused))", closed
    print("An observer keeps its exact grade. Each step position needs a frame or a derived rule.")


def arguments(evaluate):
    rename, swapped, ill, binder, captured, short, lost = evaluate(
        "ports",
        '(am:status steps "Source" "Target" (am:ordinary))',
        '(am:status steps "Source" "Target" (am:swap))',
        '(am:status steps "Source" "Target" (am:image "port0" "port1"))',
        '(am:status steps "BinderSource" "BinderTarget" (am:opened))',
        '(am:status steps "BinderSource" "BinderTarget" (am:captured))',
        '(am:status steps "Questions" "Answers" '
        '(interpret (sorts) (operators) (judgments ("joint" "result" (ports "port0")))))',
        '(am:status steps "Source" "Target" (am:image "port1" "port2"))',
    )
    assert rename.startswith('(gslt:invalid "a judgment image needs'), rename
    assert swapped == binder == "(checked steps)", (swapped, binder)
    assert ill.startswith('(gslt:invalid "a judgment image has an ill-typed argument'), ill
    assert captured == '(gslt:invalid "the target cannot derive the image of the rule" "Hold")', captured
    assert short.startswith('(gslt:invalid "a judgment image needs one term per target'), short
    assert lost.startswith('(gslt:invalid '), lost

    index, wrong, fixed = evaluate(
        "indexed",
        '(am:status steps "Mark" "View" (am:next))',
        '(am:status steps "Mark" "View" (am:wrong))',
        '(am:status steps "Mark" "Mark" (am:identity))',
    )
    assert index == fixed == "(checked steps)", (index, fixed)
    assert wrong.startswith('(gslt:invalid "a judgment image has an ill-typed argument'), wrong

    exchanged, inverse, alpha = evaluate(
        "actions",
        '(gslt:compare-transform-maps (am:permute) (am:ports "port0" "port1") LNil 10000)',
        '(gslt:compare-transform-maps (then-map (am:permute) (am:undo)) (am:single (am:stage "Questions")) LNil 10000)',
        '(gslt:compare-transform-maps (am:diagram "BinderSource" "BinderTarget" (am:opened)) '
        '(am:diagram "BinderSource" "BinderTarget" (am:renamed)) LNil 18000)',
    )
    assert exchanged.startswith('(gslt:invalid "the maps have different actions'), exchanged
    assert inverse.startswith("(Ok (same-syntax-action ") and alpha.startswith("(Ok (same-syntax-action "), (inverse, alpha)
    print("Checked argument order, output dependencies, composition and binder renaming.")


def replay(evaluate, name, source, target, image, claim, change=None):
    question = f'(am:ask "{source}" {claim})'
    diagram = f'(am:diagram "{source}" "{target}" {image})'
    [proof] = evaluate(name + "-source", f'(gslt:derive-inference-image '
                       f'(am:single (am:stage "{source}")) {question} LNil (rounds 0 0 20000))')
    assert proof.startswith("(found "), (name, proof)
    [receipt] = evaluate(name + "-image", f'(gslt:transport-transform-image {diagram} {proof} LNil 22000)')
    assert receipt.startswith("(found "), (name, receipt)
    query = f'(gslt:check-transform-image-derivation {diagram} {question} '
    prefix, witness = receipt.rsplit("(derivation ", 1)
    commands = [query + receipt + " LNil 30000)"]
    if change:
        old, new = change
        assert old in witness
        other = prefix + "(derivation " + witness.replace(old, new, 1)
        commands.append(query + other + " LNil 30000)")
    checked, *controls = evaluate(name + "-replay", *commands)
    assert checked.startswith("(Ok "), checked
    if controls:
        assert controls[0].startswith("(gslt:invalid "), (name, controls[0])
    return checked, witness


def witnesses(evaluate):
    same, used = replay(evaluate, "identity", "Immediate", "Immediate", "(am:identity)", '(seen ("A") ("B"))')
    assert same == '(Ok (seen (arguments ("A")) (arguments ("B"))))' and '"Change" (at)' in used

    left, used = replay(evaluate, "left", "Below", "LeftPlace", "(am:left)",
                        '(seen ("Wrap" ("A")) ("Wrap" ("B")))', ("(at 0)", "(at 1)"))
    assert '("Fork" ("B") ("A"))' in left and '"Change" (at 0)' in used, used
    under, used = replay(evaluate, "body", "Framed", "Framed", "(am:eta)",
                         '(under ("Box" (lam ("A"))) ("Box" (lam ("B"))))')
    assert '("Box" (lam ("B")))' in under and '"Change" (at 0 0)' in used, used

    under, used = replay(evaluate, "scope", "OpenBody", "DerivedBody", "(am:identity)",
                         '(under ("Box" (lam ("Fork" ("A") ^0))) ("Box" (lam ("Fork" ("B") ^0))))',
                         ('(step "T" ("Fork" ("A") ^0)', '(step "T" ("Fork" ("A") ("A"))'))
    assert used.count('(scope (sorts "T") (lam (step "T"') == 2, used
    assert used.count('(rewrite "Change" (at 0) ("Fork" ("B") ^0))') == 2, used
    assert '(rewrite "TwiceBody" (at)' in used and '("Fork" ("B") ^0)' in under, used

    _, used = replay(evaluate, "derived", "Below", "Derived", "(am:identity)",
                     '(seen ("Wrap" ("Wrap" ("A"))) ("Wrap" ("Wrap" ("B"))))',
                     ('(rewrite "Change"', '(rewrite "Twice"'))
    assert re.findall(r'\(rewrite "([^"]+)"', used) == [
        "Twice", "Twice", "Change", "Change", "Twice", "Change", "Change"
    ], used
    print("Replayed selected positions, a binder body and a nested derived frame.")

    conclusion, used = replay(evaluate, "assume", "Source", "Target", "(am:swap)", '(local ("A") ("Red"))')
    assert conclusion == '(Ok (branch (arguments ("Red") ("A")) arguments))', conclusion
    assert '(hypothesis 0 0 (arguments ("Red") ("Wrap" ("A"))) arguments)' in used
    assert '(sequent 1 (arguments ("Red")) (arguments ("A"))' in used

    conclusion, used = replay(evaluate, "binder", "BinderSource", "BinderTarget", "(am:opened)",
                              '(inside ("A"))', ("^0 @0", "^0 ^0"))
    assert '("Box" (lam ("Fork" ^0 ("A"))))' in conclusion and '(binding @0 "T")' in used

    conclusion, _ = replay(evaluate, "index", "Mark", "View", "(am:next)",
                           '(mark ("Zero") ("Tag" ("Zero")))',
                           ('("Tag" ("Succ" ("Zero")))', '("Tag" ("Zero"))'))
    assert conclusion == '(Ok (view (arguments ("Succ" ("Zero"))) (arguments ("Tag" ("Succ" ("Zero"))))))', conclusion
    print("The receiver checked each mapped conclusion and rejected changed indices and scopes.")



def stage(name):
    return f'(am:stage "{name}")'


def fixed(name):
    return f"(am:single {stage(name)})"


def observe(name, mode, left='("A")', right='("B")', frames="declared", sort="T"):
    return (f'(observe {frames} {mode} (at {stage(name)} "{sort}" {left}) '
            f'(at {stage(name)} "{sort}" {right}))')


def inspect(diagram, question, work=16000):
    return f"(gslt:inspect-transform-image {diagram} {question} LNil {work})"


def check(diagram, question, proof, work=20000):
    return f"(gslt:check-transform-family (fixed {diagram}) {question} {proof} LNil {work})"


def cover(members="AB", reading="presentation"):
    points = " ".join(f'(point "T" ("{x}"))' for x in members)
    return f'(cover declared {reading} {stage("StepOnly")} (points {points}))'


def paths(evaluate):
    # This map preserves a step only as a path. Keep the two answers together.
    arrow = '(am:diagram "StepOnly" "Two" (am:identity))'
    together = f'(together {observe("StepOnly", "reach")} {observe("StepOnly", "modulo")})'
    direct = observe("StepOnly", "step")
    proof, absent, uncovered, pending = evaluate(
        "length-two",
        f"(gslt:search-transform-family (fixed {arrow}) {together} LNil (rounds 0 0 18000))",
        inspect(arrow, direct),
        inspect(arrow, cover()),
        f"(gslt:search-transform-family (fixed {arrow}) {direct} LNil (rounds 0 0 18000))",
    )
    assert proof.startswith("(found ") and proof.count("(at-probe ") == 2, proof
    assert re.findall(r'\(\d+ "(First|Second)"\)', proof) == ["First", "Second"] * 2
    assert absent.startswith("(absent-at ") and pending == "(not-yet 1)", (absent, pending)
    assert uncovered.startswith('(gslt:invalid "a source step does not map to a single target step"'), uncovered

    wrong = proof.replace('"Second"', '"First"', 1)
    grade = proof.replace("(observed declared reach ", "(observed declared step ", 1)
    assert wrong != proof and grade != proof
    ok, altered, changed, other = evaluate(
        "length-two-read",
        check(arrow, together, proof), check(arrow, together, wrong), check(arrow, together, grade),
        check(arrow, together, proof, "(work 20000 (internal equational))"),
    )
    assert ok.startswith("(Ok (together "), ok
    assert altered.startswith("(gslt:invalid ") and changed.startswith("(gslt:invalid "), (altered, changed)
    assert other.startswith('(gslt:invalid "the probe and receiver use different internal readings"'), other
    print("A two-step path preserves the source move as reachability. Single-step and covering claims fail.")


def aliases(evaluate):
    name = "Alias"
    tests = [inspect(fixed(name), observe(name, relation)) for relation in ("same", "conversion", "reach", "modulo")]
    ask = observe("Returning", "reach")
    same, converted, reachable, final, cycle = evaluate(
        "conversion", *tests, inspect(fixed("Returning"), ask))
    assert same.startswith("(absent-at ") and reachable.startswith("(absent-at "), (same, reachable)
    equality = '"reading.equality.forward.0.Equal"'
    assert equality in converted and equality in final, (converted, final)
    assert re.findall(r'\(\d+ "(Leave|ComeBack)"\)', cycle) == ["Leave", "ComeBack"], cycle
    assert '(observed declared reach "T" ("A") ("B") (through-step "T" ("C")' in cycle, cycle
    assert cycle.index('"ComeBack"') < cycle.index(equality), cycle
    replies = evaluate("conversion-read",
        check(fixed(name), observe(name, "conversion"), converted),
        check(fixed(name), observe(name, "modulo"), final),
        check(fixed("Returning"), ask, cycle),
        check(fixed("Returning"), ask, cycle.replace(equality, '"Missing"')))
    assert all(r.startswith("(Ok (observed ") for r in replies[:3]), replies
    assert replies[3].startswith("(gslt:invalid "), replies[3]
    print("Conversion alone suffices modulo equations. A proper cycle allows the last step to change representative.")


def regions(evaluate):
    branch = '(am:diagram "StepOnly" "Branch" (am:identity))'
    extra = '(am:diagram "StepOnly" "Outside" (am:identity))'
    collapse = r'''(am:diagram "StepOnly" "StepOnly"
      (interpret (sorts) (operators ("C" "\"B\"()")) (judgments)))'''
    missing, split, small, extended, joined, low = evaluate(
        "regions",
        inspect(fixed("StepOnly"), cover("A")),
        inspect(branch, cover()), inspect(extra, cover()), inspect(extra, cover("ABC")),
        inspect(collapse, cover("ABC")), inspect(fixed("StepOnly"), cover(), 1))
    assert missing.startswith('(gslt:invalid "the map omits a successor"'), missing
    assert split.startswith('(gslt:invalid "a target successor at this image has no source lift"'), split
    assert extended.endswith('(point "T" ("C")))'), extended
    assert small.startswith("(found ") and small.count("(at-image ") == 2, small
    assert '(at-image (point "T" ("C")) (point "T" ("B"))' in joined, joined
    assert low.startswith("(TransportPending "), low

    omitted = small.replace('(successors ((point "T" ("B"))))', "(successors ())", 1)
    assert omitted != small
    valid, wrong, identified, changed = evaluate("region-read",
        check(extra, cover(), small), check(extra, cover(), omitted),
        check(collapse, cover("ABC"), joined), check(extra, cover(reading="equational"), small))
    assert valid.startswith("(Ok (closed-region ") and identified.startswith("(Ok (closed-region "), (valid, identified)
    assert wrong.startswith('(gslt:invalid "the coverage evidence has different successors"'), wrong
    assert changed.startswith('(gslt:invalid "the family answer has a different question"'), changed
    print("Coverage is exact at the images of a closed region. New moves outside the region are permitted.")


def contexts(evaluate):
    diagram = fixed("Immediate")
    def request(mode, frames):
        return observe("Immediate", mode, '("Box" (lam ("A")))', '("Box" (lam ("B")))', frames, "Scope")

    strict, broad = request("step", "declared"), request("step", "compatible")
    same, different = request("behavior", "declared"), request("behavior", "compatible")
    closed, opened, equivalent, apart = evaluate(
        "contextual", *(inspect(diagram, q) for q in (strict, broad, same, different)))
    assert closed.startswith("(absent-at ") and apart.startswith("(absent-at "), (closed, apart)
    assert r'(1 "compatible.in.\"Box\".0") (1 "compatible.arrow") (0 "compatible.root") (0 "Change")' in opened, opened
    assert "(observed declared behavior " in equivalent, equivalent
    changed = opened.replace("(observed compatible step ", "(observed declared step ")
    a, b, d = evaluate("contextual-read", check(diagram, broad, opened),
                       check(diagram, broad, changed), check(diagram, same, equivalent))
    assert a.startswith("(Ok ") and d.startswith("(Ok ") and b.startswith("(gslt:invalid "), (a, b, d)
    print("The same two binder bodies are distinguishable only in the compatible observation.")


def named_parameters(binary, work):
    """Adding a polymorphic operation preserves existing named telescopes."""
    source = work / "NamedParameters.module"
    declarations = r'''  Theory Basic() {
    Types { Term; }
    Terms { A . |- "a" : Term; }
    Judgments { ok[x : Term]; }
    Inferences { OkA . |- ok("A"()); }
  }
  Theory Boxes() {
    Types { BoxP(X); }
    Terms { MkP[X] . x:X |- "mkp" x : BoxP(X); }
  }
  Theory Added() { Basic() \/ Boxes() }
  Theory Wrapped() {
    Added()
    Judgments { boxed[x : Term] -> [y : BoxP Term]; }
    Inferences { Lift . x:Term | ok(x) |- boxed(x, "MkP"(x)); }
  }
  Theory Tagged() { Mark() \/ Boxes() }
  Theory Crossed() {
    Tagged()
    Inferences { Cross[n : Nat] |- mark(n, "Tag"("Succ"(n))); }
  }
  Theory Unknown() {
    Added()
    Inferences { Bad . x:Term | missing(x) |- ok(x); }
  }
'''
    original = (HERE / "argument_maps.module").read_text()
    source.write_text(original.replace("  theory Source()", declarations + "  theory Source()"))
    evaluate = driver(binary, work, source)
    name = json.dumps(str(source))
    compiled, crossed, unknown = evaluate("named-compile",
        f'(case (gslt:compile-inferences {name} "Added" LNil) '
        '(((Compiled $n $m $_) (counts $n $m)) ($bad $bad)))',
        f'(gslt:compile-inferences {name} "Crossed" LNil)',
        f'(gslt:compile-inferences {name} "Unknown" LNil)')
    assert compiled == "(counts 1 0)", compiled
    assert crossed.startswith('(gslt:invalid "incompatible sorts"') and '"Cross"' in crossed, crossed
    assert unknown.startswith('(gslt:invalid "unavailable judgment signature"'), unknown

    replay(evaluate, "named-growth", "Basic", "Added", "(am:identity)", '(ok ("A"))')
    claim = '(boxed ("A") ("MkP" ("Term") ("A")))'
    _, evidence = replay(evaluate, "named-use", "Wrapped", "Wrapped", "(am:identity)", claim)
    assert "(parents 1)" in evidence, evidence
    tag = '("Tag" ("Succ" ("Zero")))'
    checked, _ = replay(evaluate, "named-index", "Mark", "Tagged", "(am:identity)",
                        f'(mark ("Succ" ("Zero")) {tag})', (tag, '("Tag" ("Zero"))'))
    assert checked == f'(Ok (mark (arguments ("Succ" ("Zero"))) (arguments {tag})))', checked
    print("Named premises and dependent results survive the addition of a sort constructor.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(strict=True), options.work.resolve()
    evaluate = driver(binary, work)
    classes(binary, work, evaluate)
    declarations(evaluate)
    application_images(binary, work)
    named_parameters(binary, work)
    check_formers(binary, work, driver, replay)
    arguments(evaluate)
    witnesses(evaluate)
    paths(evaluate)
    aliases(evaluate)
    regions(evaluate)
    contexts(evaluate)


if __name__ == "__main__":
    main()
