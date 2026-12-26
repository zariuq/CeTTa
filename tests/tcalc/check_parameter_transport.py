#!/usr/bin/env python3
"""Carry the values of omitted rule parameters through changes of language."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from guest_derivations import forms


SIGNATURE = """
    Types { T; V; H; }
    Terms {
      A . |- "a" : T;
      F . x:T |- "f" x : T;
      G . x:T |- "g" x : T;
      Wrap . v:V |- "wrap" v : T;
      Twin . u:V, v:V |- "twin" u v : T;
      Pair . v:V, h:H |- "pair" v h : T;
      Bind . ^v.p:[V -> T] |- "bind" p : T;
    }
"""
STEP = """
    Rewrites {
      Move . x:T, z:V |- (F x) ~> (G x);
      Under : if P ~> Q then "Bind"(^.P) ~> "Bind"(^.Q);
    }
"""
LAW = 'Equations { Change . x:T, z:V |- (F x) = (G x); }'
VALUE = 'Terms { New . |- "new" : V; }'
BAG = """
    Terms { "Bag" . xs:HashBag(T) |- "{" xs sep(",") "}" : T ![wrapped]; }
    Judgments { ok(T); missing(T); }
    Inferences { OkA . |- ok("A"()); OkV . z:V |- ok("Wrap"(z)); }
    Rewrites {
      RB . xs:HashBag(T), z:V | forAll(xs, x, ok(x)) |- "Bag"({...xs}) ~> "A"();
      Under : if P ~> Q then "Bind"(^.P) ~> "Bind"(^.Q);
    }
"""
SOURCE = f"""Module Parameters {{
  Theory Base() {{ {SIGNATURE} }}
  Theory Steps() {{ Base() {STEP} }}
  Theory Double() {{ Base() {STEP.replace("z:V", "z:V, w:V")} }}
  Theory Again() {{ Double() }}
  Theory Drop() {{ Base() {STEP.replace(", z:V", "")} }}
  Theory Keep() {{ Steps() Terms {{ D . |- "d" : T; }} }}
  Theory Add() {{ Keep() {VALUE} }}
  Theory Rename() {{ {(SIGNATURE + STEP).replace("V", "W").replace("Move", "Mapped")} }}
  Theory Laws() {{ Base() {LAW} }}
  Theory Same() {{ Laws() Terms {{ D . |- "d" : T; }} }}
  Theory More() {{ Laws() {VALUE} }}
  Theory Two() {{ Base() {STEP.replace("z:V", "z:V, u:H")} }}
  Theory One() {{ Two() {VALUE} }}
  Theory Both() {{ Base() {LAW.replace("z:V", "z:V, u:H")} }}
  Theory Last() {{ Both() {VALUE} }}
  Theory Bags() {{ Base() {BAG} }}
  Theory Extended() {{ Bags() {VALUE} }}
  Theory Different() {{ Base() {BAG.replace("ok(x)", "missing(x)")} {VALUE} }}
  theory Steps()
}}
"""

TRANSFER = """
(= (trial:table $a $b)
   (gslt:check-transform-map-in steps (trial:stage-of $a) (trial:stage-of $b) LNil
     (if (== $b "Rename") (interpret (sorts ("V" "W")) (operators) (judgments))
                         (interpret (sorts) (operators) (judgments))) "budget=32000"))
(= (trial:carry $a $b $x $op $y)
   (let $m (trial:table $a $b)
     (case $m
       (((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_)
         (let ($w (proof proved (work $_)))
              (gslt:run-stage-goal $source (prove "T" $x $op $y) "budget=30000")
           (let* (($claim (prove "T" $x $op $y $w))
                  ((Transported $path)
                   (if (== $op =) (gslt:transport-theory-computation $m $claim "budget=30000")
                                   (gslt:transport-theory-path $m $claim "budget=30000"))))
             (image $w $path (gslt:run-stage-goal $target $path "budget=30000")))))
        ($_ $m)))))
"""

FAMILY = """
(= (trial:s $name) (stage SOURCE $name))
(= (trial:first) (trial:s "Steps"))
(= (trial:second) (trial:s "Keep"))
(= (trial:last) (trial:s "Add"))
(= (trial:inc $a $b) (arrow $a (to $b (interpret (sorts) (operators) (judgments)))))
(= (trial:g 0) (some (diagram (stages (trial:first)) (arrows) (cone (trial:first) (routes (word))))))
(= (trial:g 1) (some (diagram (stages (trial:first) (trial:second)) (arrows (trial:inc (trial:first) (trial:second)))
                        (cone (trial:second) (routes (word 0) (word))))))
(= (trial:g 2) (some (diagram (stages (trial:first) (trial:second) (trial:last))
                        (arrows (trial:inc (trial:first) (trial:second)) (trial:inc (trial:second) (trial:last)))
                        (cone (trial:last) (routes (word 0 1) (word 1) (word))))))
(= (trial:probe $round)
   (gslt:search-transform-family trial:g
     (between (at (trial:first) "T" ("F" ("A"))) (at (trial:first) "T" ("G" ("A"))))
     LNil (rounds 0 $round 30000)))
"""


def event_routes(binary, work, source):
    """Forgetting a second occupant and then copying the first changes the proof."""
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_event_maps.metta"
    driver = work / "routes.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(lib))})\n' + """
(= (d:s $n) (stage MOD $n))
(= (d:a) (d:s "Double"))
(= (d:b) (d:s "Steps"))
(= (d:c) (d:s "Again"))
(= (d:d) (d:s "Drop"))
(= (d:to $src $dst) (arrow $src (to $dst (interpret (sorts) (operators) (judgments)))))
(= (d:x) ((Free "V") "x"))
(= (d:y) ((Free "V") "y"))
(= (d:pair) ("Twin" (d:x) (d:y)))
(= (d:f) ("F" (d:pair)))
(= (d:g) ("G" (d:pair)))
(= (d:two $v) (prove "T" (d:f) ~> (d:g) (witness (rewrite "Move" (at) (d:g)
                  (premises (inhabitant (d:x)) (inhabitant $v))))))
(= (d:one) (prove "T" (d:f) ~> (d:g) (witness (rewrite "Move" (at) (d:g)
                  (premises (inhabitant (d:x)))))))
(= (d:none) (prove "T" (d:f) ~> (d:g) (witness (rewrite "Move" (at) (d:g)))))
(= (d:tables) (tables (at (d:a) (d:two (d:y))) (at (d:b) (d:one))
                 (at (d:c) (d:two (d:y)) (d:two (d:x))) (at (d:d) (d:none))))
(= (d:steps) (arrows (d:to (d:a) (d:b)) (d:to (d:b) (d:c))
                     (d:to (d:a) (d:c)) (d:to (d:c) (d:d))))
(= (d:actions $i) (actions (at 0 0) (at 1 $i) (at 2 0) (at 3 0 0)))
(= (d:early) (parallel (d:a) (d:c) (word 0 1) (word 2)))
(= (d:late) (parallel (d:a) (d:d) (word 0 1 3) (word 2 3)))
(= (d:diagram $eq $tail)
   (diagram (stages (d:a) (d:b) (d:c) (d:d))
     (presented (d:steps) (equations $eq))
     (cone (d:d) (proved (routes (word 0 1 3) (word 1 3) (word 3) (word))
       (proofs (edits) (edits) (edits (use 0 (word) $tail)) (edits))))))
(= (d:check $eq $tail $i) (gslt:check-transform-event-cone
     (d:diagram $eq $tail) (d:tables) (d:actions $i) LNil 30000))
!(gslt:check-transform-cone (d:diagram (d:early) (word 3)) LNil 30000)
!(d:check (d:early) (word 3) 1)
!(d:check (d:late) (word) 1)
!(d:check (d:late) (word) 0)
""".replace("MOD", json.dumps(str(source))))
    loaded, terms, early, later, wrong = run(binary, driver).splitlines()
    assert loaded == "true" and terms.startswith("(Ok (index-cone finite"), terms
    assert early.startswith('(gslt:refused "a path equation changes a proof occurrence"'), early
    [(status, (kind, _, _, legs))] = forms(later)
    assert (status, kind) == ("Ok", "event-cone"), later
    assert [row[2:] for row in legs[1:]] == [("0",), ("0",), ("0", "0"), ("0",)], later
    assert wrong.startswith('(gslt:refused "the receiving position has a different proof"'), wrong


def result_parameters(binary, work):
    """A value that only the result names travels with its citation, in the receiver's order."""
    root = Path(__file__).resolve().parents[2]
    source = json.dumps(str(root / "tests/tcalc/result_parameters.module"))
    merge = ('("Zero" "\\"Nil\\"()") ("One" "\\"Nil\\"()") ("N" "\\"Chan\\"()") ("M" "\\"Chan\\"()") '
             '("Hold" "\\"Keep\\"(p)") ("Run" "\\"Keep\\"(p)") ("Both" "\\"Par\\"(p,q)")')
    pair = '("Both" ("Send" ("M")) ("One"))'
    first, second, void = '("Send" ("M"))', '("One")', '((Free "Void") "v")'
    moved = [("Any", "Any", "", pair, [first, second]), ("Any", "Crossed", "", pair, [second, first]),
             ("Any", "Renamed", merge, pair, ['("Nil")', '("Send" ("Chan"))']),
             ("Equal", "Any", "", '("Both" ("One") ("One"))', [second, second]),
             ("Fixed", "Any", "", '("Both" ("One") ("One"))', [second, second]),
             ("Constant", "Function", "", '("New" (x. ("One")))', ['(lam ("One"))']),
             ("Function", "Constant", "", '("New" (x. ("Send" x)))', ['(lam ("Send" ^0))']),
             ("Closed", "Function", "", '("New" (x. ("One")))', ['(lam ("One"))']),
             ("Empty", "Empty", "", f'("Of" {void})', [void])]
    refused = [("Any", "Equal"), ("Any", "Fixed"), ("Function", "Closed"), ("Implicit", "Fixed")]
    wrong = (f'(prove "Proc" ("Zero") ~> {pair} (witness (rewrite "Choose" (at) {pair} '
             f'(premises (inhabitant {second}) (inhabitant {first})))))')
    driver = work / "results.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_ind.metta"))})',
        f"""(= (res:map $a $b $ops) (gslt:check-transform-map ({source} $a) ({source} $b) LNil
     (interpret (sorts) $ops (judgments)) "budget=32000"))
(= (res:carry $m $y)
   (case $m
     (((TheoryMapWitnesses (MapSource $_1 $source $_2 $_3 $_4) $target $_5 $_6)
       (let ($w (proof proved (work $_7))) (gslt:run-stage-goal $source (prove "Proc" ("Zero") ~> $y) "budget=32000")
         (let (Transported $path) (gslt:transport-theory-path $m (prove "Proc" ("Zero") ~> $y $w) "budget=32000")
           (image $path (gslt:run-stage-goal $target $path "budget=32000")))))
      ($bad $bad))))""",
        *(f'!(res:carry (res:map "{a}" "{b}" (operators {ops})) {y})' for a, b, ops, y, _ in moved),
        *(f'!(res:map "{a}" "{b}" (operators))' for a, b in refused),
        f'!(gslt:transport-theory-path (res:map "Any" "Crossed" (operators)) {wrong} "budget=32000")',
    ]) + "\n")
    loaded, *answers = run(binary, driver).splitlines()
    assert loaded == "true" and len(answers) == len(moved) + len(refused) + 1, answers
    for (a, b, _, _, values), line in zip(moved, answers, strict=False):
        cited = "(premises " + " ".join(f"(inhabitant {v})" for v in values) + ")"
        assert line.startswith("(image ") and cited in line and "(proof checked " in line, (a, b, line)
    for (a, b), line in zip(refused, answers[len(moved):], strict=False):
        assert line.startswith(("(TransportPending ", "(gslt:refused ")), (a, b, line)
    assert answers[-1].startswith("(gslt:refused "), answers[-1]


def citations(edge):
    assert edge[0] in ("forward", "rewrite"), edge
    return edge[4:]  # No empty premises node when all obligations are discharged.


def expected(mode, sort='"V"'):
    free = ("inhabitant", (("Free", sort), '"a"'))
    if mode == "bound":
        return (("premises", ("inhabitant", ("scope", ("sorts", sort), ("lam", "^0")))),)
    if mode == "two":
        return (("premises", free, ("inhabitant", (("Free", '"H"'), '"b"'))),)
    return (("premises", free),)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = work / "Parameters.module"
    source.write_text(SOURCE)
    stage = json.dumps(str(source))
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_ind.metta"
    rows = [f'!(import! &self {json.dumps(str(library))})', f'(= (trial:stage-of $s) ({stage} $s))',
            TRANSFER, FAMILY.replace("SOURCE", stage)]
    cases = []
    terms = {
        "free": '("{}" ("Wrap" ((Free "V") "a")))',
        "bound": '("Bind" (k. ("{}" ("A"))))',
        "two": '("{}" ("Pair" ((Free "V") "a") ((Free "H") "b")))',
    }
    for start, stops, op in [("Steps", ["Steps", "Keep", "Rename", "Add"], "~>"),
                            ("Laws", ["Same", "More"], "="),
                            ("Two", ["One"], "~>"), ("Both", ["Last"], "=")]:
        for stop in stops:
            for mode in (["two"] if start in ("Two", "Both") else ["free", "bound"]):
                x, y = (terms[mode].format(head) for head in ("F", "G"))
                rows.append(f'!(collapse (trial:carry "{start}" "{stop}" {x} {op} {y}))')
                cases.append((stop, mode, op))
    # A quantified judgment keeps each occurrence, even when two
    # identical bag members share one inference in the proof.
    for stop in ("Bags", "Extended"):
        for mode, members in [("bound", '("A") ("A")'), ("empty", ""),
                              ("free", '("A") ("Wrap" ((Free "V") "a"))')]:
            x = f'("Bag" ((HashBag "T") {members}))'
            y = '("A")'
            if mode != "free":
                x, y = (f'("Bind" (k. {term}))' for term in (x, y))
            rows.append(f'!(collapse (trial:carry "Bags" "{stop}" {x} ~> {y}))')
            cases.append((stop, mode, "each"))
    rows.append('!(collapse (let $m (trial:table "Bags" "Different") (car-atom $m)))')
    rows.append('!(collapse (trial:table "Steps" "Base"))')
    # A target that gains a constant cannot validate a forged source proof.
    rows.append("""!(collapse (gslt:transport-theory-path (trial:table "Steps" "Add")
      (prove "T" ("F" ("A")) ~> ("G" ("A"))
        (witness (rewrite "Move" (at) ("G" ("A")) (premises (inhabitant ("New")))))) "budget=30000"))""")
    rows.append("!(collapse (classes:condition (gslt:interp-empty) (unknown X)))")
    rows.extend(f"!(collapse (trial:probe {i}))" for i in range(4))
    driver = work / "transfer.metta"
    driver.write_text("\n".join(rows) + "\n")
    loaded, *answers = run(args.cetta.resolve(strict=True), driver).splitlines()
    assert loaded == "true" and len(answers) == len(cases) + 8, answers
    for (stop, mode, op), line in zip(cases, answers[:-8], strict=True):
        [((tag, witness, image, (check,)),)] = forms(line)
        assert tag == "image" and check[:2] == ("proof", "checked"), line
        if op == "each":
            source_step = witness[-1]
            target_step = image[5][-1]
            assert source_step[0] == target_step[0] == "computed", line
            before = source_step[3][5][1][4]
            after = target_step[3][1][4]
            expected_each = ("each-proof",) if mode == "empty" else (
                "each-proof", ("judgment", "1"), ("judgment", "2"))
            assert before[1] == expected_each and before[2][0] == "inhabitant", line
            assert after == (before if stop == "Bags" else before[:2]), line
            if mode != "empty":
                parents = ("parents", "1", "1" if mode == "bound" else "2")
                assert source_step[4] == target_step[4] == parents, line
            continue
        assert citations(witness[1]) == expected(mode), line
        if op == "~>":
            assert image[3] == "~>*" and len(image[5]) == 2, line
            image = image[5][1]
        assert image[3] == op and len(image[5]) == 2, line
        edge = image[5][1]
        wanted = expected(mode)
        if stop in ("Add", "More"):
            wanted = ()
        elif stop == "Rename":
            wanted = expected(mode, '"W"')
            assert edge[1] == '"Mapped"', line
        elif mode == "two":
            wanted = (("premises", expected(mode)[0][2]),)
        assert citations(edge) == wanted, line
    assert forms(answers[-8]) in [[("TransportPending",)], [("gslt:refused",)]], answers[-8]
    for line in answers[-7:-5]:
        [(reply,)] = forms(line)
        assert reply[0] == "gslt:refused", line
    [(unexpected,)] = forms(answers[-5])
    assert unexpected[0] == "gslt:bad", unexpected
    # The diagonal visits stages 0, 1, 0, 2 in the first four rounds.
    for i, line in enumerate(answers[-4:]):
        [(reply,)] = forms(line)
        assert reply == ("not-yet", str(i + 1)) if i < 3 else reply[0] == "found", line
    event_routes(args.cetta.resolve(strict=True), work, source)
    result_parameters(args.cetta.resolve(strict=True), work)
    print(f"Replayed {len(cases)} images, refused a missing rule and forged evidence, checked four growth rounds and two routes.")


if __name__ == "__main__":
    main()
