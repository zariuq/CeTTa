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
        '!(check-image (collect bare) (a b))',
        '!(check-image (collect bare) (a))',
        '!(check-image (members bare) (a b c))',
        '!(check-image (members bare) ())',
    ]
    script.write_text("\n".join(commands) + "\n")
    answers = run(binary, script).splitlines()
    assert answers[0] == "true" and len(answers) == 1 + len(cases) + 6, answers
    for (good, result), answer in zip(cases, answers[1:-6], strict=True):
        if good:
            assert answer.startswith("(compiled ") and '("Link" $r $x)' in result.read_text(), (result.name, answer)
        else:
            assert answer.startswith('(gslt:refused "a replaced constructor has the wrong number of operands"'), answer
    ordered, extra, packed, missing, many, empty = answers[-6:]
    assert (ordered, packed, many, empty) == ('("Y" a)', '("Y" a b)', '("Y" a b c)', '("Y")'), answers[-6:]
    assert extra.startswith("(gslt:bad ") and missing.startswith("(gslt:bad "), answers[-6:]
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
             (gslt:compile-transform-route {json.dumps(str(source))} "Data" "Change" LNil))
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
        s.startswith('(gslt:refused "a replacement changes the declared collection algebra"') for s in bad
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
!(carry (gslt:compile-transform-route {json.dumps(str(source))} "" "Changed" LNil))
''')
    answers = run(binary, script).splitlines()
    assert len(answers) == 2 and answers[1].startswith("(applied "), answers
    evidence = answers[1]
    assert '("Offer" (lam (lam ^0)) ' in evidence, evidence
    assert evidence.count('(rewrite "Agree"') == 6, evidence
    assert evidence.count("(proof invalid-witness ") == 2, evidence
    print("A moved binding field retains both bound positions and all three bag visits.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("monoids", type=Path, help="the authored CollectionIndependentMonoids.module")
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    monoids = args.monoids.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    arities(binary, work, lib)
    algebras(binary, work, lib)
    under_binders(binary, work, lib)
    module = Path(__file__).with_name("collection_replacement.module")
    script = work / "replacement.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(lib))})
(= (replacement-route $source $target)
   (gslt:compile-transform-route {json.dumps(str(module))} $source $target LNil))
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
!(blocked-place (gslt:transport-transform-proof (replacement-route "" "Packed") (source-proof) ""))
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
!(let* (($route (gslt:compile-transform-route {json.dumps(str(monoids))} "Operations" "Collections" LNil))
         ($left ("Add" ("Zero") ("One"))) ($right ("Mul" ("Zero") ("One"))))
   (monoids (gslt:transport-transform-proof $route
      (prove "Number" $left ~> $right (witness (rewrite "Compute" (at) $right))) "")))
!(let* (($route (replacement-route "SingleCarrier" "DistinguishCarriers"))
         ($left ("Group" ("One") ("Three"))) ($right ("Group" ("Two") ("Three"))))
   (distinguished-carrier (gslt:transport-transform-proof $route
     (prove "Item" $left = $right (witness (forward "ReplaceOne" (at 0) $right))) "")))
''')
    result = run(binary, script).splitlines()
    [packed] = [line for line in result if line.startswith("(packed-results ")]
    assert '(proof-reading ("Box" (lam ("Pool" ("Request" ^0) ("Request" ^0))))' in packed, packed
    assert '(proof checked ' in packed and packed.count('(Transported (prove "Proc"') == 2, packed
    assert packed.count('0 0 0 0)') >= 4, packed
    assert '("Pool" ("Pool" ("Request" ^0) ("Empty")) ("Request" ^0))' in packed, packed
    assert packed.count('"Response"') == 4, packed
    assert "(same-reading true)" in packed, packed
    [associate] = [line for line in result if line.startswith("(association ")]
    assert "(Transported " in associate and "(structural " in associate, associate
    [unit] = [line for line in result if line.startswith("(unit ")]
    assert "(Transported " in unit and '(symmetry ' in unit and '(forward "Unit" (at (in ' in unit, unit
    [blocked] = [line for line in result if line.startswith("(blocked-place ")]
    assert "(proof invalid-witness " in blocked, blocked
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
