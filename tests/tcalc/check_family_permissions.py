#!/usr/bin/env python3
"""A stage witness, an observation of the limit and a common continuation."""

import argparse
import json
from pathlib import Path

from check_ind_maps import driver


THEORIES = '''Module Signals {
  Theory Quiet() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
    }
  }
  Theory Direct() { Quiet() Rewrites { Send . |- "A"() ~> "C"(); } }
  Theory First() { Quiet() Rewrites { Open . |- "A"() ~> "B"(); } }
  Theory Split() { First() Rewrites { Close . |- "B"() ~> "C"(); } }
  Theory Both() { Split() Rewrites { Short . |- "A"() ~> "C"(); } }
  theory Direct()
}
'''

DEPENDENCIES = '''Module Dependency {
  Theory Base() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Box . ^v.f:[T -> T] |- "box" f : T;
      F . x:T |- "f" x : T;
      G . x:T |- "g" x : T;
    }
    Rewrites {
      InsideF : if P ~> Q then "F"(P) ~> "F"(Q);
      Beneath : if P ~> Q then "Box"(^.P) ~> "Box"(^.Q);
    }
  }
  Theory Original() {
    Base()
    Rewrites { Step . x:T |- "F"(x) ~> "G"(x); }
  }
  Theory Derived() {
    Base()
    Judgments { can(T); good(T); }
    Inferences {
      Yes . x:T |- can(x);
      Good . x:T | can(x) |- good(x);
    }
    Rewrites { Act . x:T | good(x), can(x) |- "F"(x) ~> "G"(x); }
  }
  Theory Restricted() {
    Base()
    Judgments { can(T); good(T); }
    Inferences {
      Yes . x:T | [T] x /= "A"() |- can(x);
      Good . x:T | can(x) |- good(x);
    }
    Rewrites { Act . x:T | good(x), can(x) |- "F"(x) ~> "G"(x); }
  }
  theory Original()
}
'''

PROOF = '''(derivation
  (inference (sequent 0 (arguments ((Free "T") "x")) arguments (context))
    0 (fresh 0 0) (parents) (reads) (members))
  (inference (sequent 1 (arguments ((Free "T") "x")) arguments (context))
    1 (fresh 0 0) (parents 1) (reads) (members))
  (computed (sequent 2 (arguments "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))) arguments (context))
    2 (prove "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))
       (witness (rewrite "Act" (at) ("G" ((Free "T") "x")) (premises (judgment 1) (judgment 2))))) (parents 2 1)))'''


TERMS = r'''
(= (sig:old) (stage (sig:dep) "Original"))
(= (sig:derived) (stage (sig:dep) "Derived"))
(= (sig:tested) (stage (sig:dep) "Restricted"))
(= (sig:map $w)
   (interpret (sorts) (operators) (judgments) (rewrites ("Step" (by ~> $w)))))
(= (sig:with $s $m)
   (gslt:check-transform-cone (sig:cross (sig:old) $s $m) LNil 150000))
(= (sig:carry $m $x $y)
   (let* (($q (between (at (sig:old) "T" $x) (at (sig:old) "T" $y)))
          ($source (fixed (sig:one (sig:old))))
          ($edge (sig:cross (sig:old) (sig:derived) $m))
          ((found $at $question $object (at-probe $probe $_))
            (gslt:search-transform-family $source $q LNil (rounds 0 0 150000)))
          ; Parent numbers belong to the declaration reader. Keep the
          ; original probe and ask that reader for the path to replay.
          ((Ok (StageProgram $_1 $_2 $program)) (gslt:compile-inference-stage (sig:old) LNil))
          (($proof (proof proved (work $_3)))
            (gslt:run-stage-goal $program (prove "T" $x ~>* $y) "budget=150000"))
          ($r (found $at $question $object (at-probe $probe (prove "T" $x ~>* $y $proof))))
          ($carried (gslt:transport-transform-family $source $q $r $edge LNil 150000)))
     (gslt:check-transform-family (postcompose $source $edge) $q $carried LNil 150000)))
(= (sig:q) (stage (sig:file) "Quiet"))
(= (sig:d) (stage (sig:file) "Direct"))
(= (sig:b) (stage (sig:file) "First"))
(= (sig:s) (stage (sig:file) "Split"))
(= (sig:both) (stage (sig:file) "Both"))
(= (sig:one $s) (diagram (stages $s) (arrows) (cone $s (routes (word)))))
(= (sig:id) (interpret (sorts) (operators) (judgments)))
(= (sig:merge) (interpret (sorts) (operators ("C" "\"A\"()")) (judgments)))
(= (sig:cross $a $b $map) (along (sig:one $a) (legs (via (to $b $map))) (sig:one $b)))
(= (sig:choice $s $i)
   (if (== $i 0) (some (via)) (if (== $i 1) (some (via (to (sig:s) (sig:id)))) none)))
(= (sig:list $s) (representatives (diagram (stages $s) (arrows))
                        sig:choice (fragment (stages) (arrows) (indices))))
(= (sig:offer $i) (if (== $i 0) (some (sig:one (sig:d)))
                   (if (== $i 1) (some (sig:cross (sig:d) (sig:s) (sig:id))) none)))
(= (sig:arrows $i)
   (if (== $i 0) (some (arrow (sig:d) (to (sig:s) (sig:id)))) none))
(= (sig:a) (at (sig:d) "T" ("A")))
(= (sig:c) (at (sig:d) "T" ("C")))
(= (sig:step) (observe declared step (sig:a) (sig:c)))
(= (sig:path) (between (sig:a) (sig:c)))
(= (sig:dia) (modal-at declared (sig:a) yes (dia (is (point "T" ("C"))))))
(= (sig:box) (modal-at declared (at (sig:q) "T" ("A")) yes (box bot)))
(= (sig:find $listing $q)
   (gslt:search-transform-family $listing $q LNil (rounds 0 0 12000)))
(= (sig:check $listing $q $r)
   (gslt:check-transform-family $listing $q $r LNil 15000))
; Generate a genuine local receipt even when the stronger search fails.
(= (sig:compare $listing $q)
   (let $r (sig:find (some-stage $listing) $q)
     (list (sig:check (some-stage $listing) $q $r)
           (sig:find $listing $q) (sig:check $listing $q $r))))
'''


def observations(evaluate):
    offers = ["sig:offer", "(sig:list (sig:d))", "(generated sig:arrows)",
              "(generated (arrows (arrow (sig:d) (to (sig:s) (sig:id)))))"]
    # A final identity cannot make an earlier unknown representative uniform.
    after = "(sig:one (sig:d))"
    nested = f"(postcompose (postcompose sig:offer {after}) {after})"
    cases = [(p, q) for p in [*offers, nested] for q in ["(sig:step)", "(sig:dia)"]]
    cases.append(("(sig:list (sig:q))", "(sig:box)"))
    rows = evaluate("scope", *(f"(sig:compare {p} {q})" for p, q in cases))
    for label, row in zip(cases, rows, strict=True):
        assert row.startswith("(list (Ok ") and "(not-yet 1) (gslt:invalid " in row, (label, row)
    found = evaluate("paths", *(f"(sig:find {p} (sig:path))" for p in offers))
    assert all(r.startswith("(found ") for r in found), found
    print("Genuine local receipts cannot confer step or coverage evidence on an open family.")


def continuations(evaluate):
    # At the two origins A can reach C in the common stage. C cannot
    # reach B, but changing C to A on just one leg fakes such a proof.
    for fork, middle in [("chain", "(sig:b)"), ("cospan", "(sig:s)")]:
        edges = f"(arrows (arrow (sig:q) (to {middle} (sig:id))) (arrow (sig:b) (to (sig:s) (sig:id))))"
        tip = "(stage-at 1 (sig:s))"
        support = "(stages (sig:q) (sig:b))"
        for named in [True, False]:
            stages = support[:-1] + " (sig:s))" if named else support
            extra = " (via (to " + tip + " (sig:id)))" if named else ""
            base = f"(fragment {support} {edges} (indices) (cone (sig:s) (routes " + (
                "(word 0 1)" if fork == "chain" else "(word 0)") + " (word 1))))"

            def composite(choice):
                next_map = (f"(supported (fragment {stages} {edges} (indices)) "
                            f"(legs (via (to {tip} {choice})) (via (to {tip} (sig:id))){extra}) (sig:one {tip}))")
                return f"(then-map {base} {next_map})"

            impossible = '(between (at (sig:q) "T" ("C")) (at (sig:b) "T" ("B")))'
            query = '(between (at (sig:q) "T" ("A")) (at (sig:b) "T" ("C")))'
            good, bad = composite("(sig:id)"), composite("(sig:merge)")
            ok, checked, denied, no = evaluate(f"{fork}-{named}",
                f"(gslt:check-transform-cone {good} LNil 14000)",
                f"(sig:check (fixed {good}) {query} (sig:find (fixed {good}) {query}))",
                f"(gslt:check-transform-cone {bad} LNil 14000)",
                f"(sig:find (fixed {bad}) {impossible})")
            assert ok.startswith("(Ok ") and checked.startswith("(Ok (prove "), (ok, checked)
            assert denied.startswith(("(gslt:invalid ", "(TransportPending representative ")), denied
            assert no == "(not-yet 1)", no
    print("Both named and omitted tips require compatible legs on chains and cospans.")


def images(evaluate):
    # Both admits a shorter proof. The user explicitly chose the longer one.
    def route(choice, ops="(operators)"):
        return f'(sig:cross (sig:d) (sig:both) (interpret (sorts) {ops} (judgments) (rewrites ("Send" {choice}))))'

    first = '(prove "T" ("A") ~> ("B") (witness (rewrite "Open" (at) ("B"))))'
    last = '(prove "T" ("B") ~> ("C") (witness (rewrite "Close" (at) ("C"))))'
    two = route(f"(by ~>* (witness {first} {last}))")
    single = route('(by ~> (witness (rewrite "Short" (at) ("C"))))')
    empty = "(by ~>* (witness))"
    zero = route(empty, r'(operators ("C" "\"A\"()"))')
    original = "(fixed (sig:one (sig:d)))"

    def send(action):
        return (f"(let $receipt (sig:find {original} (sig:path)) "
                f"(gslt:transport-transform-family {original} (sig:path) $receipt {action} LNil 20000))")

    collapsed, direct, moved, changed, denied = evaluate("written",
        send(zero), send(single), send(two),
        send(two.replace('rewrite "Close"', 'rewrite "Short"')), send(route(empty)))
    assert collapsed.startswith("(found ") and '(prove "T" ("A") ~>* ("A") (recorded (steps (0 "stage.enter") (0 "stage.accept"))))' in collapsed, collapsed
    assert direct.startswith("(found ") and 'rewrite "Short"' in direct, direct
    assert moved.startswith("(found ") and moved.count('rewrite "Open"') >= 2, moved
    assert moved.count('rewrite "Close"') >= 2 and 'rewrite "Short"' not in moved, moved
    assert all(row.startswith("(gslt:invalid ") for row in [changed, denied]), (changed, denied)
    print("The checked interpretation selects zero, one or two steps, including a non-shortest proof.")


def dependencies(evaluate):
    # The target derives good via can. A single clause then uses both
    # proofs. Each use in a path has its own local parent numbers.
    nested, twice, guessed, supplied, changed = evaluate(
        "dependencies",
        '(sig:carry (sig:id) ("Box" (a. ("Box" (b. ("F" a))))) ("Box" (a. ("Box" (b. ("G" a))))))',
        '(sig:carry (sig:map (sig:proof)) ("Box" (a. ("F" ("F" a)))) ("Box" (a. ("G" ("G" a)))))',
        '(sig:with (sig:tested) (sig:id))',
        '(sig:with (sig:tested) (sig:map (sig:proof)))',
        '(sig:with (sig:derived) (sig:map (sig:wrong)))',
    )
    assert nested.startswith("(Ok (prove ") and "(arguments @0)" in nested, nested
    assert '(binding @0 "T") (binding @1 "T")' in nested and "(fresh 2 0)" in nested, nested
    assert twice.startswith("(Ok (prove ") and '(arguments ("G" @0))' in twice, twice
    assert "(parents 2 1 4 3)" in twice and twice.count('rewrite "Act"') == 2, twice
    # x /= A is true of a rigid x. It fails after the substitution x := A.
    assert guessed == supplied == '(TransportPending rule-image "Step")', (guessed, supplied)
    assert changed.startswith('(gslt:invalid "the target does not replay'), changed
    print("Schematic rule images retain judgment premises, typed contexts and ordered parent links.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    source = args.work.resolve() / "Signals.module"
    source.write_text(THEORIES)
    evaluate = driver(args.cetta.resolve(), args.work, f'(= (sig:file) {json.dumps(str(source))})\n' + TERMS)
    observations(evaluate)
    continuations(evaluate)
    images(evaluate)

    extra = args.work.resolve() / "Dependency.module"
    extra.write_text(DEPENDENCIES)
    wrong = PROOF.replace("(parents 2 1)", "(parents 1 2)")
    dependency_terms = (f'(= (sig:dep) {json.dumps(str(extra))})\n'
                        f'(= (sig:proof) {PROOF})\n(= (sig:wrong) {wrong})\n')
    dependencies(driver(args.cetta.resolve(), args.work, dependency_terms + TERMS))


if __name__ == "__main__":
    main()
