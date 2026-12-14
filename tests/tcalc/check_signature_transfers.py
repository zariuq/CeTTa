"""Compare stages that exchange arguments, introduce binders and merge letters."""

import json

from check_ind_maps import driver


_SOURCE = '''Module Ordered {
  Theory Initial() {
    Types { T; }
    Terms {
      A . |- "left" : T;
      B . |- "right" : T;
      Pair . first:T, second:T |- "pair" first second : T;
      Scope . ^v.f:[T -> T] |- "scope" f : T;
      Badge . x:T |- "badge" x : T;
    }
    Rewrites { Choose . x:T, y:T |- "Pair"(x,y) ~> x; }
  }
  Theory Switch(b:Initial) {
    b Replacements { Pair => View . second:T, first:T |- "view" second first : T; }
  }
  theory Initial()
}'''

_TARGET = '''Module Wider {
  Theory Result() {
    Types { T; }
    Terms {
      A . |- "left" : T;
      B . |- "right" : T;
      Scope . ^v.f:[T -> T] |- "scope" f : T;
      Wrap . x:T |- "wrap" x : T;
      Keep . u:T, v:T |- "keep" u v : T;
    }
    Rewrites {
      Here . u:T, v:T |- "Keep"(u,v) ~> v;
      Again . u:T, v:T |- "Keep"(u,v) ~> v;
    }
  }
  theory Result()
}'''


_OPERATORS = '''Module Operators {
  Theory Rules() {
    Types { T; }
    Terms {
      "$eval" . f:T, n:T |- "first" f n : T;
      "Label" . f:T, n:T |- "second" f n : T;
      "$$$eval" . f:T, n:T |- "third" f n : T;
      Scope . ^v.b:[T -> T] |- "scope" b : T;
      Run . l:T, n:T |- "run" l n : T;
    }
    Rewrites {
      Top . x:T, y:T |- "Label"(x,y) ~> x;
      Body . f:T -> T, n:T |- "Run"("Scope"(^a.?f[a]),n) ~> ?f[n];
    }
  }
  theory Rules()
}'''


def constructor_transfers(binary, work):
    """Object constructors retain their names through a formal application."""
    first = work / "Before.module"
    second = work / "After.module"
    first.write_text(_OPERATORS.replace("Label", "$$eval"))
    second.write_text(_OPERATORS.replace("Label", "$$map"))
    setup = f'''
(= (op:early) (stage {json.dumps(str(first))} "Rules"))
(= (op:late) (stage {json.dumps(str(second))} "Rules"))
''' + r'''
(= (op:map) (ind-test:mapped (op:early) (op:late)
   (ind-test:rename (operators ("$$eval" "\"$$map\"(f,n)")))))
(= (op:at $term) (at (op:early) "T" ("Scope" (lam $term))))
(= (op:top)
   (observe compatible step
     (op:at ("$$eval" ("$$$eval" ^0 ^0) ("$eval" ^0 ^0)))
     (op:at ("$$$eval" ^0 ^0))))
(= (op:body)
   (observe compatible step
     (op:at ("Run" ("Scope" (lam ("$$eval" ^0 ^1))) ("$eval" ^0 ^0)))
     (op:at ("$$eval" ("$eval" ^0 ^0) ^0))))
(= (op:batch) (together (op:top) (op:body)))
(= (op:check $proof)
   (gslt:check-transform-family (fixed (op:map)) (op:batch) $proof LNil 15000))
'''
    evaluate = driver(binary, work, setup)
    [proof] = evaluate("constructor-transfer",
        "(gslt:inspect-transform-image (op:map) (op:batch) LNil 12000)")
    assert proof.startswith("(found ") and proof.count("(at-probe ") == 2, proof
    assert '("$$map" ("$$$eval" ^0 ^0) ("$eval" ^0 ^0))' in proof, proof
    assert '("Scope" (lam ("$$map" ^0 ^1)))' in proof, proof
    assert '("$$map" ("$eval" ^0 ^0) ^0)' in proof, proof
    assert '(rewrite "Top"' in proof and '(rewrite "Body"' in proof, proof
    alias = proof.replace('"$$map"', '"$map"', 1)
    captured = proof.replace('("$$map" ^0 ^1)', '("$$map" ^0 ^0)', 1)
    ok, wrong, moved = evaluate("constructor-replay",
        *(f"(op:check {entry})" for entry in (proof, alias, captured)))
    assert ok.startswith("(Ok (together "), ok
    assert wrong.startswith("(gslt:refused ") and moved.startswith("(gslt:refused "), (wrong, moved)
    print("Literal operators remain distinct through a scoped call and its replay.")

def signature_transfers(binary, work):
    constructor_transfers(binary, work)
    initial = work / "Ordered.module"
    wide = work / "Wider.module"
    merged = work / "Merged.module"
    initial.write_text(_SOURCE)
    wide.write_text(_TARGET)
    merged.write_text(_TARGET.replace('A . |- "left" : T;\n      B .', 'C .'))
    setup = f'''
(= (sig:start) (stage {json.dumps(str(initial))} "Initial"))
(= (sig:turned) (stage {json.dumps(str(initial))} ("Switch" "Initial")))
(= (sig:wide) (stage {json.dumps(str(wide))} "Result"))
(= (sig:together) (stage {json.dumps(str(merged))} "Result"))
''' + r'''
(= (sig:exchange)
   (along (ind-test:one (sig:start)) (legs (via (grow "Switch"))) (ind-test:one (sig:turned))))
(= (sig:expand) (ind-test:mapped (sig:turned) (sig:wide)
   (ind-test:rename (operators ("View" "\"Keep\"(\"Wrap\"(second),first)")
                               ("Badge" "\"Scope\"(^u.x)")))))
(= (sig:direct $term) (ind-test:mapped (sig:start) (sig:wide)
   (ind-test:rename (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" $term)))))
(= (sig:again) (sig:direct "\"Scope\"(^w.x)"))
(= (sig:captured) (sig:direct "\"Scope\"(^w.w)"))
(= (sig:two) (then-map (sig:exchange) (sig:expand)))
(= (sig:merge) (ind-test:mapped (sig:wide) (sig:together)
   (ind-test:rename (operators ("A" "\"C\"()") ("B" "\"C\"()")))))
(= (sig:whole) (then-map (sig:again) (sig:merge)))
(= (sig:compare $other)
   (gslt:compare-transform-maps (sig:two) $other LNil 12000))
(= (sig:initial $x) (at (sig:start) "T" $x))
(= (sig:first) (sig:initial ("Scope" (lam ("Pair" ^0 ("Badge" ^0))))))
(= (sig:last) (sig:initial ("Scope" (lam ^0))))
(= (sig:test) (observe compatible step (sig:first) (sig:last)))
(= (sig:letters) (observe declared same (sig:initial ("A")) (sig:initial ("B"))))
(= (sig:batch) (together (sig:test) (sig:letters)))
(= (sig:inspect $map $goals) (gslt:inspect-transform-image $map $goals LNil 12000))
(= (sig:check $proof)
   (gslt:check-transform-family (fixed (sig:whole)) (sig:batch) $proof LNil 15000))
'''
    evaluate = driver(binary, work, setup)
    agree, wrong = evaluate("signature-routes",
        "(sig:compare (sig:again))", "(sig:compare (sig:captured))")
    assert agree.startswith("(Ok (same-syntax-action (composite "), agree
    assert wrong.startswith('(gslt:refused "the maps have different actions'), wrong
    [late] = evaluate("signature-outcome", "(sig:inspect (sig:whole) (sig:batch))")
    assert late.startswith("(found ") and late.count("(at-probe ") == 2, late
    assert '("Scope" (lam ("Keep" ("Wrap" ("Scope" (w. ^1))) ^0)))' in late, late
    assert '(observed declared same "T" ("C") ("C") reflexive)' in late, late
    assert late.count('(rewrite "Here"') == 1, late
    other = late.replace('(rewrite "Here"', '(rewrite "Again"', 1)
    renamed = late.replace('("Scope" (w. ^1))', '("Scope" (q. ^1))', 1)
    captured = late.replace('("Scope" (w. ^1))', '("Scope" (w. ^0))', 1)
    forged = late.replace('(rewrite "Here"', '(rewrite "Unknown"', 1)
    assert renamed != late and captured != late, (renamed, captured)
    seen, different, alpha_ok, invalid, lost = evaluate("signature-proof",
        *(f"(sig:check {proof})" for proof in (late, other, renamed, forged, captured)))
    assert seen.startswith("(Ok (together ") and different.startswith("(Ok (together "), (seen, different)
    assert alpha_ok.startswith("(Ok (together "), alpha_ok
    assert '(rewrite "Here"' in seen and '(rewrite "Again"' in different, (seen, different)
    assert invalid.startswith("(gslt:refused ") and lost.startswith("(gslt:refused "), (invalid, lost)
    print("Interpretations commute on declared syntax, preserve binding and distinguish two proof origins.")
