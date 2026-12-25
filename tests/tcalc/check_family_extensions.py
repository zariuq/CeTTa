#!/usr/bin/env python3
"""Coverage, scoped splices, indexed identities and coherent observation grades."""

from pathlib import Path
import json
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]

SOURCE = r'''Module Observations {
  Theory Empty() { Types { T; } }
  Theory Any() { Empty() Rewrites { Every . x:T |- x ~> x; } }
  Theory Pair() {
    Empty()
    Terms { A . |- "a" : T; B . |- "b" : T; }
  }
  Theory Start() { Pair() Rewrites { Go . |- "A"() ~> "B"(); } }
  Theory Unary() { Start() Terms { Box . x:T |- "box" x : T; } }
  Theory Syn() {
    Start()
    Equations { Loop . |- "B"() = "B"(); }
    Rewrites { Back . |- "B"() ~> "B"(); }
  }
  Theory Open() { Syn() Rewrites { All . x:T |- x ~> "B"(); } }
  Theory Regional() {
    Start()
    Terms { C . |- "c" : T; D . |- "d" : T; }
    Rewrites { Next . |- "B"() ~> "D"(); }
  }
  Theory Synonym() { Regional() Equations { Same . |- "B"() = "C"(); } }
  Theory Mid() {
    Pair()
    Rewrites { Left . |- "A"() ~> "B"(); Right . |- "A"() ~> "B"(); }
  }
  Theory End() {
    Start()
    Terms { M . |- "mid" : T; }
    Rewrites { First . |- "A"() ~> "M"(); Last . |- "M"() ~> "B"(); }
  }
  Theory Scoped() {
    Pair()
    Types { U; }
    Terms {
      Abs . ^u.body:[U -> T] |- "abs" body : T;
      Call . f:T, v:U |- "call" f v : T;
    }
    Equations { Beta . body:U -> T, v:U |- "Call"("Abs"(^u. ?body[u]), v) = ?body[v]; }
    Rewrites { Fire . v:U |- "Call"("Abs"(^u. "A"()), v) ~> "B"(); }
  }
  Theory Inhabited() { Scoped() Terms { Unit . |- "unit" : U; } }
  Theory Needs() {
    Pair()
    Types { U; }
    Terms { Wrap . x:T |- "wrap" x : T; }
  }
  Theory ExtraStep() { Needs() Rewrites { Choose . x:U |- "A"() ~> "B"(); } }
  Theory ExtraLaw() { Needs() Equations { Choose . x:U |- "A"() = "B"(); } }
  Theory EnabledStep() { ExtraStep() Terms { Given . |- "given" : U; } }
  Theory EnabledLaw() { ExtraLaw() Terms { Given . |- "given" : U; } }
  Theory OpenTarget() {
    Pair()
    Equations { Loop . |- "A"() = "A"(); }
    Rewrites { Choose . y:T |- "A"() ~> y; }
  }
  Theory NewTarget() { OpenTarget() Terms { Given . |- "given" : T; } }
  Theory Bag() {
    Pair()
    Terms {
      Zero . |- "zero" : T;
      Par . ps:HashBag(T) |- "{" ps sep("|") "}" : T ![flatten, unit "Zero"];
    }
  }
  Theory Wrapped() {
    Bag()
    Rewrites { Only . rest:HashBag(T) |- "Par"({"A"(), ...rest}) ~> "Par"({"B"(), ...rest}); }
  }
  Theory Change() {
    Bag()
    Rewrites { Move . rest:HashBag(T) |- {"A"(), ...rest} ~> {"B"(), ...rest}; }
  }
  theory Start()
}
'''

PRELUDE = r'''
!(import! &self "lib/tcalc_gslt_family.metta")
(= (ext:s $t) (stage FILE $t))
(= (ext:id) (interpret (sorts) (operators) (judgments)))
(= (ext:one $s) (diagram (stages $s) (arrows) (cone $s (routes (word)))))
(= (ext:cover $a $b)
   (ind:check-cover-arrows (LCons (arrow (ext:s $a) (to (ext:s $b) (ext:id))) LNil) LNil 24000))
(= (ext:support $a $b)
   (refinements (diagram (stages $a $b)
     (arrows (arrow $a (to $b (ext:id))) (arrow $b (to $b (ext:id)))))))
(= (ext:checked $family $q)
   (let $r (gslt:search-transform-family $family $q LNil (rounds 0 2 24000))
     (gslt:check-transform-family $family $q $r LNil 24000)))
(= (ext:push $from $arrow $q)
   (let* (($family (fixed (ext:one $from)))
          ($source (gslt:search-transform-family $family $q LNil (rounds 0 0 24000)))
          ($out (gslt:transport-transform-family $family $q $source $arrow LNil 24000)))
     (case $out
       (((found $_ $_ $_ $_) (gslt:check-transform-family (postcompose $family $arrow) $q $out LNil 24000))
        ($other $other)))))
(= (ext:split $stage $next $l $r)
   (agree-at (diagram (stages $stage) (arrows))
     (legs (via (to $next $l))) (legs (via (to $next $r))) (ext:one $next)))
(= (ext:map $rule)
   (interpret (sorts) (operators) (judgments)
     (rewrites ("Go" (by ~> (witness (rewrite $rule (at) ("B"))))))))
(= (ext:second $reading)
   (interpret (sorts) (operators) (judgments)
     (rewrites ("Left" (ext:single)) ("Right" $reading))))
(= (ext:single) (by ~> (witness (rewrite "Go" (at) ("B")))))
(= (ext:many) (by ~>* (witness (prove "T" ("A") ~> ("M") (witness (rewrite "First" (at) ("M"))))
                               (prove "T" ("M") ~> ("B") (witness (rewrite "Last" (at) ("B")))))))
(= (ext:bag $ops)
   (ext:change "Bag" (interpret (sorts) $ops (judgments) (rewrites ("Move" (by ~>* (witness)))))))
(= (ext:change $name $map)
   (let* (($src (ext:s "Change")) ($dst (ext:s $name))
          ($d (diagram (stages $src $dst) (arrows (arrow $src (to $dst $map)))
                (cone $dst (routes (word 0) (word))))))
     (gslt:check-transform-cone $d LNil 24000)))
'''


def cases():
    yield "mixed-splice", '''(gslt:evaluate-proof-application source
        (lam (mixed ((HashBag "T") ^0 (@rest ((Free (HashBag "T")) "tail")))
                    ((HashBag "T") ^0 ("A") ^0) ((HashSet "T") ^0 ("A") ^0)
                    (ImageData HashBag))) (("Z")) "budget=24000")''', (
        '(Ok (mixed ((HashBag "T") ("Z") (@rest ((Free (HashBag "T")) "tail"))) '
        '((HashBag "T") ("A") ("Z") ("Z")) ((HashSet "T") ("A") ("Z")) (ImageData HashBag)))')
    for src, dst in (("Empty", "Any"), ("Syn", "Open"), ("Regional", "Synonym"), ("Scoped", "Inhabited"),
                     ("ExtraStep", "EnabledStep"), ("ExtraLaw", "EnabledLaw"), ("OpenTarget", "NewTarget")):
        yield f"{src}-global", f'(ext:cover "{src}" "{dst}")', "(gslt:refused "
    for src, dst in (("Unary", "Unary"), ("Start", "Unary")):
        yield f"{src}-unary", f'(ext:cover "{src}" "{dst}")', "(Ok)"
    for theory, result in (("Syn", "yes"), ("Open", "no")):
        yield theory, f'''(gslt:observe-transform-modal declared
            (at (ext:s "{theory}") "T" ((Free "T") "x")) (box bot) LNil 24000)''', f"(modal {result} "
    yield "erasure", '''(let* (($s (ext:s "Inhabited")) ($d (ext:one $s))
          ($q (observe declared step (at $s "T" ("A")) (at $s "T" ("B"))))
          ($w (witness (symmetry ("Call" ("Abs" (lam ("A"))) ("Unit")) (forward "Beta" (at) ("A")))
                       (rewrite "Fire" (at) ("B"))))
          ($rec (found (probe-at 0 24000) $q (instance 0 0 $d)
                 (at-probe (probe $s (via) (via)) (observed declared step "T" ("A") ("B") $w)))))
        (gslt:check-transform-family (fixed $d) $q $rec LNil 24000))''', "(Ok "
    for label, question in [
        ("box", '(modal-at declared (at $s "T" ("A")) yes (box top))'),
        ("coverage", '(cover declared presentation $s (points (point "T" ("A")) (point "T" ("B")) (point "T" ("D"))))'),
    ]:
        yield label, f'''(let $s (ext:s "Regional")
          (ext:checked (ext:support $s (ext:s "Synonym")) {question}))''', "(Ok "
    yield "indexed", '''(let* (($a (stage-at 0 (ext:s "Start"))) ($b (stage-at 1 (ext:s "Start")))
        ($hop (along (ext:one $a) (legs (via (to $b (ext:id)))) (ext:one $b))))
        (ext:push $a $hop (modal-question declared (at $a "T" ("A")) yes (dia (is (point "T" ("B")))))))''', "(Ok "
    for i, (x, y) in enumerate((("Left", "Right"), ("Right", "Left"))):
        for j, (u, v) in enumerate((("single", "many"), ("many", "single"), ("single", "single"))):
            yield f"agree-{i}-{j}", f'''(let* (($s (ext:s "Start")) ($m (ext:s "Mid"))
              ($f (ext:split $s $m (ext:map "{x}") (ext:map "{y}")))
              ($g (ext:split $m (ext:s "End") (ext:second (ext:{u})) (ext:second (ext:{v})))))
              (ext:push $s (then-map $f $g) (observe declared step (at $s "T" ("A")) (at $s "T" ("B")))))''', (
                  "(Ok " if j == 2 else '(TransportPending proper-step-image (("A") ("B") 2))')
    # A step inside a collection has two readings, one on T and one on bare
    # collections. Both need an image.
    yield "wrapped-only", '(ext:change "Wrapped" (ext:id))', '(TransportPending rewrite-premises "Move")'
    yield "both-carriers", r'(ext:bag (operators ("A" "\"B\"()")))', "(Ok "
    # Par with one member is that member, so it cannot always be Zero.
    yield "lost-law", r'(ext:bag (operators ("A" "\"B\"()") ("Par" "\"Zero\"()")))', (
        '(gslt:refused "an operation image loses a law of its collection" "Par")')


def check_splices(binary):
    prelude = '(step one)\n(native-binder lam)\n(result-sort "A" "T")\n(result-sort "B" "T")\n(object-signature)\n'
    for kind in ("HashBag", "HashSet", "Vec"):
        ty = f'({kind} "T")'
        subject = f'({ty} ("A") (@rest ((Free {ty}) "tail")))'
        for op in ("=", "~>*"):
            query = f'(prove {ty} {subject} {op} {subject})'
            context = '(schematic (parameters "tail") (premises))'
            proof = f'(read-proof {query[:-1]} (witness)))'
            for name, request, status in (
                ("search", query, "proved"),
                ("replay", proof, "checked"),
                ("unlisted-search", query.replace('"tail"', '"other"'), "proved"),
                ("unlisted-replay", proof.replace('"tail"', '"other"'), "checked"),
                ("wrong-sort", proof.replace(f'Free {ty}', 'Free "T"'), "invalid-witness"),
                ("one-step", proof.replace(f" {op} ", " ~> "), "invalid-witness"),
                ("changed", proof.replace('("A")', '("B")', 1), "invalid-witness"),
                ("forged", proof.replace("(witness)", "(witness (bogus))"), "invalid-witness"),
            ):
                code = prelude + f"(under {context} {request})\n"
                output = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=code,
                                        text=True, capture_output=True, check=True).stdout.splitlines()
                assert output[-1].startswith(f"(conditional-proof {status} "), (kind, op, name, output)


def run(binary, work):
    check_splices(binary)
    work.mkdir(parents=True, exist_ok=True)
    file = work / "Observations.module"
    file.write_text(SOURCE)
    checks = list(cases())
    text = PRELUDE.replace("FILE", json.dumps(str(file.resolve())))
    text += "".join(f'!(answer "{name}" {expr})\n' for name, expr, _ in checks)
    (work / "observations.metta").write_text(text)
    result = subprocess.run([binary, "--lang", "petta", "-e", text], cwd=ROOT, check=True,
                            capture_output=True, text=True)
    (work / "observations.out").write_text(result.stdout)
    lines = result.stdout.splitlines()
    assert lines[:1] == ["true"] and len(lines) == len(checks) + 1, (lines, result.stderr)
    for (name, _, prefix), line in zip(checks, lines[1:], strict=True):
        assert line.startswith(f'(answer "{name}" {prefix}'), (name, line)
    print(f"{len(checks)} family observations and transfers plus 48 schematic collection checks passed.")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
