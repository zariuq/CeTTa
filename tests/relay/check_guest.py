"""Compile granted GSLT text inside Relay and test it against the shared build."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_together import check, run
from check_workshop import (verify_compile_and_signatures, verify_execution_capture_and_replay,
                            verify_negatives_and_distinct_control)

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import MODULES, compile_views

EXAMPLES = ROOT / "examples/relay"
GUEST = EXAMPLES / "RelayWorkshop.module"
BETA = (EXAMPLES / "guest_beta.metta").read_text()
PRELUDE = "!(import! &self guest)\n"


def query(binary, path, source, expected):
    with TemporaryDirectory() as work:
        script = Path(work) / "query.metta"
        script.write_text(source)
        proc = subprocess.run([binary, "--quiet", "--lang", "relay", "--relay-text", "source", path,
                               script], cwd=ROOT, timeout=90, capture_output=True, text=True)
    if proc.returncode or proc.stderr or proc.stdout.splitlines() != expected:
        raise AssertionError((path, proc.returncode, proc.stderr[:250], expected, proc.stdout[:450]))


def compare(binary, full):
    images = verify_compile_and_signatures(binary)
    verify_execution_capture_and_replay(binary, images)
    verify_negatives_and_distinct_control(binary, images)
    positions = ROOT / "tests/gslt/Positions.module"
    names = ("ThreeSlots", "Renamed", "Nameless", "RetainedSpelling")
    captures = compile_sources(binary, [(n, positions, n) for n in names])
    assert set(captures) == set(names)
    for selected, code in captures.items():
        query(binary, positions, PRELUDE + f"""
!(let (Compiled $n $f $code) (guest:compile (document:text &source) "{selected}")
   (== $code {json.dumps(code)}))""", ["[True]"])
    for selected in ("Outside", "UnderMore", "WrongSort", "MissingCapture", "ConstantBody"):
        query(binary, positions, PRELUDE + f"""
!(case (guest:compile (document:text &source) "{selected}")
    (((Refused formation $_reason $_detail) refused) ($_ wrong)))""", ["[refused]"])
    for name, image in images.items():
        compare_guest(binary, GUEST, name, image)
    entries = [("Sealed", "Syntax", "relay/Sealed"), ("RequestReplay", "RequestReplay", "definitions/Relay")]
    if full:
        entries.extend((family if key == "Core" else key, key, f"relay/{family}")
                       for family, keys in MODULES.items() for key in keys)
    for profile, entry, path in entries:
        query(binary, ROOT / f"langdef/{path}.module", PRELUDE + f"""
!(import! &self theory)
!(let* (((Compiled $n $f $code) (guest:compile (document:text &source) "{entry}"))
        ((Declarations $_n $_f $meta) (guest:declarations (document:text &source) "{entry}")))
   (and (== $code (theory:program {profile} plain)) (== $meta (theory:text {profile}))))""", ["[True]"])
    return len(images) + len(captures) + len(entries)


def compare_guest(binary, document, name, image):
    query(binary, document, PRELUDE + f"""
!(let* (((Images $declarations $program $receiver) {image})
        ((Compiled $_n $_m $code) (guest:compile (document:text &source) "{name}"))
        ((Declarations $_k $_l $schema) (guest:declarations (document:text &source) "{name}")))
   (and (== $code $program) (== $schema $declarations)))""", ["[True]"])


def ordinary(binary):
    source = Path("langdef/definitions/Relay.module")
    document = ROOT / source
    images = compile_views(binary, [(name, source, name) for name in ("Ordinary", "ArgumentFirst")])
    for name, image in images.items():
        compare_guest(binary, document, name, image)
    program = (EXAMPLES / "own_programs.metta").read_text()
    query(binary, document, program, [
        "[(succ (succ (succ (succ zero))))]",
        "[(Observed (Answer (succ (succ (succ (succ zero)))) Start) True (Rejected article))]",
        "[(Pair zero zero), (Pair (succ zero) (succ zero))]",
        "[(Observed (Both (Answer (Pair zero zero) Start) (Answer (Pair (succ zero) (succ zero)) Start)) "
        "True (Rejected article))]",
        "[(Observed (Answer zero Start) True (Rejected article))]",
        "[(Observed (NoneLeft Start) True (Rejected article))]",
        "[(Observed (Answer (Held (Branch zero (Choose (Return True) (Return False)) Fail)) Start) "
        "True (Rejected article))]",
        "[(Untranslated (unfamiliar (succ zero)))]",
        "[(Resumed Wait (Answer (succ (succ zero)) (Read zero (succ zero) Start)) True)]",
        "[(Order 2 1 (Rejected article) True (Both (Answer (succ zero) Start) (Answer (succ zero) Start)))]",
        "[(Pair zero zero), (Pair zero (succ zero)), (Pair (succ zero) zero), "
        "(Pair (succ zero) (succ zero))]",
        "[(Pair zero zero), (Pair (succ zero) (succ zero))]",
        "[(Pair zero zero), (Pair (succ zero) (succ zero))]",
    ])
    prelude = program.split("; Read the definition")[0]
    tests = [
        ("(let $x zero (let $x (succ $x) (Pair $x (succ $x))))", "(Pair (succ zero) (succ (succ zero)))"),
        ("(App (App (fn f (fn x (f x))) (fn n (succ n))) zero)", "(succ zero)"),
        ("(App (App (fn x (fn y x)) (succ zero)) zero)", "(succ zero)"),
        ("(let $x zero (App (fn x (Pair x $x)) (succ zero)))", "(Pair (succ zero) zero)"),
        ("(if True zero (amb True False))", "zero"),
    ]
    calls = []
    expected = []
    for expr, result in tests:
        calls.extend([f"!{expr}", f"!(observe (guest:program (quote {expr})))"])
        expected.extend([f"[{result}]", f"[(Observed (Answer {result} Start) True (Rejected article))]"])
    for n in range(5):
        x = "(succ " * n + "zero" + ")" * n
        doubled = "(succ " * (2*n) + "zero" + ")" * (2*n)
        calls.append("!(observe (guest:invoke (quote (= (twice $n) "
                     f"(case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))) (quote {x})))")
        expected.append(f"[(Observed (Answer {doubled} Start) True (Rejected article))]")
    calls.extend([
        "!(car-atom (guest:program (quote (let $x $y (Pair $x $x)))))",
        "!(car-atom (guest:equation (quote (= (succ $x) zero))))",
        "!(car-atom (guest:equation (quote (= (f $x) (Pair $x $y)))))",
        "!(observe (guest:program (quote (case True ((zero zero) ((succ $x) $x))))))",
    ])
    expected.extend(["[Untranslated]"] * 3 + ["[(Observed (NoneLeft Start) True (Rejected article))]"])
    query(binary, document, prelude + "\n".join(calls), expected)


def workshop(binary):
    query(binary, GUEST, (EXAMPLES / "guest_workshop.metta").read_text(), [
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay Accepted) (After zero))]",
        "[(Review (SameRules False) (SameFields True) (Before (Pair zero zero)) "
        "(Replay (Rejected article)) (After (Pair zero (succ zero))))]",
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay (Rejected article)) (After zero))]",
        "[(Review (SameRules False) (SameFields True) (Before zero) (Replay Accepted) (After zero))]",
        '[(RouteSurvives "Plan")]',
    ])
    query(binary, GUEST, PRELUDE + """
!(let* (((Guest $stamp $syntax $ask) (guest:open (document:text &source) "FlagControl"))
        ($term (quote (Toggle Off (fn x (Toggle On (fn y (Emit x)))))))
        ((Inferred $id $answer $proof) ($ask (quote (Query Infer (runCmd $term) 60000))))
        ($ok ($ask (quote (Query (Replay $proof) $answer 60000)))))
   (Read (== $id $stamp) (index-atom $answer 2) (== $ok (Checked $stamp))
     ($ask (quote (Query (Replay $proof) (runCmd $term Off) 60000)))
     ($ask (quote (Query Check (valid Abort) 60000)))
     ($ask (quote (Query Check (runCmd $term) 60000)))
     ($ask (quote (Query Infer (runCmd $term On) 60000)))
     ($ask (quote (Query Check (wellCmd $open) 60000)))
     ($ask (quote (Query Infer (runCmd $term) 0)))
     ($ask (quote (Query Infer (runCmd $term) 1)))
     (car-atom ($ask (quote (Query Infer (runCmd Halt) 60000))))))
""", ["[(Read True On True (Rejected article) (Outside judgment) (Outside judgment) "
      "(Outside judgment) (Outside open) (Pending budget) (Pending search) NotDerived)]"])


def rewrites(binary):
    check(binary, BETA, "(Beta True (Rejected witness))")
    # A rewrite justified by a judgment returns the whole derivation.
    mixed = """Module Mixed { Theory Rules() {
      Types { T; }
      Terms { T ::= "Begin" | "End"; }
      Judgments { ready(T); }
      Inferences { Here: ready((Begin)); }
      Rewrites { Start: if ready(t) then t ~> End; }
    } }"""
    check(binary, PRELUDE + """
!(let* (((Guest $id $_ $ask) (guest:open SOURCE "Rules"))
        ((Guest $other $_1 $paths) (guest:paths SOURCE "Rules"))
        ($request (quote (Proof Find "T" Begin ~> End 60000)))
        ((Proved $key $w) ($ask $request)))
   (Result (== ($ask (quote (Proof (Replay $w) "T" Begin ~> End 60000))) (Checked $id))
           ($ask (quote (Proof (Replay $w) "T" End ~> Begin 60000)))
           (== ($paths $request) (Proved $key $w))
           (== ($paths (quote (Proof (Replay $w) "T" Begin ~> End 60000))) (Checked $id))
           ($paths (quote (Query Check (ready Begin) 60000)))))
""".replace("SOURCE", json.dumps(mixed)), "(Result True (Rejected witness) True True (Outside judgment))")
    check(binary, BETA.split("!(let*", 1)[0] + """
!(let* (((Guest $stamp $syntax $ask) (guest:open &language "Core"))
        ($from &src) ($to &result) ($other &capture)
        ((Proved $key $w) ($ask (quote (Proof Find "Expr" $from ~> $to 60000)))))
   (Results
     (car-atom ($ask (quote (Proof Find "Expr" $from ~> $other 60000))))
     ($ask (quote (Proof (Replay $w) "Expr" $from = $to 60000)))
     ($ask (quote (Proof (Replay $w) "Expr" One ~> $to 60000)))
     ($ask (quote (Proof (Replay $w) "Expr" $from ~> $to 1)))
     ($ask (quote (Proof Find "Expr" $from ~> $to 1)))
     ($ask (quote (Proof Find "Expr" $from other $to 60000)))
     ($ask (quote (Proof (Replay MadeUp) "Expr" $from ~> $to 60000)))
     (car-atom ($ask (quote (Proof Find "Expr" One ~>* One 500))))
     (car-atom ($ask (quote (Proof Find "Expr" One = One 500))))))
""", "(Results NotDerived (Rejected witness) (Rejected witness) (Pending replay) "
          "(Pending search) (Outside relation) (Outside witness) Proved Proved)")


def lexical_scopes(binary):
    # Each inner collection finishes before the lexical result returns.
    # The outer bag and the returned closure must keep their own bindings.
    check(binary, """
(= (work-repeat $n $carry)
   (foldl-atom (range-atom 0 $n) $carry $s $i
     (let (Saved $x $j) (car-atom (answers:values (reify (Saved $s $i)))) $x)))
!(let* (($external (reify (amb blue blue red)))
        ($key (work-repeat 4200 before)))
   (case (let $body (work-repeat 1000 after)
             (let $inside (answers:values (reify (amb next next previous)))
               (Product $body $inside)))
     (((Product $return $rest) (Result $key $return $rest (answers:values $external))))))
!(let $outside (work-repeat 4200 seed)
   (case (let $inside (work-repeat 1150 plum) (fn x (fn y (Pair x $inside))))
     (($value (Nested $outside (App (App $value red) blue))))))
!(let $outside (work-repeat 4200 held)
   (case (let $run (work-repeat 1000 red) (amb $run blue $run))
     (($value (Chosen $value $outside)))))
!(let $outside (work-repeat 4200 held)
   (case (let $run (work-repeat 1000 red) (empty))
     ((Empty (NoAnswers $outside)))))
!(let $outside (work-repeat 4200 held)
   (case (let $run (work-repeat 1000 same) (reify (amb $run $run different)))
     (($bag (answers:values $bag)))))
!(let $outside (work-repeat 4200 held)
   (case (let $run (work-repeat 1000 seen) (quote (Open $unbound)))
     (((Open $a) (get-metatype $a)))))
""", "(Result before after (next next previous) (blue blue red))",
          "(Nested seed (Pair red plum))", "(Chosen red held), (Chosen blue held), (Chosen red held)",
          "(NoAnswers held)", "(different same same)", "Variable")
    # Nested calls preserve unconsumed observations, outer collections,
    # and a value deliberately published before the result is returned.
    check(binary, """
(= (work-repeat $n $carry)
   (foldl-atom (range-atom 0 $n) $carry $s $i
     (let (Saved $x $j) (car-atom (answers:values (reify (Saved $s $i)))) $x)))
(= (nest $old $tag)
   (case (let* (($inner (reify (amb red red blue)))
                ($seed (work-repeat 1200 $tag)))
           (case (work-repeat 1400 (Token $seed))
             (((Token $value)
                (let* (($later (work-repeat 1100 green))
                       ($f (fn x (Pair x $value))))
                   (Selected (App $f $later) (answers:values $inner)))))))
     (((Selected $pair $inside)
        (Outer $pair $inside (answers:values $old))))))
!(let* (($bag (reify (amb left right left)))
        ($key (work-repeat 4800 signal)))
   (case (nest $bag $key)
     (((Outer $v $more $prior) (Verified $v $more $prior (answers:values $bag))))))
!(let* (($outside (work-repeat 4200 apple))
        ($bag (reify (amb first second))))
   (case (amb (nest $bag $outside) (nest $bag banana))
     (($result (Observed $outside $result)))))
!(let $outside (work-repeat 4200 original)
   (case (let $body (work-repeat 1300 held)
             (let $_ (bind! &written $body) (Published $outside)))
     (((Published $old) (Result $old &written)))))
""", "(Verified (Pair green signal) (blue red red) (left left right) (left left right))",
          "(Observed apple (Outer (Pair green apple) (blue red red) (first second))), "
          "(Observed apple (Outer (Pair green banana) (blue red red) (first second)))",
          "(Result original held)")
    # Exercise both sides of the short lexical slot buffer.
    for n in (2, 16, 17, 40):
        names = " ".join(f"$x{i}" for i in range(n))
        values = " ".join(map(str, range(n)))
        check(binary, f"""
(= (ends ({names} $x0)) ($x0 $x{n-1}))
!(ends ({values} 0))
!(ends ({values} 1))
""", f"(0 {n-1})", f"(ends ({values} 1))")


def issuance(binary):
    folder = ROOT / "tests/tcalc/modules/gslt"
    page = (folder / "RhoWithNew.module").read_text()
    imported = (folder / "Rho.module").read_text()
    request = ('(focus "Configuration" (e. ("Config" ("World0") '
               '("PNew" (k. ("POutput" k ("PZero")))))) (reply. (@ (answer (@apply reply unit)))))')
    for provider in ("FreshAtom", "Provide"):
        text = page.replace("FreshAtom", provider)
        wrong = text.replace(f"{provider}(world, _)", f"{provider}(_, world)")
        check(binary, PRELUDE + f"""
!(bind! &docs (("Rho.module" {json.dumps(imported)})))
!(let (Compiled $n $f $code) (guest:compile (Bundle {json.dumps(text)} &docs) "")
   (case (transform:outcomes (str:concat $code {json.dumps(request)}) "budget=1000,first=answer")
     ((($_ (selected (answer $value)) $_stats) $value)
      ($other $other))))
!(guest:compile (Bundle {json.dumps(wrong)} &docs) "")
""", '("Config" ("WorldExtend" ("World0") ν[0]) ("POutput" ν[0] ("PZero")))',
          f'(Refused formation "an issuer has one given world and one output" "{provider}")')


def instances(binary):
    # AB and AB2 are separate observations. Used as proofs of a premise
    # they establish the same intermediate B. Trans through C must survive
    # even though its endpoints and its rule name are identical.
    language = """Module Choices {
      Theory Main() {
        Types { T; }
        Terms {
          A . |- "A" : T;
          B . |- "B" : T;
          C . |- "C" : T;
        }
        Judgments { edge(T) -> (T); via(T) -> (T); local(T); }
        Inferences {
          AB . |- edge("A","B");
          AB2 . |- edge("A","B");
          AC . |- edge("A","C");
          BC . |- edge("B","C");
          CC . |- edge("C","C");
          Trans . x:T, y:T, z:T | edge(x,y), edge(y,z) |- via(x,z);
          Local . site1:T | fresh y:T in {with edge(site1,y) in { edge(site1,y) }} |- local(site1);
        }
      }
    }"""
    check(binary, PRELUDE + """
!(bind! &guest (guest:open PAGE "Main"))
(= (ask $q) (let (Guest $name $sig $k) &guest ($k $q)))
!(let* (($edges (answers:values (reify (ask (quote (Query Infer (edge A) 10000))))))
        ($vias (answers:values (reify (ask (quote (Query Infer (via A) 10000))))))
        ($ends (map-atom $vias (Inferred $id $q $proof) $q))
        ($choices (map-atom $vias (Inferred $id $q (ByProof $owner (via ($rule $left $right)) $values))
                    (car-atom $right)))
        ($replay (map-atom $vias (Inferred $id $q $proof)
                    (== (ask (quote (Query (Replay $proof) $q 10000))) (Checked $id)))))
   (Results (size-atom $edges) $ends (size-atom (unique-atom $choices)) $replay))
!(let* (((Evidence $id $q $proof $fields) (ask (quote (Query Explain (local A) 10000))))
        ((ByProof $owner (local ($rule $arg $scope)) $values) $proof)
        ($bad (quote (ByProof $owner (local ($rule $arg (x. (h. x)))) $values))))
   (Under (== (ask (quote (Query (Replay $proof) (local A) 10000))) (Checked $id))
          (ask (quote (Query (Replay $bad) (local A) 10000)))
          (ask (quote (Query (Replay $proof) (local B) 10000)))))
""".replace("PAGE", json.dumps(language)),
          "(Results 3 ((via A C) (via A C)) 2 (True True))",
          "(Under True (Rejected article) (Rejected article))")


def fields(binary):
    # The key is a binder domain, never the result sort of a recursive
    # position. Adding a key constructor must not create a third method.
    for extra in ("", 'Badge . |- "badge" : Key;'):
        source = """Module Locks { Theory Core() {
            Types { Expr; Key; }
            Terms { EXTRA Lit . |- "lit" : Expr;
                    Lock . ^x.p:[Key -> Expr] |- "lock" p : Expr; }
            Judgments { ok(Expr); }
            Inferences { LitOK . |- ok("Lit"); }
          } }""".replace("EXTRA", extra)
        check(binary, PRELUDE + """
!(import! &self derive)
!(import! &self routes)
!(import! &self mathematics)
!(bind! &m (mathematics:freeze))
!(let* (((Guest $id $v $ask) (guest:open SOURCE "Core"))
        ((Directions $m $l $r) (routes:directions $v () "Expr"))
        ((CheckedMethods $label $s $n) (derive:check &m $v () "Expr" $m $r))
        ($t (quote (Lock (fn x Lit))))
        ($i (derive:prove &m $v () "Expr" $m $r $t 90000)))
   (Methods $n (== (derive:replay &m $v () "Expr" $m $t $i 90000) (CheckedInstance $label $s))))
""".replace("SOURCE", json.dumps(source)), "(Methods 2 True)")

    check(binary, """!(import! &self syntax)
!(syntax:describe (quote (Vocabulary ((result-sort "One" "E") (infer Fake --- (root0 bad))))) ())
!(syntax:describe (quote (Vocabulary ((result-sort "One" "E") (congruence "One" 1 "E")))) ())
!(syntax:describe (quote (Vocabulary ((result-sort "One" "E") (congruence "One" 0 (Arrow "K" "E") (body "E"))))) ())
!(syntax:describe (quote (Vocabulary ((result-sort "One" "FieldStage")))) ())
!(syntax:describe (quote (Vocabulary ((result-sort "One" $s)))) ())
""", "(Outside declarations)", "(Outside signature)", "(Outside signature)",
          "(Outside signature)", "(Outside declarations)")


def documents(binary):
    interfaces = ROOT / "tests/gslt/Interfaces.module"
    accepted = {"Matched", "SameLaw", "Unaffected", "FullLaws", "SameFact"}
    rejected = {"WrongDomain", "DifferentLaw", "Shadowed", "GroundOnly", "MissingUnit", "OtherFact"}
    entries = sorted(accepted | rejected)
    jobs = "\n".join(f'''!(let (Book $pick) (guest:book (document:text &source))
    (Seen (car-atom ($pick (quote (Presentation "{name}"))))
          (car-atom ($pick (quote (Compile "{name}"))))))''' for name in entries)
    query(binary, interfaces, PRELUDE + jobs,
          ["[(Seen Presented Compiled)]" if name in accepted else "[(Seen Refused Refused)]"
           for name in entries])
    query(binary, ROOT / "examples/oslf/Lamp.module", PRELUDE + """
!(let* (((Book $pick) (guest:book (document:text &source)))
        ((Presented $name (language $label $sorts $_symbols $_laws $_rules) $_named)
         ($pick (quote (Presentation "Lamp")))))
   (Sorts (== $name $label) $sorts))""",
          ['[(Sorts True (LCons "Button" (LCons "Color" (LCons "Empty" LNil))))]'])
    check(binary, """!(import! &self langdef)
!(import! &self reader)
!(let* (($p (langdef:load-baked-parser "joined-parser"))
        ($answer (reader:unique $p "a")) ($_ (langdef:close-parser $p))) $answer)
""", "(Refused multiplicity 2)")
    base = """Module Toy { Theory Syntax() { Types { Expr; } Terms { One . |- "one" : Expr; Lam . ^x.t:[Expr -> Expr] |- "fn" t : Expr; } Judgments { same(Expr,Expr); } Inferences { Yes . x:Expr |- same(x,x); } } }"""
    use = 'import "base" as Base Module Combined { Theory Main() { Base.Syntax() } }'
    # The second port infers the omitted declaration. A third
    # argument still violates the declared arity.
    implicit = base.replace('same(x,x)', 'same(x,y)')
    explicit = implicit.replace('x:Expr |-', 'x:Expr, y:Expr |-')
    bad = base.replace('same(x,x)', 'same(x,y,x)')
    # Compilation solves a missing sort. Issuing a service from the
    # source requires the author to grant the wider relation explicitly.
    check(binary, PRELUDE + f'''
!(bind! &implicit {json.dumps(implicit)})
!(bind! &explicit {json.dumps(explicit)})
!(let (Compiled $n $f $text) (guest:compile &explicit "Syntax")
   (PairRule $n (== (guest:compile &explicit "Syntax") (guest:compile {json.dumps(base)} "Syntax"))
                (== (guest:compile &implicit "Syntax") (guest:compile &explicit "Syntax"))))
!(let (Book $ask) (guest:book &implicit)
   (map-atom (quote ((Open "Syntax") (Paths "Syntax") (Scoped "Syntax" ()) (Prepare "Syntax")
                     (Study "Syntax" "Expr" One ~> One))) $job
     (case ($ask $job)
       (((Rejected (ImplicitParameters $_waiting $_names)) Protected)
        ($other $other)))))
!(car-atom (guest:open (Bundle {json.dumps(use)} (("base" &implicit))) "Main"))
!(let* (((Guest $name $sig $ask) (guest:open &explicit "Syntax"))
        ($claim (quote (same One ("Lam" (fn x x))))))
   (== ($ask (quote (Query Check $claim 6000))) (Checked $name)))
!(guest:open (guest:compile &implicit "Syntax") "Syntax")
''', "(PairRule 1 False True)", "(Protected Protected Protected Protected Protected)", "Rejected", "True",
          "(Outside documents)")
    check(binary, PRELUDE + f"""
(= (first-two $r) (Tags (car-atom $r) (index-atom $r 1)))
!(bind! &base {json.dumps(base)})
!(bind! &use {json.dumps(use)})
!(== (guest:compile {json.dumps(implicit)} "Syntax")
     (guest:compile {json.dumps(explicit)} "Syntax"))
!(== (guest:compile (Bundle &use (("base" &base))) "Main") (guest:compile &base "Syntax"))
!(guest:compile (Bundle &use (("base" &base) ("base" &base))) "Main")
!(guest:compile (Bundle &use (("base" &self))) "Main")
!(guest:compile (Bundle &use (("bogus"))) "Main")
!(guest:compile (quote (Bundle "text" (($hole "text")))) "Main")
!(map-atom ((guest:compile &use "Main") (guest:compile &base "Missing")
           (guest:compile {json.dumps(bad)} "Syntax")
           (guest:compile (str:concat &base " trailing") "Syntax")
           (guest:compile "not-a-module" "Syntax"))
   $r (first-two $r))
""",
          "True", "True", "(Outside documents)", "(Outside open)", "(Outside documents)", "(Outside open)",
          "((Tags Refused formation) (Tags Refused formation) (Tags Refused formation) "
          "(Tags Refused parse) (Tags Refused parse))")


def exact_labels(binary):
    # Lam and Sort have special meanings on Relay's ordinary syntax.
    alias = """Module Alias {
 Theory TermsOf() {
  Types { Expr; }
  Terms {
    One . |- "one" : Expr;
    Lam . ^x.p:[Expr -> Expr] |- "fn" p : Expr;
    Sort . e:Expr |- "sort" e : Expr;
  }
  Judgments { copy(Expr) -> (Expr); }
  Inferences { Same . x:Expr |- copy(x,x); }
 }
}"""
    check(binary, PRELUDE + """
!(let* (((Guest $stamp $syntax $ask) (guest:open ALIAS "TermsOf"))
       ($t (quote ("Sort" ("Lam" (fn x x)))))
       ($answer ($ask (quote (Query Infer (copy $t) 20000)))))
   (case $answer
     (((Inferred $id (copy $s $r) $proof)
        (Result (== $s $r) $r (== ($ask (quote (Query (Replay $proof) (copy $t $r) 20000))) (Checked $stamp))))
      ($bad $bad))))
""".replace("ALIAS", json.dumps(alias)), '(Result True ("Sort" ("Lam" (Lam (idx 0)))) True)')


def repeated(binary):
    # Two independent rules return Blue. A set of answers would miss one.
    module = """Module Alternatives { Theory Replies() {
 Types { Value; }
 Terms { Blue . |- "blue" : Value; Rose . |- "rose" : Value; }
 Judgments { colour() -> (Value); }
 Inferences { B . |- colour("Blue"); R . |- colour("Rose"); B2 . |- colour("Blue"); }
} }"""
    source = PRELUDE + """
!(let (Guest $id $v $ask) (guest:open SOURCE "Replies")
  (case ($ask (quote (Query Infer (colour) 60000)))
   (((Inferred $name $claim $a)
     (let $review ($ask (quote (Query (Replay $a) $claim 60000)))
       (Choice (index-atom $claim 1) (car-atom (index-atom (index-atom $a 2) 1))
               (== $review (Checked $id)))))
    ($bad $bad))))
""".replace("SOURCE", json.dumps(module))
    [row] = run(binary, source)
    if sorted(row[1:-1].split(", ")) != ['(Choice Blue "proof:B" True)', '(Choice Blue "proof:B2" True)', '(Choice Rose "proof:R" True)']:
        raise AssertionError(row)


def scoped(binary):
    source = (EXAMPLES / "guest_scopes.metta").read_text()
    actual = run(binary, source + """
!(let* (((Book $b) (guest:book &letters))
        ((Guest $plain $v $raw) ($b (Open "Notes")))
        ((Guest $id $w $guard) &service)
        ((Proved $key $bad) ($raw (quote (Proof Find "Term" Ink ~>* Paper 60000))))
        ((Proved $current $good) ($guard (quote (Proof Find "Term" Ink ~>* Posted 60000)))))
   (Path (== $id $current)
      ($guard (quote (Proof (Replay $bad) "Term" Ink ~>* Paper 60000)))
      (== ($guard (quote (Proof (Replay $good) "Term" Ink ~>* Posted 60000))) (Checked $id))
      ($guard (quote (Proof (Replay $bad) "Term" Ink ~>* Posted 60000)))
      (car-atom ($guard (quote (Proof Find "Term" Ink ~>* Ink 60000))))
      (car-atom ($guard (quote (Proof Find "Term" Ink = Ink 60000))))))
!(let* (((Book $pick) (guest:book &letters))
        ((Guest $old $v $raw) ($pick (Open "Notes")))
        ((Guest $new $w $checked) ($pick (quote (Scoped "Notes" (("Seal" 0))))))
        ($x &outside) ($y &inside)
        ((Inferred $n $q $p) ($raw (quote (Query Infer (copy $x) 60000))))
        ((Inferred $m $z $r) ($raw (quote (Query Infer (copy $y) 60000))))
        ((Proved $k $u) ($raw (quote (Proof Find "Term" Ink ~> $x 60000)))))
   (Review (== $v $w) (== $old $new)
     (== ($raw (quote (Query (Replay $p) $q 60000))) (Checked $old))
     ($checked (quote (Query (Replay $p) $q 60000)))
     (== ($checked (quote (Query (Replay $r) $z 60000))) (Checked $new))
     ($checked (quote (Proof (Replay $u) "Term" Ink ~> $x 60000)))
     ($checked (quote (Proof Find "Term" $x ~>* $x 60000)))
     ($checked (quote (Query Check (copy Ink $x) 60000)))
     ($checked (quote (Query Explain (copy $x Ink) 60000)))
     ($checked (quote (Query Infer (copy $y) 1)))
     ($pick (quote (Scoped "Notes" (("Seal" 1)))))))
""")
    # Discovery order is not part of this guest's contract.
    letter = "(Letter (Seal (Abs (Lam (idx 0)))) True)"
    if (len(actual) != 8 or sorted(actual[0][1:-1].split(", ")) !=
            [letter, letter, '(Rejected (Scope write 1 "Term"))']
            or actual[1:] != [
                '[(Rejected (Scope copy 0 "Term"))]',
                '[(Rejected (Scope Proof 1 "Term"))]',
                "[True]",
                '[(Route ((Scope Path 1 "Term")) True)]', "[Proved]",
                '[(Path True (Rejected (Scope Path 1 "Term")) True (Rejected witness) Proved Proved)]',
                '[(Review True False True (Rejected (Scope copy 0 "Term")) True '
                '(Rejected (Scope Proof 1 "Term")) (Rejected (Scope Proof 0 "Term")) '
                '(Rejected (Scope copy 1 "Term")) (Rejected (Scope copy 0 "Term")) '
                '(Pending (Scope copy 0 "Term" search)) (Outside resets))]']):
        raise AssertionError(actual)

    # A revision introduces a direct route to the very same destination.
    # Replay of the old detour fails at its intermediate even though the
    # guest rulebook still validates the detour.
    letters = source.split("!(bind! &service", 1)[0]
    newer = letters.split("!(import! &self guest)", 1)[1].replace("&letters", "&newer").replace(
        "      Post .", r'      Print . |- \"Ink\" ~> \"Paper\";' + "\n      Post .")
    check(binary, letters + newer + """
!(let* (((Guest $a $left $before) (guest:open &letters "Notes"))
        ((Guest $b $right $bare) (guest:open &newer "Notes"))
        ((Guest $c $fields $ask) (guest:scoped &newer "Notes" (quote (("Seal" 0)))))
        ((Proved $old $via) ($before (quote (Proof Find "Term" Ink ~>* Paper 60000))))
        ((Proved $new $direct) ($ask (quote (Proof Find "Term" Ink ~>* Paper 60000)))))
   (Paths (== ($bare (quote (Proof (Replay $via) "Term" Ink ~>* Paper 60000))) (Checked $b))
          ($ask (quote (Proof (Replay $via) "Term" Ink ~>* Paper 60000)))
          (== ($ask (quote (Proof (Replay $direct) "Term" Ink ~>* Paper 60000))) (Checked $c))))
""", '(Paths True (Rejected (Scope Path 1 "Term")) True)')


def conversions(binary):
    language = """Module Eq { Theory Core() {
 Types { Term; }
 Terms {
   Ink . |- "ink" : Term;
   Paper . |- "paper" : Term;
   Posted . |- "posted" : Term;
   Abs . ^x.p:[Term -> Term] |- "abstract" p : Term;
   Seal . p:Term |- "seal" p : Term;
 }
 Equations {
   "Into" . |- "Ink" = "Abs"(^x."Seal"(x));
   "Out" . |- "Paper" = "Abs"(^x."Seal"(x));
   "Also" . |- "Paper" = "Posted";
 }
} }"""
    check(binary, PRELUDE + """
!(bind! &guest (guest:scoped TEXT "Core" (quote (("Seal" 0)))))
(= (ask $q) (let (Guest $id $v $f) &guest ($f $q)))
!(let (Search $status $why $work) (ask (quote (Proof Explore "Term" Ink = Paper 60000)))
   (Result (car-atom $status) $why))
!(car-atom (ask (quote (Proof Find "Term" Paper = Ink 60000))))
!(car-atom (ask (quote (Proof Find "Term" Posted = Paper 60000))))
""".replace("TEXT", json.dumps(language)), '(Result NotDerived (Avoided ((Scope Path 1 "Term"))))',
          "NotDerived", "Proved")


def retries(binary):
    # The two counterexamples have the same head, sort and path index.
    # The receiver must eliminate both terms, not that entire position.
    example = (EXAMPLES / "guest_scopes.metta").read_text()
    prefix = example.split("; Each occurrence", 1)[0].replace(
        "      Good .", r'''      Other . |- \"Ink\" ~> \"Abs\"(^t.\"Seal\"(t));
      Clean . |- \"Abs\"(^t.\"Seal\"(t)) ~> \"Paper\";
      Good .''')
    check(binary, prefix + """
!(let* (((Search (Proved $id $w) (Avoided $keys) (Work $n))
            (ask (quote (Proof Explore "Term" Ink ~>* Paper 60000))))
        ($short (- $n (// $n 5)))
        ((Search $miss (Avoided $why) (Work $actual))
            (ask (quote (Proof Explore "Term" Ink ~>* Paper $short))))
        ((Proved $found $same) (ask (quote (Proof Find "Term" Ink ~>* Paper $n)))))
   (Budget $keys (== $id $found) (== $same $w) $miss (== $why $keys) (<= $actual $short)
      (== (ask (quote (Proof (Replay $w) "Term" Ink ~>* Paper 60000))) (Checked $id))))
!(ask (quote (Proof Explore "Term" Ink ~>* Paper 0)))
!(ask (quote (Proof Explore "Term" Ink ~>* Paper -2)))
""", '(Budget ((Scope Path 1 "Term") (Scope Path 1 "Term")) True True '
         '(Pending search) True True True)', "(Pending budget)", "(Outside budget)")

    # Go around the obstacle with equations only, or with exactly one
    # rewrite after the two routes merge at an intermediate state.
    eq = """Module Routes { Theory Core() {
 Types { T; }
 Terms {
   A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; D . |- "d" : T;
   Abs . ^x.p:[T -> T] |- "abs" p : T; Seal . p:T |- "seal" p : T;
 }
 Equations {
   "Bad" . |- "A" = "Abs"(^x."Seal"(x));
   "Hide" . |- "Abs"(^x."Seal"(x)) = "C";
   "Go" . |- "A" = "B";
   "Join" . |- "B" = "C";
 }
 Rewrites { Finish . |- "C" ~> "D"; }
} }"""
    check(binary, PRELUDE + """
!(bind! &guest (guest:scoped TEXT "Core" (quote (("Seal" 0)))))
(= (ask $q) (let (Guest $id $v $f) &guest ($f $q)))
!(map-atom (quote ((A = C) (C = A) (A ~> D) (A ~>* D))) ($a $r $b)
   (let (Search (Proved $id $w) (Avoided $bad) (Work $n))
        (ask (quote (Proof Explore "T" $a $r $b 60000)))
      (Found (size-atom $bad)
             (== (ask (quote (Proof (Replay $w) "T" $a $r $b 60000))) (Checked $id)))))
""".replace("TEXT", json.dumps(eq)), "(" + " ".join(["(Found 1 True)"] * 4) + ")")


def study(binary):
    # The book owns the question. A pending turn can resume under
    # either policy without importing a caller's list of exclusions.
    letters = (EXAMPLES / "guest_scopes.metta").read_text().split("!(bind! &service", 1)[0]
    check(binary, letters + """
!(bind! &study
   (let (Book $select) (guest:book &letters)
     ($select (quote (Study "Notes" "Term" Ink ~>* Paper)))))
!(let* (((Study $start) &study)
        ((Pass (Proved $id $first) $k $r $l $cost $next)
           ($start (quote (Under () 60000))))
        ((Pass (Proved $new $second) $k2 $r2 $learned $cost2 $again)
           ($next (quote (Under (("Seal" 0)) 60000))))
        ((Pass (Proved $same $third) $kept $r3 $l3 $work $continue)
           ($again (quote (Under (("Seal" 0)) 60000))))
        ((Pass (Proved $original $fourth) $k4 $removed $l4 $work2 $end)
           ($continue (quote (Under () 60000)))))
   (Change (== $id $original) (== $first $second) $learned
           (== $second $third) $kept $work (== $third $fourth) $removed $work2))

; Fork a pending investigation at a small discovery budget. The first
; branch still rejects the captured letter. The second permits it again.
!(let* (((Study $ask) &study)
        ((Pass (Proved $key $w) $_k $_r $_l (Work $whole) $_end)
          ($ask (quote (Under (("Seal" 0)) 60000))))
        ($short (- $whole 1))
        ((Pass $outcome $k $r $l $n $fork) ($ask (quote (Under (("Seal" 0)) $short))))
        ((Pass (Proved $a $via) $kept $r2 $l2 $n2 $done)
           ($fork (quote (Under (("Seal" 0)) 60000))))
        ((Pass (Proved $b $other) $k3 $removed $l3 $n3 $revised)
           ($fork (quote (Under () 60000)))))
   (Fork $outcome $l $kept $removed (== $via $other)))
!(let (Study $start) &study
   (Check ($start (quote (Under (("Bogus" 0)) 60000)))
          ($start (quote (Under () 0)))
          ($start (quote (Under () -1)))
          ($start (quote (Under $open 60000)))
          ($start (quote (Under () 60000 (Avoided ()))))
          ($start (quote (Assume (Avoided ()))))))
!(let (Guest $id $v $ask) (guest:scoped &letters "Notes" (quote (("Seal" 0))))
    (Requests ($ask (quote (Study "Notes" "Term" Ink ~>* Paper)))
              ($ask (quote (Under () 60000)))))
""", "(Change True False (Learned 1) True (Kept 1) (Work 0) True (Removed 1) (Work 0))",
          "(Fork (Pending search) (Learned 1) (Kept 1) (Removed 1) False)",
          "(Check (Outside resets) (Pending budget) (Outside budget) (Outside open) "
          "(Outside advances) (Outside request))",
          "(Requests (Outside request) (Outside request))")

    # Partition one discovery allowance at every cursor advance. A
    # continuation is persistent: asking twice must not consume its seed.
    check(binary, letters + """
(= (finish (Pass (Pending frontier) $k $r $l $n $next) $step)
   (finish ($next (Advance $step)) $step))
(= (finish (Pass (Proved $key $w) $k $r $l $n $next) $step) (Found $key $w $n))
(= (finish (Pass (Pending search) $k $r $l $n $next) $step) (Cut $n))
!(bind! &study
   (let (Book $select) (guest:book &letters)
     ($select (quote (Study "Notes" "Term" Ink ~>* Paper)))))
!(let* (((Study $start) &study)
        ($q (quote (("Seal" 0))))
        ((Pass (Pending frontier) $k $r $l $n $fork) ($start (quote (Under $q 60000 1))))
        ($view ($fork View))
        ($one (finish ($fork (Advance 1)) 1))
        ($two (finish ($fork (Advance 2)) 2))
        ($whole (finish ($start (quote (Under $q 60000))) 1))
        ($new (finish ($fork (Under () 60000 1)) 1))
        ($free (finish ($start (Under () 60000)) 1)))
   (Sliced (== $one $whole) (== $two $whole) (== ($fork View) $view)
           (== $new $free) (== $one $free)
           ($fork (Advance -1)) ($fork (quote (Advance $open)))))
!(let* (((Study $start) &study)
        ($q (quote (("Seal" 0)))))
  (map-atom (quote (0 1 2 3 4 5 6 9)) $n
    (== (finish ($start (quote (Under $q 96 $n))) 2)
        (finish ($start (quote (Under $q 96))) 2))))
""", "(Sliced True True True True False (Outside advances) (Outside open))",
          "(True True True True True True True True)")

    # Remove the alternative rule. Only the captured route remains.
    # An unreviewed stale exclusion would give a false negative after relaxation.
    single = "\n".join(line for line in letters.splitlines() if not line.strip().startswith("Save ."))
    check(binary, single + """
!(let* (((Book $b) (guest:book &letters))
        ((Study $s) ($b (quote (Study "Notes" "Term" Ink ~>* Paper))))
        ((Pass (NotDerived $id) $k $r $l $n $fork)
           ($s (quote (Under (("Seal" 0)) 60000))))
        ((Pass (NotDerived $other) $k2 $r2 $l2 $n2 $done)
           ($fork (quote (Under (("Seal" 0) ("Abs" 0)) 60000))))
        ((Pass (Proved $rev $w) $k3 $r3 $l3 $n3 $again)
           ($done (quote (Under (("Abs" 0)) 60000))))
        ((Guest $key $v $ask) ($b (quote (Scoped "Notes" (("Abs" 0)))))))
   (Retry $l $k2 $l2 $r3 (== $key $rev)
       (== ($ask (quote (Proof (Replay $w) "Term" Ink ~>* Paper 60000))) (Checked $key))))
""", "(Retry (Learned 1) (Kept 1) (Learned 0) (Removed 1) True True)")


def simultaneous(binary):
    lang = """Module MultiCall { Theory Core() {
          Types { Expr; }
          Terms {
            Zero . |- "zero" : Expr;
            Pair . a:Expr, b:Expr |- "pair" a b : Expr;
          }
          Judgments { take2(Expr -> Expr -> Expr); }
          Inferences {
            CallMulti . |- take2(^[x, y]."Pair"(x, y));
          }
        } }"""
    check(binary, PRELUDE + """
!(bind! &lang LANG)
!(let* (((Guest $stamp $syntax $ask) (guest:scoped &lang "Core" ()))
        ($t (quote (fn a (fn b (Pair a b)))))
        ($swap (quote (fn a (fn b (Pair b a))))))
    (Cases (== ($ask (quote (Query Check (take2 $t) 60000))) (Checked $stamp))
           (== ($ask (quote (Query Check (take2 $swap) 60000))) (NotDerived $stamp))
           ($ask (quote (Query Check (take2 (fn x x)) 60000)))))
""".replace("LANG", json.dumps(lang)),
          '(Cases True True (Rejected (Scope take2 0 (Arrow "Expr" (Arrow "Expr" "Expr")))))')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--all-profiles", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    documents(binary)
    lexical_scopes(binary)
    issuance(binary)
    instances(binary)
    fields(binary)
    exact_labels(binary)
    repeated(binary)
    scoped(binary)
    conversions(binary)
    retries(binary)
    study(binary)
    simultaneous(binary)
    rewrites(binary)
    ordinary(binary)
    workshop(binary)
    total = compare(binary, args.all_profiles) + 2
    print(f"PASS: in-memory GSLT, {total} exact compiler comparisons, scoped steps and revised judgments")


if __name__ == "__main__":
    main()
