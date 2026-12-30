"""Exercise interpretation at arbitrary sort arguments and collection remainders."""

import json
from pathlib import Path

from check_contextual_gslt import run
from check_modal import Query
from guest_derivations import forms


def check_sort_annotations(batch, work):
    def source(name, variable):
        path = work / name
        path.write_text('''Module Lexical {
  Theory Source() {
    Types { Pair(A,B); }
    Terms { Make[@,Y] . X:@, y:Y |- "make" X y : Pair(@,Y); }
  }
  Theory Target() {
    Types { Pair(A,B); }
    Terms { Build[U,V] . u:U, v:V |- "build" u v : Pair(U,V); }
  }
  theory Source()
}
'''.replace("@", variable))
        return json.dumps(str(path))

    same = source("Collision.module", "X")
    suffix = source("AuthoredSuffix.module", "X_")

    def check(file, sort):
        template = json.dumps(f'"Build"[{sort},Y](X,y)')
        return f'''!(case (gslt:check-transform-map ({file} "Source") ({same} "Target") LNil
     (interpret (sorts) (operators ("Make" {template})) (judgments)) "budget=32000")
     (((TheoryMapWitnesses $_ $_ $_ $_) (map-ok)) ($err $err)))'''

    requests = [f'!(== (gslt:map-theory {same} "Source" LNil) (gslt:map-theory {suffix} "Source" LNil))']
    requests += [check(file, name) for file in (same, suffix) for name in ("X", "X_")]
    rows = batch("sort-annotations", requests)
    assert rows == ["true", "(map-ok)", '(gslt:invalid "unknown sort in a scheme" "X_")',
                    '(gslt:invalid "unknown sort in a scheme" "X")', "(map-ok)"], rows
    def behavior(file, sort):
        template = json.dumps(f'"Build"[{sort},Y](X,y)')
        return f'''!(case (bs:validate-hop (stage {file} "Source")
          (to (stage {same} "Target") (on ("Make")
            (interpret (sorts) (operators ("Make" {template})) (judgments)))) LNil 32000)
          (((Ok $_) (map-ok)) ($err $err)))'''

    observed = batch("behavior-annotations", [
        behavior(file, name) for file in (same, suffix) for name in ("X", "X_")])
    assert observed == rows[1:], observed
    print("Identical elaborated stages distinguished both authored sort scopes and rejected both crossed readings.")


def check_binder_images(batch, work):
    # The source body can use either binder. A single closed object
    # would make reversal, repetition and weakening indistinguishable.
    path = work / "Spines.module"
    path.write_text('''Module Spines {
  Theory Signature() {
    Types { Key; Expr; }
    Terms {
      Pair . a:Key, b:Key |- "pair" a b : Expr;
      Many . ^[xs].body:[Key* -> Expr] |- "many" body : Expr;
      Block . ^[].body:[Key* -> Expr] |- "block" body : Expr;
      Mid . ^[].body:[Key* -> Expr] |- "mid" body : Expr;
      Outer . ^x.body:[Key -> Expr] |- "outer" body : Expr;
      Inner . ^x.body:[Key -> Expr] |- "inner" body : Expr;
      Out . ^x.body:[Key -> Expr] |- "out" body : Expr;
    }
  }
  Theory Swap() { Signature() Rewrites {
    Flip . p:Expr |- "Many"(^[u,v].p) ~> "Block"(^[v,u].p);
  } }
  Theory Keep() { Signature() Rewrites {
    Same . p:Expr |- "Many"(^[u,v].p) ~> "Block"(^[u,v].p);
  } }
  Theory Drop() { Signature() Rewrites {
    First . f:Key -> Expr |- "Many"(^[u,v].?f[u]) ~> "Block"(^[v,u].?f[u]);
  } }
  Theory Repeat() { Signature() Rewrites {
    Twice . f:Key -> Key -> Expr |- "Many"(^[u,v].?f[u,v]) ~> "Block"(^[u,v].?f[u,u]);
  } }
  Theory Nested() { Signature() Rewrites {
    Flip . p:Expr |- "Outer"(^x."Inner"(^y.p)) ~> "Out"(^y."Inner"(^x.p));
  } }
  Theory Ordered() { Signature() Rewrites {
    Same . p:Expr |- "Outer"(^x."Inner"(^y.p)) ~> "Out"(^x."Inner"(^y.p));
  } }
  Theory Exchange() { Signature() Equations {
    Flip . p:Expr |- "Outer"(^x."Inner"(^y.p)) = "Out"(^y."Inner"(^x.p));
  } }
  Theory Fixed() { Signature() Equations {
    Same . p:Expr |- "Outer"(^x."Inner"(^y.p)) = "Out"(^x."Inner"(^y.p));
  } }
  Theory Added() { Swap() Terms { Extra . |- "extra" : Expr; } }
  Theory Indirect() { Signature() Rewrites {
    Begin . p:Expr |- "Many"(^[x,y].p) ~> "Mid"(^[x,y].p);
    End . p:Expr |- "Mid"(^[x,y].p) ~> "Block"(^[y,x].p);
  } }
  theory Swap()
}
''')
    file = json.dumps(str(path))

    def image(mode, src, dst):
        return (f'(gslt:check-transform-map-in {mode} ({file} "{src}") ({file} "{dst}") LNil '
                '(interpret (sorts) (operators) (judgments)) "budget=32000")')

    pairs = [("Swap", "Keep"), ("Swap", "Drop"), ("Swap", "Repeat"),
             ("Nested", "Ordered"), ("Exchange", "Fixed")]
    trials = [(mode, src, dst) for mode in ("steps", "paths") for src, dst in pairs]
    rows = batch("wrong-spines", [
        f'!(case {image(*t)} (((TheoryMapWitnesses $_ $_ $_ $_) (map-ok)) ($err $err)))' for t in trials])
    for trial, row in zip(trials, rows, strict=True):
        assert row.startswith('(gslt:invalid "the target cannot derive ') and row.endswith('"Flip")'), (trial, row)

    before = '("Many" (@bind 2 (lam (lam ("Pair" ^1 ^0)))))'
    after = '("Block" (@bind 2 (lam (lam ("Pair" ^0 ^1)))))'
    claim = f'(prove "Expr" {before} ~> {after} (witness (rewrite "Flip" (at) {after})))'
    results = batch("correct-spines", [
        f'''!(case {image("(receipts paths)", "Swap", dest)}
          (((TheoryMapWitnesses $a $b $c $d)
            (gslt:transport-theory-path (TheoryMapWitnesses $a $b $c $d) {claim} "budget=32000"))
           ($err $err)))''' for dest in ("Added", "Indirect")])
    for row, labels in zip(results, (('"Flip"',), ('"Begin"', '"End"')), strict=True):
        assert row.startswith(f'(Transported (prove "Expr" {before} ~>* {after} '), row
        assert row.count("(rewrite ") == len(labels) and all(label in row for label in labels), row
    print(f"Refused {len(trials)} incorrect binder actions and replayed direct and two-step images.")


def check_indexed_premise(batch, work):
    # The formal is shared by the result sort, both endpoints, the
    # value parameter's domain, and the relation supplied by the caller.
    source = work / "IndexedPremises.module"
    source.write_text('''Module Polymorphic {
  Theory Sig() {
    Types { T; Box(A); }
    Terms {
      A . |- "a" : T;
      Gate[X] . value:X |- "gate" value : Box(X);
      Mid[X] . value:X |- "mid" value : Box(X);
      Done[X] . value:X |- "done" value : Box(X);
    }
  }
  Theory Source() {
    Sig()
    Rewrites { Start[X] . value:X | "Allowed"(value) |- "Gate"(value) ~> "Done"(value); }
  }
  Theory Target() {
    Sig()
    Rewrites {
       Open[X] . value:X | "Allowed"(value) |- "Gate"(value) ~> "Mid"(value);
       Finish[X] . value:X |- "Mid"(value) ~> "Done"(value);
    }
  }
  theory Source()
}''')
    path = json.dumps(str(source))
    command = f'''!(let* (($m (gslt:check-inference-path-map ({path} "Source") ({path} "Target") LNil
                        (interpret (sorts) (operators) (judgments)) "budget=32000"))
        ((TheoryMapWitnesses (MapSource $_ $s $_ $_ $_) $t $_ $_) $m)
        ($env (relations (relation-table "Allowed" (sorts ("T")) (tuple ("A")))))
        ((Ok $from) (gslt:relation-environment $s $env))
        ((Ok $to) (gslt:relation-environment $t $env))
        ($type ("Box" ("T")))
        ($x ("Gate" ("T") ("A")))
        ($y ("Done" ("T") ("A")))
        (($w (proof proved (work $_))) (gslt:run-stage-goal $from (prove $type $x ~> $y) "budget=32000"))
        (($v (proof proved (work $_))) (gslt:run-stage-goal $to (prove $type $x ~>* $y) "budget=32000"))
        ($sent (gslt:transport-theory-path-in $m (prove $type $x ~> $y $w) $env $env "budget=32000")))
   (received (== $sent (Transported (prove $type $x ~>* $y $v))) $v))'''
    [row] = batch("indexed-premise", [command])
    assert row.startswith("(received true ") and row.count("(rewrite ") == 2, row
    assert '(fact "Allowed" (sorts "T")' in row, row
    print("A polymorphic conditional rewrite carried its argument sort through two target steps.")


def check_sort_images(batch, products, work):
    def mapping(sorts, operators):
        heads = " ".join(f'("{name}" {json.dumps(body)})' for name, body in operators.items())
        return f'(interpret (sorts {sorts}) (operators {heads}) (judgments))'

    def check(file, source, target, image, *, receipts=False):
        reader = "gslt:check-inference-map" if receipts else "gslt:check-transform-map"
        return f'({reader} ({file} "{source}") ({file} "{target}") LNil {image} "budget=32000")'

    sorts = '("Expr" "Val") ("Exprs" "Vals") ("Pair" "Couple")'
    terms = {"Mk": '"Build"(a,b)', "Fst": '"Left"(p)'}
    explicit = {
        "Expr": '"Val"()', "Exprs": '"Vals"()', "Pair": '"Couple"(A,B)',
        "Mk": '"Build"(A,B,a,b)', "Fst": '"Left"(A,B,p)',
    }
    automatic = mapping(sorts, terms)
    direct = check(products, "General", "Renamed", automatic, receipts=True)
    # A and B have different instances. Compare the entire receiving
    # primitive proof with a fresh computation at that stage.
    left = '("Fst" ("Expr") ("Exprs") ("Mk" ("Expr") ("Exprs") ("Atom") ("Nil")))'
    right = '("Left" ("Val") ("Vals") ("Build" ("Val") ("Vals") ("Atom") ("Nil")))'
    actual = f'''!(let* (((TheoryMapWitnesses $data $t $observer $proofs) {direct})
         ((MapSource $map $s $_ $_ $_) $data)
         (($before (proof proved (work $_)))
          (gslt:run-stage-goal $s (prove "Expr" {left} ~> ("Atom")) "budget=32000"))
         (($after (proof proved (work $_)))
          (gslt:run-stage-goal $t (prove "Val" {right} ~> ("Atom")) "budget=32000"))
         ($carried (gslt:transport-theory-path (TheoryMapWitnesses $data $t $observer $proofs)
                     (prove "Expr" {left} ~> ("Atom") $before) "budget=32000")))
     (same-step (== $carried (Transported (prove "Val" {right} ~>* ("Atom")
                  (witness (prove "Val" {right} ~> ("Atom") $after))))) $after))'''
    canonical = f'''!(let* (($s (gslt:map-reading {products} "General" LNil))
         ($t (gslt:map-theory {products} "Renamed" LNil))
         ((Ok $auto $j) (gslt:read-interpretation $s $t {automatic}))
         ((Ok $manual $k) (gslt:read-interpretation $s $t {mapping(sorts, explicit)})))
     (== (Ok $auto $j) (Ok $manual $k)))'''
    # Path mode instantiates sort codes inside the proof as well as at
    # its outer boundary. Replay the very same signed observation.
    src = f'(at (stage {products} "General") "Expr" {left})'
    dst = f'(at (stage {products} "Renamed") "Val" {right})'
    route = f'(via (to (stage {products} "Renamed") {automatic}))'
    [first, direct_answer] = batch("sort-queries", [
        Query(point, "(dia top)", work=23000).ask() for point in (src, dst)])
    [sent] = batch("sort-route", [
        f"!(gslt:transport-transform-modal {route} declared {src} (dia top) {first} LNil 31000)"])
    assert sent == direct_answer and sent.startswith("(modal yes ") and '"Select"' in sent, sent

    # The operation Pair and family Pair have separate meanings. Sort
    # is also taken, and the term parameter X shadows the sort name X.
    overloaded = work / "Overloaded.module"
    overloaded.write_text('''Module SortMap {
  Theory Over() {
    Types { Sort; Pair(X,Y); Base; }
    Terms {
      Sort . |- "sort" : Sort;
      Pair . |- "pair" : Base;
      Make[X,Y] . X:X, y:Y |- "make" X y : Pair(X,Y);
      Twin[T] . |- "twin" : Pair(T,T);
      Section[U,V] . x:U, ^i.f:[U -> V] |- "section" x f : V;
      Un[X,Y] . p:Pair(X,Y) |- "un" p : X;
    }
  }
  Theory Plain() {
    Types { Kind; Couple(A,B); Val; }
    Terms {
      K . |- "k" : Kind;
      Atom . |- "a" : Val;
      Build[A,B] . x:A, y:B |- "build" x y : Couple(A,B);
      Double[A] . |- "double" : Couple(A,A);
      Lift[A,B] . a:A, ^j.g:[A -> B] |- "lift" a g : B;
      Left[A,B] . p:Couple(A,B) |- "left" p : A;
    }
  }
  theory Over()
}
''')
    location = json.dumps(str(overloaded))
    aliases = '("Sort" "Kind") ("Base" "Val") ("Pair" "Couple")'
    bodies = {"Sort": '"K"()', "Pair": '"Atom"()', "Make": '"Build"(X,y)', "Un": '"Left"(p)',
              "Twin": '"Double"()', "Section": '"Lift"(x,^i.?f[i])'}
    over = check(location, "Over", "Plain", mapping(aliases, bodies))
    cases = [
        (sorts.replace("Couple", "Val"), terms, "a sort image must preserve its arity"),
        (sorts, {**explicit, "Pair": '"Couple"(B,A)'}, "a sort constructor image must agree with the sort map"),
        (sorts, {**explicit, "Pair": '"Couple"(A,A)'}, "a sort constructor image must agree with the sort map"),
        (sorts, {**explicit, "Pair": '"Couple"(X,Y)'}, "a notation name needs a formal"),
        (sorts, {**explicit, "Pair": '"Couple"(a2,a1)'}, "a notation name needs a formal"),
        (sorts, {**terms, "Mk": '"Build"(b,a)'}, "incompatible sorts"),
        (sorts, {**terms, "Mk": '"Build"(a)'}, "missing constructor argument"),
        (sorts, {**terms, "Mk": '"Build"[B,A](a,b)'}, "incompatible sorts"),
    ]
    failed = [check(products, "General", "Renamed", mapping(pair, ops)) for pair, ops, _ in cases]
    expected = [reason for _, _, reason in cases]
    failed.append(check(location, "Over", "Plain", mapping(aliases, {k: v for k, v in bodies.items() if k != "Pair"})))
    expected.append("an operation image has the wrong type")
    failed.append(check(location, "Over", "Plain", mapping(aliases.replace('"Pair"', '"Pair_"'), bodies)))
    expected.append("an image needs a source and target declaration")
    calls = [canonical, actual, f'!(case {over} (((TheoryMapWitnesses $_ $_ $_ $_) (map-ok)) ($err $err)))']
    equal, move, extra, *answers = batch("sort-images", calls + ["!" + term for term in failed])
    assert equal == "true" and extra == "(map-ok)", (equal, extra)
    assert move == '(same-step true (witness (rewrite "Select" (at) ("Atom"))))', move
    for result, reason in zip(answers, expected, strict=True):
        assert result.startswith(f'(gslt:invalid "{reason}" '), (result, reason)
    print(f"Checked induced sort actions, an overloaded signature, exact concrete transport and {len(failed)} refusals.")


def check_schemas(binary, library, work):
    here = Path(__file__).resolve().parent
    service = here.parents[1] / "lib/tcalc_gslt_modal_maps.metta"
    products = json.dumps(str(here / "parameter_maps.module"))
    sorts = json.dumps(str(library / "examples/SortParameters.module"))
    bags = json.dumps(str(library / "module/CollectionPetri.module"))
    setup = f'''!(import! &self {json.dumps(str(service))})
(= (schema:identity) (interpret (sorts) (operators) (judgments)))
(= (schema:map $mode $src $dst)
   (case (gslt:check-transform-map-in $mode $src $dst LNil (schema:identity) "budget=25000")
     (((TheoryMapWitnesses $_ $_ $_ $_) (map-ok))
      ($bad $bad))))
(= (schema:stage $i $f $t) (stage-at $i (stage $f $t)))
(= (schema:route $f $t) (via (to (schema:stage 2 $f $t) (schema:identity))))
'''

    def batch(label, calls):
        driver = work / f"schema-{label}.metta"
        driver.write_text(setup + "\n".join(calls) + "\n")
        loaded, *answers = run(binary, driver).splitlines()
        assert loaded == "true" and len(answers) == len(calls), (label, answers)
        return answers

    check_indexed_premise(batch, work)
    check_binder_images(batch, work)
    check_sort_annotations(batch, work)
    check_sort_images(batch, products, work)

    # Tests at Expr alone would allow a map fixing one or both parameters.
    targets = ("General", "WithAlias", "OneType", "HalfOpen", "Wrong", "TwoStep")
    maps = [(kind, target) for kind in ("steps", "paths") for target in targets]
    requests = [f'!(schema:map {kind} ({products} "General") ({products} "{target}"))'
                for kind, target in maps]
    responses = batch("maps", requests)
    for (kind, target), result in zip(maps, responses, strict=True):
        if target in ("General", "WithAlias") or (kind, target) == ("paths", "TwoStep"):
            assert result == "(map-ok)", (kind, target, result)
        else:
            why = "one step for the rewrite" if kind == "steps" else "a path for the rewrite"
            assert result == f'(gslt:invalid "the target cannot derive {why}" "First")', (kind, target, result)

    # Distinct stage indices force transport to issue and replay the proof.
    # The source contains both a sort and an operand spelled A.
    examples = [
        (sorts, "Families", '"Expr"',
         '("Fst" ("Expr") ("Exprs") ("pr.mk" ("Expr") ("Exprs") ("Atom") ("Nil")))', "First"),
        (sorts, "Families", '"Exprs"',
         '("Fst" ("Exprs") ("Expr") ("pr.mk" ("Exprs") ("Expr") ("Nil") ("Atom")))', "First"),
        (sorts, "Families", '("Pair" ("Pair" ("Expr") ("Exprs")) ("Pair" ("Exprs") ("Expr")))',
         '("Both" ("Expr") ("Exprs") ("Atom") ("Nil"))', "Mirror"),
        (sorts, "Families", '"Exprs"', '("Bind" ("Expr") ("Exprs") ("Atom") (x. ("Nil")))', "Open"),
        (bags, "Markings", '"Marking"', '("MarkingBag" ("B") ("A") ("A") ("D"))', "ConsumeAB"),
        (bags, "Markings", '"Marking"', '("MarkingBag" ("C") ("C"))', "RecycleC"),
    ]

    def questions(i):
        return [Query(f'(at (schema:stage {i} {path} "{name}") {sort} {subject})', "(dia top)", work=23000)
                for path, name, sort, subject, _ in examples]

    inputs, outputs = questions(1), questions(2)
    original = batch("original", [q.ask() for q in inputs])
    moved = batch("moved", [
        f'!(gslt:transport-transform-modal (schema:route {path} "{name}") declared {q.point} '
        f'{q.formula} {proof} LNil 31000)'
        for (path, name, *_), q, proof in zip(examples, inputs, original, strict=True)])
    direct = batch("direct", [q.ask() for q in outputs])
    for (_, _, _, _, rule), image, answer in zip(examples, moved, direct, strict=True):
        [observation] = forms(answer)
        assert image == answer and observation[:2] == ("modal", "yes"), (rule, image, answer)
        witness, proof, tail = observation[3]
        assert (witness, proof[0], tail) == ("witness", "prove", "top"), image
        recorded, steps = proof[-1]
        assert (recorded, steps[0]) == ("recorded", "steps"), image
        assert any(step[1] == json.dumps(rule) for step in steps[1:]), image
    print(f"Checked {len(maps)} sort interpretations and matched {len(moved)} transported proofs to direct answers.")
