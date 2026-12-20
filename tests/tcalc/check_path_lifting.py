"""Lift cited paths through non-linear and unordered contexts."""

import json

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import execute


def check_path_lifting(binary, work, opening):
    module = work / "PathLifting.module"
    module.write_text('''Module PathLifting {
  Theory Common() {
    Types { T; G; S; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Mid . |- "mid" : T;
      Wrap . x:T |- "wrap" x : T;
      Via . x:T |- "via" x : T;
      Fork . x:T, y:T |- "fork" x y : T;
      Bag . xs:HashBag(T) |- "{" xs sep(",") "}" : G;
      Union . xs:HashSet(T) |- "#{" xs sep(",") "}" : G;
      Box . ^v.f:[T -> G] |- "box" f : S;
    }
    Judgments { ok(T); }
    Inferences { OkA . |- ok("A"()); }
  }
  Theory Contexts() {
    Common()
    Rewrites {
      Under : if p ~> q then "Box"(^.p) ~> "Box"(^.q);
      Member : if p ~> q then "Bag"({p, ...r}) ~> "Bag"({q, ...r});
      Distinct : if p ~> q then "Union"(#{p, ...r}) ~> "Union"(#{q, ...r});
      Both . x:T, y:T | x ~> y |- "Fork"(x,x) ~> "Fork"(y,y);
    }
  }
  Theory One() {
    Contexts()
    Rewrites { Start . |- "A"() ~> "B"(); Open . x:T |- "Wrap"(x) ~> x; }
  }
  Theory Two() {
    Contexts()
    Rewrites {
      First . |- "A"() ~> "Mid"();
      Last . |- "Mid"() ~> "B"();
      Enter . x:T |- "Wrap"(x) ~> "Via"(x);
      Exit . x:T |- "Via"(x) ~> x;
    }
  }
  Theory Converted() {
    Contexts()
    Equations { Help . |- "Mid"() = "A"(); }
    Rewrites { Last . |- "Mid"() ~> "B"(); Open . x:T |- "Wrap"(x) ~> x; }
  }
  Theory Crossed() {
    Contexts()
    Types { U; }
    Terms { Other . |- "other" : U; }
    Rewrites {
      First . |- "A"() ~> "Other"();
      Last . |- "Other"() ~> "B"();
      Open . x:T |- "Wrap"(x) ~> x;
    }
  }
  Theory Side(base:Common) {
    base
    Rewrites { Partial . x:T, y:T | x ~> y, ok(x) |- "Wrap"(x) ~> "Wrap"(y); }
  }
  Theory Narrow(base:Common) {
    base
    Rewrites { Partial . x:T | x ~> "B"() |- "Wrap"(x) ~> "Wrap"("B"()); }
  }
  Theory SideOne() { Side(One()) }
  Theory SideTwo() { Side(Two()) }
  Theory NarrowOne() { Narrow(One()) }
  Theory NarrowTwo() { Narrow(Two()) }
  theory One()
}
''')
    file = json.dumps(str(module))
    setup = f'''{opening}
(= (example:move $a $b)
   (gslt:check-transform-path-map ({file} $a) ({file} $b) LNil
     (interpret (sorts) (operators) (judgments)) "budget=60000"))
'''

    def batch(name, calls):
        path = work / f"lift-{name}.metta"
        path.write_text(setup + "\n".join(calls) + "\n")
        loaded, *answers = run(binary, path).splitlines()
        assert loaded == "true" and len(answers) == len(calls), (name, answers)
        return answers

    programs = {key: work / f"lift-{key}.tcalc" for key in ("One", "Two", "Converted")}
    compiled = batch("compile", [compile_theory(module, key, path) for key, path in programs.items()])
    assert all(r.startswith("(compiled ") for r in compiled), compiled
    source = programs["One"].read_text()
    cases = [
        ('G', '("Bag" ("A") ("A"))', '("Bag" ("A") ("B"))', "Member"),
        ('T', '("Fork" ("A") ("A"))', '("Fork" ("B") ("B"))', "Both"),
        ('G', '("Union" ("A"))', '("Union" ("A") ("B"))', "Distinct"),
        ('G', '("Union" ("A") ("Mid"))', '("Union" ("B") ("Mid"))', "Distinct"),
        ('S', '("Box" (lam ("Bag" ("Wrap" ^0) ^0)))', '("Box" (lam ("Bag" ^0 ^0)))', "Member"),
    ]
    supplied = []
    for sort, left, right, _ in cases:
        query = f'(prove "{sort}" {left} ~> {right})'
        witness, state = execute(binary, source, query, 60000)
        assert state.startswith("(proof proved "), (query, state)
        supplied.append(f"{query[:-1]} {witness})")

    def move(to, claim):
        return f'!(gslt:transport-theory-path (example:move "One" "{to}") {claim} "budget=60000")'

    moved = batch("move", [move("Two", p) for p in supplied] +
                  [move("Converted", p) for p in supplied[:2]])
    for i, answer in enumerate(moved):
        assert answer.startswith("(Transported "), (i, answer)
        converted = i >= len(cases)
        sort, left, right, rule = cases[i % len(cases)]
        target = programs["Converted" if converted else "Two"].read_text()
        proof = answer.removeprefix("(Transported ")[:-1]
        [replay] = execute(binary, target, f"(check-proof {proof})", 60000)
        assert replay.startswith("(proof checked "), (i, replay)
        assert proof.count(f'(rewrite "{rule}"') == (1 if converted else 2), proof
        if converted:
            assert proof.count('(reverse "Help"') == (2 if rule == "Both" else 1), proof
        else:
            first = "Enter" if sort == "S" else "First"
            assert f'(rewrite "{first}"' in proof, proof
            if sort == "S":
                assert proof.count('(scope (sorts "T")') == 2, proof
            _, status = execute(binary, target, f'(prove "{sort}" {left} ~>* {right})', 60000)
            assert status.startswith("(proof proved "), (i, status)
        corrupted = proof.replace(f'(rewrite "{rule}"', '(rewrite "Invalid"', 1)
        [bad] = execute(binary, target, f"(check-proof {corrupted})", 60000)
        assert bad.startswith("(proof invalid-witness "), (i, bad)
    assert '("Fork" ("Mid") ("Mid"))' in moved[1], moved[1]
    assert '("Bag" ("A") ("Mid"))' in moved[0], moved[0]

    # A match choice has no extra context depth. Both copies have a
    # path image. A non-existent copy must fail at source replay.
    selected = batch("selected", [
        move("Two", supplied[0].replace("(at)", f"(at (choose {i}))", 1)) for i in (0, 1, 2)
    ])
    for answer in selected[:2]:
        assert answer.startswith("(Transported "), answer
        proof = answer.removeprefix("(Transported ")[:-1]
        assert proof.count('(rewrite "Member"') == 2, proof
        [replay] = execute(binary, programs["Two"].read_text(), f"(check-proof {proof})", 60000)
        assert replay.startswith("(proof checked "), replay
    assert selected[2].startswith('(gslt:refused "the source computation does not replay"'), selected[2]

    # The intermediate sort must fit. An extra test of x and a fixed
    # right endpoint each prevent the induction over arbitrary segments.
    unsafe = batch("negative", [f'!(gslt:rewrite-grades (example:move "{a}" "{b}"))'
                    for a, b in (("One", "Crossed"), ("SideOne", "SideTwo"), ("NarrowOne", "NarrowTwo"))])
    assert all(row.startswith("(TransportPending rewrite-premises ") for row in unsafe), unsafe
    print("Lifted paths through repeated arguments, sets, bags and binders, including conversions.")
