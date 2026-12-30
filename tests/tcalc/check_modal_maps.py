#!/usr/bin/env python3
"""Check what survives moving a signed observation along an authored map."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run
from check_modal import Query
from check_signature_transfers import _SOURCE, _TARGET
from guest_derivations import display, forms


def check_judgment_images(module, batch):
    # The judgment read is also a native operation in premise position.
    # An observer must call the declaration, including under alpha-renaming.
    base = '''  Theory Initial() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
      Scope . ^x.body:[T -> T] |- "scope" body : T;
      Run . x:T |- "run" x : T;
      Done . |- "done" : T;
      Test . x:T |- "test" x : T;
      Mark . x:T |- "mark" x : T;
    }
    Judgments { read(T); ok[x:T]; }
    Inferences {
      Go . |- read("Scope"(^A.A));
      Here . |- ok("A"());
    }
    Equations {
      Same . |- "A"() = "B"();
      Permitted . x:T | ok(x) |- "Test"(x) = "Mark"(x);
    }
    Rewrites {
      Finish . |- "A"() ~> "C"();
      RunIt . x:T | ok(x) |- "Run"(x) ~> "Done"();
      Marked . x:T |- "Mark"(x) ~> "C"();
    }
  }
'''
    rename = base.replace("Initial", "Next").replace("ok(", "good(").replace("ok[", "good[")
    rename = rename.replace("^A.A", "^z.z").replace("RunIt", "Execute")
    erased = base.replace("Initial", "Quiet").replace('Done . |- "done"', 'Seed . |- "seed"')
    erased = "".join(line for line in erased.splitlines(keepends=True)
                     if "RunIt ." not in line and "Run ." not in line)
    bad = rename.replace("Next", "Other").replace('^z.z', '^z."A"()')
    file = module("Calls", "Module Calls {\n" + base + rename + erased + bad + '''
  Theory Larger() { Initial() Terms { Extra . |- "extra" : T; } }
  theory Initial()
}''')
    ident = "(interpret (sorts) (operators) (judgments))"
    names = '(interpret (sorts) (operators) (judgments ("ok" "good")))'
    erase = r'(interpret (sorts) (operators ("Run" "\"Seed\"()") ("Done" "\"Seed\"()")) (judgments))'

    def point(theory, term):
        return f'(at (stage {file} "{theory}") "T" {term})'

    def transport(dest, edit, q, proof):
        route = f'(via (to (stage {file} "{dest}") {edit}))'
        return (f"!(gslt:transport-transform-modal {route} {q.frames} {q.point} {q.formula} "
                f"{display(proof)} LNil 28000)")

    runner = '("Run" ("A"))'
    cases = [('("B")', 'Larger', ident), ('("Test" ("A"))', 'Next', names), (runner, 'Next', names)]
    questions = [Query(point("Initial", t), "(dia top)", work=28000) for t, _, _ in cases]
    questions.append(Query(point("Initial", runner), "(box top)", work=28000))
    source = batch("initial_calls", [q.ask() for q in questions])
    assert all(p[:2] == ("modal", "yes") for p in source), source
    commands = [transport(dest, edit, q, p)
                for (_, dest, edit), q, p in zip(cases, questions[:-1], source[:-1], strict=True)]
    commands += [transport("Quiet", erase, q, p)
                 for q, p in zip(questions[-2:], source[-2:], strict=True)]
    commands.append(transport("Other", names, questions[0], source[0]))
    plain, equation, guarded, step, box, wrong = batch("move_calls", commands)
    assert '"reading.equality.reverse.0.Same"' in display(plain) and '"Finish"' in display(plain), plain
    assert '(1 "reading.equality.forward.0.Permitted") (0 "Here")' in display(equation), equation
    assert '(0 "Execute") (0 "Here")' in display(guarded), guarded
    assert step[:3] == ("modal", "pending", "proper-step-image") and step[-1][-1] == "0", step
    assert box[:2] == ("modal", "yes") and box[-1] == ("coverage", "LNil"), box
    assert wrong[0] == "gslt:invalid" and wrong[-1] == '"Go"', wrong
    receivers = [Query(point(dest, term), "(dia top)") for term, dest, _ in cases]
    receivers.append(Query(point("Quiet", '("Seed")'), "(box top)"))
    replay = [q.replay(p, 28000) for q, p in zip(receivers, (plain, equation, guarded, box), strict=True)]
    assert batch("replay_calls", replay) == [("modal-checked", "yes")] * len(replay)
    print("Replayed inclusion, renamed premises and vacuous coverage. A lost edge stayed pending.")

    # Both an unused binding and an actual reference must survive the move.
    def scoped(name, sort, judgment):
        return f'''  Theory {name}() {{
    Types {{ {sort}; }}
    Terms {{
      A . |- "a" : {sort};
      Scope . ^x.body:[{sort} -> {sort}] |- "scope" body : {sort};
      Run . x:{sort} |- "run" x : {sort};
      Done . |- "done" : {sort};
    }}
    Judgments {{ {judgment}[x:{sort}]; }}
    Inferences {{ Accept . x:{sort} |- {judgment}(x); }}
    Rewrites {{
      Under : if P ~> Q then "Scope"(^.P) ~> "Scope"(^.Q);
      RunIt . x:{sort} | {judgment}(x) |- "Run"(x) ~> "Done"();
    }}
  }}
'''

    file = module("UnderCalls", "Module UnderCalls {\n" + scoped("From", "T", "ok") +
                  scoped("To", "V", "good") + "  theory From()\n}\n")
    action = '(interpret (sorts ("T" "V")) (operators) (judgments ("ok" "good")))'
    terms = ['("Scope" (lam ("Run" ("A"))))',
             '("Scope" (lam ("Scope" (lam ("Run" ^1)))))',
             '("Scope" (lam ("Scope" (lam ("Run" ^0)))))']
    asks = [Query(point("From", t), "(dia top)", work=28000) for t in terms]
    claims = batch("under-ask", [q.ask() for q in asks])
    assert all(p[:2] == ("modal", "yes") for p in claims), claims
    images = batch("under-move", [transport("To", action, q, p)
                                   for q, p in zip(asks, claims, strict=True)])
    checks = []
    for t, p in zip(terms, images, strict=True):
        assert p[:2] == ("modal", "yes"), p
        assert display(p).count('"Under"') == t.count('"Scope"'), p
        assert '(0 "RunIt") (0 "Accept")' in display(p), p
        target = Query(f'(at (stage {file} "To") "V" {t})', "(dia top)")
        good = target.replay(p, 28000)
        wrong = good.replace('(prove "V"', '(prove "T"', 1)
        assert wrong != good, good
        checks.extend([good, wrong])
    results = batch("under-replay", checks)
    assert results[::2] == [("modal-checked", "yes")] * len(images), results
    assert all(bad[0] == "gslt:invalid" for bad in results[1::2]), results
    print("Premise scopes, renamed sorts and both binder positions replayed under the mapped step.")



def check_presentation_maps(module, batch):
    """The same method and carrier keep their meaning as their notation changes."""
    language = '''Module Presentations {
  Theory TermsAndBinders() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      BiLam . ^[x,y].body:[T -> T -> T] |- "bilam" body : T;
      BiApp . f:T, u:T, v:T |- "biapp" f u v : T;
    }
  }
'''
    for name, body in (("Named", "^[x,y].?f[x,y]"), ("Curried", "^.^.?f[#1,#0]"),
                       ("Anonymous", "^[2].?f[#1,#0]")):
        language += f'''  Theory {name}() {{
    TermsAndBinders()
    Rewrites {{
      Beta . f:T -> T -> T, u:T, v:T |- "BiApp"("BiLam"({body}),u,v) ~> ?f[u,v];
    }}
  }}
'''
    file = module("Presentations", language + '  theory Anonymous()\n}\n')
    commands = []
    for name in ("Named", "Curried", "Anonymous"):
        for index in ("^0", "^1"):
            for answer in ("A", "B"):
                atom = f'("BiApp" ("BiLam" (lam (lam {index}))) ("A") ("B"))'
                commands.append(f'!(let (Compiled 1 0 $program) (gslt:compile-inferences {file} "{name}" LNil) '
                                f'(gslt:run-stage-goal $program (prove "T" {atom} ~> ("{answer}")) "budget=18000"))')
    rows = batch("multi-spellings", commands)
    assert [r[-1][1] for r in rows] == ["refused", "proved", "proved", "refused"] * 3, rows

    file = module("CarrierMap", '''Module CarrierMap {
  Theory Letters() {
    Types { Item; }
    Terms {
      A . |- "a" : Item;
      B . |- "b" : Item;
    }
  }
  Theory Single() {
    Letters()
    Terms { Group . xs:HashBag(Item) |- "{" xs sep(",") "}" : Item; }
    Rewrites {
      Flip . |- "Group"({"A"()}) ~> "B"();
      Twins . |- "Group"({"A"(), "A"()}) ~> "B"();
    }
  }
  Theory Several() {
    Single()
    Terms { More . xs:HashBag(Item) |- "[" xs sep(",") "]" : Item; }
  }
  Theory Together() {
    Letters()
    Terms {
      Group . xs:HashBag(Item) |- "{" xs sep(",") "}" : Item;
      More . xs:HashBag(Item) |- "[" xs sep(",") "]" : Item;
    }
    Rewrites {
      Flip . |- "Group"({"A"()}) ~> "B"();
      Twins . |- "Group"({"A"(), "A"()}) ~> "B"();
    }
  }
  theory Single()
}
''')
    old, later, new = (f'(stage {file} "{name}")' for name in ("Single", "Several", "Together"))
    identity = '(interpret (sorts) (operators) (judgments))'
    explicit = r'(interpret (sorts) (operators ("Group" "\"Group\"(xs)")) (judgments))'
    collapse = r'(interpret (sorts) (operators ("More" "\"Group\"(xs)")) (judgments))'
    bare = Query(f'(at {old} "Item" ("Group" ("A")))', "(dia top)", work=24000)
    wrapped = Query(f'(at {new} "Item" ("Group" ((HashBag "Item") ("A"))))', "(dia top)", work=24000)
    other = Query(f'(at {new} "Item" ("More" ((HashBag "Item") ("A"))))', "(dia top)", work=24000)
    # The extension preserves the old carrier. Declaring both heads before
    # Flip instead requires a wrapped argument and a change of presentation.
    kept = Query(f'(at {later} "Item" ("Group" ("A")))', "(dia top)", work=24000)
    [source, direct, untouched, retained] = batch("carrier-map-source",
        [bare.ask(), wrapped.ask(), other.ask(), kept.ask()])
    assert source[1] == direct[1] == retained[1] == "yes" and untouched[1] == "no", (
        source, direct, retained, untouched)

    def move(to, action, q, p):
        return (f'!(gslt:transport-transform-modal (via (to {to} {action})) declared '
                f'{q.point} {q.formula} {display(p)} LNil 24000)')

    moved, written, back, extended = batch("carrier-map-move", [move(new, identity, bare, source),
        move(new, explicit, bare, source), move(old, collapse, wrapped, direct), move(later, identity, bare, source)])
    assert extended == retained, (extended, retained)
    assert moved == written == direct and back == source, (moved, written, direct, back)
    ok, wrong = batch("carrier-map-replay", [wrapped.replay(moved, 24000), other.replay(moved, 24000)])
    assert ok == ("modal-checked", "yes") and wrong[0] == "gslt:invalid", (ok, wrong)

    def one(a):
        return f'(diagram (stages {a}) (arrows) (cone {a} (routes (word))))'

    def along(a, b, action):
        return f'(along {one(a)} (legs (via (to {b} {action}))) {one(b)})'

    append = along(old, new, identity)
    reverse = along(new, old, collapse)
    comparisons = batch("carrier-map-terms", [
        f'!(gslt:compare-transform-maps (then-map {append} {reverse}) {one(old)} LNil 24000)',
        f'!(gslt:compare-transform-maps {append} {along(old, new, explicit)} LNil 24000)'])
    assert all(c[0] == "Ok" and c[1][0] == "same-syntax-action" for c in comparisons), comparisons
    # Removing a wrapper still has to retain the selected equal copy.
    requests = []
    for index in (0, 1, 2):
        claim = (f'(prove "Item" ("Group" ((HashBag "Item") ("A") ("A"))) ~> ("B") '
                 f'(witness (rewrite "Twins" (at (choose {index})) ("B"))))')
        requests.append(f'!(ind:carry path {new} (LCons (to {old} {collapse}) LNil) {claim} LNil "budget=24000")')
    first, second, forged = batch("carrier-map-copies", requests)
    for i, image in enumerate((first, second)):
        assert image[0] == "Arrived" and f'(choose {i})' in display(image[-1]), image
        assert display(image[-1][2]) == '("Group" ("A") ("A"))', image
    assert forged[0] == "gslt:invalid", forged

    print("Both projections and carrier actions agree under explicit and inferred syntax.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    root = here.parents[1]

    def module(name, contents):
        path = work / (name + ".module")
        path.write_text(contents)
        return json.dumps(str(path))

    def merge(text):
        return text.replace('A . |- "left" : T;\n      B .', 'C .')

    split = _TARGET.replace('Again . u:T, v:T |- "Keep"(u,v) ~> v;',
                            'Again . u:T, v:T |- "Keep"(u,v) ~> u;')
    # The target can erase a step and introduce a different one. In
    # Twin, the second spelling of B must inherit the move back to A.
    base = (here / "argument_maps.module").read_text()
    anchor = "  Theory Source() {"
    assert base.count(anchor) == 1
    extended = module("Coverage", base.replace(anchor, '''  Theory NewExit() {
    Alias()
    Rewrites { Leave . |- (A) ~> (C); }
  }
  Theory Cycle() {
    StepOnly()
    Rewrites { Back . |- (B) ~> (A); }
  }
  Theory Twin() {
    Cycle()
    Equations { Same . |- (B) = (C); }
  }
''' + anchor))
    setup = f'''!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_modal_maps.metta"))})
(= (sm:words) (stage {module("Initial", _SOURCE)} "Initial"))
(= (sm:wide) (stage {module("Wide", _TARGET)} "Result"))
(= (sm:fork) (stage {module("Split", split)} "Result"))
(= (sm:same) (stage {module("Joined", merge(split))} "Result"))
(= (sm:ab $t) (stage {extended} $t))
''' + r'''
(= (sm:ident) (interpret (sorts) (operators) (judgments)))
(= (sm:extend $t) (via (to (sm:ab $t) (sm:ident))))
(= (sm:point $t) (at (sm:ab $t) "T" ("A")))
(= (sm:orig) (at (sm:words) "T" ("Pair" ("Badge" ("A")) ("B"))))
(= (sm:late) (at (sm:wide) "T" ("Keep" ("Wrap" ("B")) ("Scope" (w. ("A"))))))
(= (sm:intro) (via (grow "Switch") (to (sm:wide)
  (interpret (sorts) (operators ("View" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments)))))
(= (sm:fuse) (via (to (sm:same) (interpret (sorts) (operators ("A" "\"C\"()") ("B" "\"C\"()")) (judgments)))))
(= (sm:split) (at (sm:fork) "T" ("Keep" ("A") ("B"))))
(= (sm:end) (at (sm:same) "T" ("Keep" ("C") ("C"))))
(= (sm:wide-point) (at (sm:wide) "T" ("Keep" ("A") ("B"))))
(= (sm:renumber) (via (to (stage-at 5 (sm:wide)) (sm:ident))))
(= (sm:again) (at (stage-at 5 (sm:wide)) "T" ("Keep" ("A") ("B"))))
(= (body) (at (sm:words) "T" ("Scope" (lam ("Pair" ^0 ("Badge" ^0))))))
(= (sm:image) (at (sm:wide) "T" ("Scope" (lam ("Keep" ("Wrap" ("Scope" (lam ^1))) ^0)))))
(= (sm:probe) (let $_ (println! "a header was executed") bad))
'''

    def batch(name, commands):
        driver = work / (name + ".metta")
        driver.write_text(setup + "\n".join(commands) + "\n")
        rows = run(binary, driver).splitlines()
        assert rows[0] == "true" and len(rows) == len(commands) + 1, (name, rows)
        results = []
        for line in rows[1:]:
            [result] = forms(line)
            results.append(result)
        return results

    check_judgment_images(module, batch)
    check_presentation_maps(module, batch)

    # 'body' is an ordinary client function. Internal representations
    # of a binder field must not call it with the field's type.
    scoped = '(dia (is (point "T" ("Scope" (lam ^0)))))'
    literal = '(is (point "T" ("B")))'
    old = '(sm:point "StepOnly")'
    first = '(and (dia (is (point "T" ("Badge" ("A"))))) (box (not ' + literal + ')))'
    last = '(and (dia (is (point "T" ("Scope" (z. ("A")))))) (box (not ' + literal + ')))'
    either = '(box (or ' + literal + ' top))'
    queries = {
        "both": (Query("(sm:orig)", first), "(sm:intro)", Query("(sm:late)", last)),
        "binder": (Query("(body)", scoped, "compatible"), "(sm:intro)",
                   Query("(sm:image)", scoped, "compatible")),
        "merge": (Query("(sm:split)", "(box top)"), "(sm:fuse)", Query("(sm:end)", "(box top)")),
        "equality": (Query('(sm:point "Alias")', literal), '(sm:extend "Returning")',
                     Query('(sm:point "Returning")', literal)),
        "outside": (Query(old, either), '(sm:extend "Outside")', Query('(sm:point "Outside")', either)),
        "again": (Query("(sm:wide-point)", "(dia top)"), "(sm:renumber)", Query("(sm:again)", "(dia top)")),
        "zero": (Query(old, "(dia top)"), '(sm:extend "Alias")', None),
        "two": (Query(old, "(dia top)"), '(sm:extend "Two")', None),
        "negative": (Query(old, "(not " + literal + ")"), '(sm:extend "Returning")', None),
        "branch": (Query(old, "(box top)"), '(sm:extend "Branch")', None),
    }
    source = dict(zip(queries, batch("source", [q.ask() for q, _, _ in queries.values()])))
    for name, result in source.items():
        assert result[:2] == ("modal", "yes"), (name, result)

    def replace_one(data, key, value):
        text = display(data)
        assert key in text, text
        [changed] = forms(text.replace(key, value, 1))
        return changed

    if '"Here"' in display(source["again"]):
        source["again"] = replace_one(source["again"], '"Here"', '"Again"')

    def move(name, proof):
        q, route, _ = queries[name]
        return (f"!(gslt:transport-transform-modal {route} {q.frames} {q.point} {q.formula} "
                f"{display(proof)} LNil 22000)")

    refuses_calls(binary, work / "move-call.metta", setup, move("equality", "$record")[1:],
                  display(source["equality"]), '("A")')
    q, route, _ = queries["equality"]
    [hops] = batch("route", ["!" + route])
    refuses_calls(binary, work / "route-call.metta", setup, "(gslt:transport-transform-modal (parse $record) "
                  f"{q.frames} {q.point} {q.formula} {display(source['equality'])} LNil 22000)", display(hops), "(sorts)")
    result = dict(zip(queries, batch("move", [move(k, p) for k, p in source.items()])))
    good = []
    for name, (_, _, receiver) in queries.items():
        receipt = result[name]
        if receiver:
            assert receipt[:2] == ("modal", "yes"), (name, receipt)
            good.append(receiver.replay(receipt, 15000))
        else:
            assert receipt[:2] == ("modal", "pending"), (name, receipt)
    assert batch("receiver", good) == [("modal-checked", "yes")] * len(good)
    assert '"Again"' in display(result["again"]) and '"Here"' not in display(result["again"])
    assert result["outside"][3][1][1][2] == ("from-left", "same")
    assert result["equality"][3] == source["equality"][3]
    assert display(source["merge"]).count("(at-edge ") == 2
    assert display(result["merge"]).count("(at-edge ") == 1
    for name, count in (("zero", "0"), ("two", "2")):
        assert result[name][2] == "proper-step-image" and result[name][3][-1] == count, result[name]

    # Reconsider the two open queries at the receiver. A new equation
    # invalidates the first conclusion. A new branch preserves the second.
    fresh = batch("fresh", [
        Query('(sm:point "Returning")', "(not " + literal + ")").ask(),
        Query('(sm:point "Branch")', "(box top)").ask(),
    ])
    assert [row[:2] for row in fresh] == [("modal", "no"), ("modal", "yes")], fresh

    # Move one particular proof through a map that can erase a move,
    # split it, or identify its endpoint by an equation.
    c = '(dia (is (point "T" ("C"))))'
    coverage = [
        # Label, source, receiver, question, frames, source and receiving signs, retained rows.
        ("empty", "StepOnly", "Alias", "(box top)", "declared", "yes", "yes", 0),
        ("negative", "StepOnly", "Alias", "(dia bot)", "declared", "no", "no", 0),
        ("new move", "StepOnly", "NewExit", "(box top)", "declared", "yes", "yes", None),
        ("fork", "Branch", "Two", "(box top)", "declared", "yes", "yes", 1),
        ("nested", "Cycle", "Twin", "(box (dia top))", "declared", "yes", "yes", 1),
        ("nested compatible", "Cycle", "Twin", "(box (dia top))", "compatible", "yes", "yes", 1),
        ("nested box", "Cycle", "Twin", "(box (dia (box top)))", "declared", "yes", "yes", 1),
        ("equal targets", "Cycle", "Twin", "(dia bot)", "declared", "no", "no", 1),
        ("new equation", "StepOnly", "Twin", c, "declared", "no", "yes", None),
        ("new branch", "StepOnly", "Branch", c, "declared", "no", "yes", None),
        ("long path", "Branch", "Two", f"(dia {literal})", "declared", "yes", "no", None),
    ]

    def row_count(receipt):
        tag, items = receipt[3]
        assert tag == "coverage", receipt
        count = 0
        while items != "LNil":
            cons, edge, items = items
            assert cons == "LCons" and edge[0] == "at-edge", edge
            count += 1
        return count
    inputs, routes, outputs = [], [], []
    for _, before, after, formula, frames, *_ in coverage:
        inputs.append(Query(f'(sm:point "{before}")', formula, frames, 10000))
        routes.append(f'(sm:extend "{after}")')
        outputs.append(Query(f'(sm:point "{after}")', formula, frames, 10000))
    original = batch("coverage_source", [q.ask() for q in inputs])
    transported = batch("coverage_images", [
        f"!(gslt:transport-transform-modal {route} {q.frames} {q.point} {q.formula} {display(proof)} LNil 22000)"
        for q, route, proof in zip(inputs, routes, original, strict=True)])
    direct = batch("coverage_target", [q.ask() for q in outputs])
    checks = []
    signs = []
    for case, before, image, actual, receiver in zip(coverage, original, transported, direct, outputs, strict=True):
        name, _, _, _, _, original_sign, sign, rows = case
        assert before[:2] == ("modal", original_sign) and actual[:2] == ("modal", sign), (case, before, actual)
        if rows is None:
            assert image[:2] == ("modal", "pending"), (name, image)
            continue
        assert image[:3] == actual[:3], (name, image, actual)
        assert row_count(image) == rows, (name, image)
        if name == "fork":
            assert row_count(before) == 2 and '"First"' in display(image), image
        if name.startswith("nested"):
            assert row_count(actual) == 2 and '"Back"' in display(image), actual
        checks.append(receiver.replay(image, 15000))
        signs.append(("modal-checked", sign))
    assert batch("coverage_replay", checks) == signs
    print(f"Checked {len(coverage)} coverage transfers against direct answers and replayed {len(checks)} images.")

    under = result["binder"]
    target = queries["binder"][2]
    scope = r'(1 "compatible.in.\"Scope\".0")'
    through_binder = scope + ' (1 "compatible.arrow")'
    assert '(w. ^1)' in display(under) and through_binder in display(under), under
    invalid = batch("invalid", [
        target.replay(replace_one(under, "w. ^1", "w. ^0")),
        target.replay(replace_one(under, "(w. ^1)", "(sm:probe)")),
        target.replay(replace_one(under, through_binder, scope)),
        move("again", replace_one(source["again"], '"Again"', '"Missing"')),
        move("two", source["branch"]),
    ])
    assert all(r[0] == "gslt:invalid" for r in invalid), invalid
    print(f"Moved {len(good)} modal answers. Kept {len(queries) - len(good)} pending and refused "
          f"{len(invalid)} changed proofs.")


if __name__ == "__main__":
    main()
