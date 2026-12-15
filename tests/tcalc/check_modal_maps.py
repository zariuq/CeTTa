#!/usr/bin/env python3
"""Check what survives moving a signed observation along an authored map."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from check_modal import Query
from check_signature_transfers import _SOURCE, _TARGET
from guest_derivations import display, forms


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
    setup = f'''!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_modal_maps.metta"))})
(= (sm:words) (stage {module("Initial", _SOURCE)} "Initial"))
(= (sm:wide) (stage {module("Wide", _TARGET)} "Result"))
(= (sm:fork) (stage {module("Split", split)} "Result"))
(= (sm:same) (stage {module("Joined", merge(split))} "Result"))
(= (sm:ab $t) (stage {json.dumps(str(here / "argument_maps.module"))} $t))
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

    under = result["binder"]
    target = queries["binder"][2]
    assert '(w. ^1)' in display(under) and '(at 0 0)' in display(under)
    invalid = batch("invalid", [
        target.replay(replace_one(under, "w. ^1", "w. ^0")),
        target.replay(replace_one(under, "(w. ^1)", "(sm:probe)")),
        target.replay(replace_one(under, "(at 0 0)", "(at 0)")),
        move("again", replace_one(source["again"], '"Again"', '"Missing"')),
        move("two", source["branch"]),
    ])
    assert all(r[0] == "gslt:refused" for r in invalid), invalid
    print(f"Moved {len(good)} modal answers. Kept {len(queries) - len(good)} pending and refused "
          f"{len(invalid)} changed proofs.")


if __name__ == "__main__":
    main()
