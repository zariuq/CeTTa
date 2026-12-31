#!/usr/bin/env python3
"""Check filtered proof positions on authored higher-order Transform programs."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run
from check_signature_transfers import _SOURCE, _TARGET
from guest_derivations import display, forms


def check_diagram(binary, work, library):
    """Follow each selected proof through three maps, along both sides of the square."""
    module = json.dumps(str(Path(__file__).with_name("proof_positions.module")))
    stages = [f'(stage {module} "{name}")' for name in ("Pairs", "Views", "Keeps", "Merged")]
    a, b, c, d = stages
    definitions = f'''!(import! &self {json.dumps(str(library))})
(= (d:a) {a})
(= (d:b) {b})
(= (d:c) {c})
(= (d:d) {d})
''' + r'''
(= (d:one $x) (diagram (stages $x) (arrows) (cone $x (routes (word)))))
(= (d:leg $x $y $f) (along (d:one $x) (legs (via (to $y $f))) (d:one $y)))
(= (d:map01) (interpret (sorts) (operators ("Pair" "\"View\"(second,first)")) (judgments)))
(= (d:map12) (interpret (sorts) (operators ("View" "\"Keep\"(\"Wrap\"(second),first)"))
   (judgments) (rewrites ("Choose" "Here"))))
(= (d:map02) (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)"))
   (judgments) (rewrites ("Choose" "Again"))))
(= (d:map23) (interpret (sorts) (operators ("A" "\"C\"()") ("B" "\"C\"()"))
   (judgments) (rewrites ("Again" "Here") ("Here" "Here"))))
(= (d:01) (d:leg (d:a) (d:b) (d:map01)))
(= (d:12) (d:leg (d:b) (d:c) (d:map12)))
(= (d:02) (d:leg (d:a) (d:c) (d:map02)))
(= (d:23) (d:leg (d:c) (d:d) (d:map23)))
(= (d:row $t $x $name) (prove "T" $t ~> $x (witness (rewrite $name (at) $x))))
(= (d:local) ((Free "T") "parameter"))
(= (d:keep $name $x $y) (d:row ("Keep" ("Wrap" $y) $x) $x $name))
(= (d:tables) (tables
  (at (d:a) (d:row ("Pair" ("A") ("B")) ("A") "Choose")
      (scope (sorts "T") (lam (d:row ("Pair" ^0 (d:local)) ^0 "Choose"))))
  (at (d:b) (d:row ("View" ("B") ("A")) ("A") "Choose")
      (scope (sorts "T") (lam (d:row ("View" (d:local) ^0) ^0 "Choose"))))
  (at (d:c) (d:keep "Here" ("A") ("B"))
      (scope (sorts "T") (lam (d:keep "Here" ^0 (d:local))))
      (d:keep "Again" ("A") ("B"))
      (scope (sorts "T") (lam (d:keep "Again" ^0 (d:local)))))
  (at (d:d) (d:keep "Here" ("C") ("C"))
      (scope (sorts "T") (lam (d:keep "Here" ^0 (d:local)))))))
(= (d:slots $x $i $j) (through (legs (at $x $i $j)) (actions)))
(= (d:p) (d:slots (d:a) 0 1))
(= (d:q) (d:slots (d:b) 0 1))
(= (d:r) (d:slots (d:a) 2 3))
(= (d:s) (through (legs (at (d:c) 0 1 0 1)) (actions)))
(= (d:long) (then-map (d:01) (d:12)))
(= (d:via) (then-legs (d:p) (d:q)))
(= (d:ask $m $xs) (gslt:check-transform-event-map $m (d:tables) (actions) $xs LNil 40000))
'''
    queries = [
        "(d:ask (d:01) (d:p))", "(d:ask (d:12) (d:q))", "(d:ask (d:02) (d:r))", "(d:ask (d:23) (d:s))",
        "(d:ask (d:long) (d:via))",
        "(d:ask (then-map (d:long) (d:23)) (then-legs (d:via) (d:s)))",
        "(d:ask (then-map (d:02) (d:23)) (then-legs (d:r) (d:s)))",
        "(d:ask (d:02) (d:p))",
        "(gslt:compare-transform-event-maps (d:long) (d:02) (d:tables) (actions) (d:via) (d:r) LNil 40000)",
        "(gslt:compare-transform-event-maps (then-map (d:long) (d:23)) (then-map (d:02) (d:23)) "
        "(d:tables) (actions) (then-legs (d:via) (d:s)) (then-legs (d:r) (d:s)) LNil 40000)",
    ]
    script = work / "listed-actions.metta"
    script.write_text(definitions + "".join(f"!{q}\n" for q in queries))
    loaded, *answers = run(binary, script).splitlines()
    assert loaded == "true" and len(answers) == len(queries), answers
    def vector(line, index):
        [(ok, (tag, mode, tip, (legs, (at, start, *slots))))] = forms(line)
        assert (ok, tag, mode, legs, at) == ("Ok", "event-cone", "finite", "legs", "at"), line
        assert display(start) == stages[index[0]] and display(tip) == stages[index[1]], line
        return list(map(int, slots))

    endpoints = [(0, 1), (1, 2), (0, 2), (2, 3), (0, 2), (0, 3), (0, 3)]
    vectors = [vector(line, pair) for line, pair in zip(answers[:7], endpoints, strict=True)]
    # The tables list a closed and an open proof by each rule. Going through
    # Views reaches Here at positions 0 and 1 of the third table, and the direct
    # map reaches Again at 2 and 3. The last map sends both rules to Here.
    assert vectors == [[0, 1], [0, 1], [2, 3], [0, 1, 0, 1], [0, 1], [0, 1], [0, 1]], vectors
    wrong, early, later = answers[7:]
    assert wrong.startswith('(gslt:invalid "the receiving position has a different proof"'), wrong
    assert early.startswith('(gslt:invalid "the maps choose different proof positions'), early
    assert vector(later, (0, 3)) == vectors[6]
    print("Checked seven proof actions, the failed early comparison and the later merger.")


def positions(answer):
    [(ok, (tag, _, _, legs))] = forms(answer)
    assert (ok, tag, legs[0]) == ("Ok", "event-cone", "legs"), answer
    return [tuple(map(int, row[2:])) for row in legs[1:]]


def collection_square(binary, work, library):
    """The two syntax actions agree. An equal pair of final values still has two proofs."""
    module = work / "Moves.module"
    module.write_text("""Module Moves {
  Theory Main() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Z . |- "z" : T;
      E . |- "e" : T;
      Out . x:T, y:T |- "out" x y : T;
      Bag . xs:HashBag(T) |- "{" xs sep(",") "}" : T ![bare, flatten, unit "E"];
    }
    Rewrites {
      Select . x:T, y:T |- "Bag"({x, y}) ~> "Out"(x,y);
    }
  }
  theory Main()
}""")

    # Order each table by the occurrence selected from the canonical bag.
    def take(left, right, x, y, choice):
        goal = f'("Out" ("{x}") ("{y}"))'
        return (f'(prove "T" ("Bag" ("{left}") ("{right}")) ~> {goal} '
                f'(witness (rewrite "Select" (at (choose {choice})) {goal})))')

    def pair(left, right, lo, hi):
        return take(left, right, lo, hi, "1 0 1"), take(left, right, hi, lo, "0 1 1")

    source = pair("A", "B", "A", "B")
    middle = pair("B", "A", "A", "B")
    target = pair("Z", "Z", "Z", "Z")
    inferred = (source[0].replace("(at (choose 1 0 1))", "(at)"),
                source[1].replace("(at (choose 0 1 1))", "(at)"))
    script = work / "bag-square.metta"
    script.write_text(f"""!(import! &self {json.dumps(str(library))})
(= (vertex $i) (stage-at $i (stage {json.dumps(str(module))} "Main")))
""" + r'''(= (exchange) (interpret (sorts) (operators ("A" "\"B\"()") ("B" "\"A\"()")) (judgments)))
(= (identify) (interpret (sorts) (operators ("A" "\"Z\"()") ("B" "\"Z\"()")) (judgments)))
(= (swap-to-middle) (to (vertex 1) (exchange)))
(= (tie-at-end) (to (vertex 2) (identify)))
(= (triangle) (diagram (stages (vertex 0) (vertex 1) (vertex 2))
  (arrows (arrow (vertex 0) (swap-to-middle)) (arrow (vertex 1) (tie-at-end)) (arrow (vertex 0) (tie-at-end)))
  (cone (vertex 2) (routes (word 2) (word 1) (word)))))
!(gslt:check-transform-cone (triangle) LNil 500000)
(= (edges $arrows $tip $routes $tables $actions $stages)
   (gslt:check-transform-event-cone (diagram $stages $arrows (cone $tip $routes)) $tables $actions LNil 500000))
''' + f'''(= (initial) (at (vertex 0) {' '.join(source)}))
(= (inferred) (at (vertex 0) {' '.join(inferred)}))
(= (middle) (at (vertex 1) {' '.join(middle)}))
(= (final) (at (vertex 2) {' '.join(target)}))
(= (direct $table $i $j)
   (edges (arrows (arrow (vertex 0) (tie-at-end))) (vertex 2) (routes (word 0) (word))
     (tables $table (final)) (actions (at 0 $i $j)) (stages (vertex 0) (vertex 2))))
!(direct (initial) 0 1)
!(direct (inferred) 0 1)
!(direct (initial) 1 0)
!(direct (initial) 0 0)
!(edges (arrows (arrow (vertex 0) (swap-to-middle)) (arrow (vertex 1) (tie-at-end))) (vertex 2) (routes (word 0 1) (word 1) (word))
    (tables (initial) (middle) (final)) (actions (at 0 1 0) (at 1 0 1)) (stages (vertex 0) (vertex 1) (vertex 2)))
!(gslt:check-transform-event-cone (triangle) (tables (initial) (middle) (final))
    (actions (at 0 1 0) (at 1 0 1) (at 2 0 1)) LNil 500000)
''')
    loaded, syntax, direct, implicit, swapped, merged, via, conflict = run(binary, script).splitlines()
    assert loaded == "true" and syntax.startswith("(Ok (syntax-action "), syntax
    assert positions(direct) == positions(implicit) == [(0, 1), (0, 1)]
    for wrong in swapped, merged:
        assert wrong.startswith('(gslt:invalid "the receiving position has a different proof"'), wrong
    assert positions(via) == [(1, 0), (0, 1), (0, 1)]
    assert conflict.startswith('(gslt:invalid "a generator changes the receiving occurrence"'), conflict
    print("Both legs kept the selected copies. Only syntax commuted in the triangle.")


def contribution(binary, work, library):
    """The new bag has the old size. Neither slot means what it did before."""
    from guest_derivations import compile_source, execute

    for kind, syntax, form, count in (("bag", "HashBag", "{x,y}", 4),
                                      ("set", "HashSet", "#{x,y}", 9),
                                      ("vector", "Vec", "[x,y]", 3)):
        def theory(name, head, extra):
            return f'''Theory {name}() {{
              Types {{ T; }}
              Terms {{
                A . |- "a" : T;
                B . |- "b" : T;
                C . |- "c" : T;
                E . |- "e" : T;
                Done . |- "done" : T;
                Bag2 . xs:{syntax}(T) |- "i(" xs sep(",") ")" : T ![bare, flatten, unit "E"];
                {extra}
              }}
              Rewrites {{ Fire . x:T, y:T |- "{head}"({form}) ~> "Done"(); }}
            }}'''

        outer = f'Outer . xs:{syntax}(T) |- "o(" xs sep(",") ")" : T ![bare, flatten, unit "E"];'
        module = work / f"Contribution-{kind}.module"
        module.write_text("Module Contribution {\n" + theory("Source", "Outer", outer) +
                          "\n" + theory("Target", "Bag2", "") + "\n theory Source()\n}")
        code = compile_source(binary, module, work)
        claims, expected = [], []
        for term, empty in [('("Outer" ("Bag2" ("A") ("B")) ("C"))', False),
                            ('("Outer" ("C") ("C"))', True)]:
            *edges, done = execute(binary, code, f'(derivations "T" {term})', 80000)
            assert done.startswith("(derivations complete "), done
            assert edges, (kind, term)
            if not empty:
                assert len(edges) == count, edges
            for edge in edges:
                claim = forms(edge)[0][1]
                claims.append(display(claim))
                if empty:
                    expected.append(("at",))
                    continue
                # Bag2 precedes C in the source order.
                # C becomes the unit. Both A and B follow Bag2's original disposition.
                digits = claim[5][1][2][1][1:]
                if kind == "vector":
                    word = ("0", "2") if digits[0] == "0" else ("2",)
                else:
                    word = {"0": ("0", "0", "1", "1"), "1": ("1", "1"),
                            "2": ("2", "2", "1", "1")}[digits[0]]
                expected.append(("at", ("choose", *word)))

        script = work / f"contribution-{kind}.metta"
        script.write_text(f'''!(import! &self {json.dumps(str(library))})
(= (from) (stage {json.dumps(str(module))} "Source"))
(= (to-stage) (stage {json.dumps(str(module))} "Target"))
''' + r'''(= (change) (interpret (sorts) (operators ("Outer" "\"Bag2\"(xs)") ("C" "\"E\"()")) (judgments)))
!(case (ind:receipt-action (from) (to-stage) (change) LNil "budget=200000")
  (((Action $act $l $r)
    (map-atom (''' + " ".join(claims) + ''') $c (collapse (ind:proof-image path $act $l $r $c "budget=200000"))))
   ($other $other)))
''')
        loaded, batch = run(binary, script).splitlines()
        [rows] = forms(batch)
        assert loaded == "true" and len(rows) == len(expected), batch
        for result, place in zip(rows, expected, strict=True):
            [(status, path)] = result
            assert status == "Transported" and path[5][1][5][1][2] == place, (kind, place, result)
    print("Selected groups followed units and flattening through bag, set and vector maps.")


def matched_occurrences(issue, submit):
    """Distinguish a merge at an intermediate stage from erasure at the end."""
    def send(source, *route, work=15000):
        return f'(gslt:transport-transform-match {source} (via {" ".join(route)}) LNil {work})'

    def pair(rule):
        return f'(at (ex:m 0) (slot 1 (ex:root "Again")) (slot 0 (ex:root "{rule}")))'

    [matched] = issue("matched-pair", pair("Again"))
    submit("match", send("(parse $record)", "(place (ev:arrow 1) (slot 0 (0 1) (1 0)))"), matched, '("A")')
    different = pair("Here")
    join = "(place (ev:arrow 1) (slot 0 (0 1) (1 0)))"
    copy = "(place (ev:arrow 1) (slot 1 (0 1)) (slot 0 (0 1)))"
    merge = '(to (ex:m 1) (interpret (sorts) (operators) (judgments) (rewrites ("Again" "Here"))))'
    shared, named, conflict, late, direct, copied, opened, absent, bad, repeated, empty, lost, pending = issue(
        "matched-occurrences",
        send(pair("Again"), join),
        send(different, f"(place {merge} (slot 0 (0 1) (1 0)))"),
        send(different, join),
        send(different, join, "(place (ev:arrow 2))"),
        send(different, "(place (ev:arrow 2))"),
        send(different, copy),
        send('(at (ex:m 0) (slot 0 (ex:open "Again")))',
             "(place (ev:arrow 1) (slot 1 (0 0)) (slot 0 (0 0)))",
             "(place (ev:arrow 2) (slot 0 (1 0) (0 1)))"),
        send(different, "(place (ev:arrow 1) (slot 0 (0 0)))"),
        send(pair("Missing"), "(place (ev:arrow 1))"),
        send(different, "(place (ev:arrow 1) (slot 0 (0 1)) (slot 0 (1 0)))"),
        send(different, "(place (ev:arrow 1) (slot 0))"),
        send(different, f'(place {merge.replace("Here", "Missing")})'),
        send(different, join, work=1))

    def slots(line, index):
        [(ok, (tag, stage, *rows))] = forms(line)
        assert (ok, tag, stage[:2]) == ("Ok", "at", ("stage-at", str(index))), line
        return rows

    [(slot, position, proof)] = slots(shared, 1)
    assert (slot, position) == ("slot", "0") and '"Again"' in display(proof), shared
    assert '"Here"' in display(slots(named, 1)[0][2]), named
    assert not slots(direct, 2), direct
    assert slots(copied, 1) == [("slot", "1", proof), ("slot", "0", proof)], copied
    [(_, _, scoped)] = slots(opened, 2)
    assert scoped[0] == "scope" and "^1" in display(scoped) and "^0" in display(scoped), opened
    for result, reason in [
        (conflict, "the selected proof images disagree at a shared slot"),
        (late, "the selected proof images disagree at a shared slot"),
        (absent, "the source pair is absent"),
        (bad, "the event does not replay at its stage"),
        (repeated, "the match does not permute the subject"),
        (empty, "a match needs nonempty slots"),
        (lost, "an image needs a source and target declaration"),
    ]:
        assert result.startswith(f'(gslt:invalid "{reason}"'), result
    assert pending.startswith("(TransportPending event "), pending


    # A declared template fixes the origins before the match is chosen.
    # Preserve the selected rule names to make every copy observable.
    def infer(body):
        operators = f'(operators ("Keep" {json.dumps(body)}))'
        rewrites = '(rewrites ("Again" "Again") ("Here" "Here"))'
        return f'(infer (to (ex:m 1) (interpret (sorts) {operators} (judgments) {rewrites})) "Keep" "Keep")'

    repeat = infer('"Keep"("Keep"(u,u),v)')
    erase = infer('"Keep"("A"(),v)')
    wrap = infer('"Keep"("Scope"(^w.u),v)')
    paired = '(at (ex:m 0) (slot 0 (ex:open "Again")) (slot 1 (ex:root "Here")))'
    provider = ('(at (stage $path $base (relations (relation-table "permit" (sorts "T") (tuple ("A"))))))')
    missing = send(provider, "(place (ev:arrow 1))")
    copies, wrong, dropped, deeper, binder, mismatch, absent = issue("inferred-positions",
        f"(collapse {send(paired, repeat)})",
        send(different, repeat),
        send(paired, erase),
        send(paired, wrap),
        send('(at (ex:m 0) (slot 0 (ex:open "Again")))', '(infer (ev:arrow 1) "Scope" "Scope")'),
        send(paired, '(infer (ev:arrow 1) "Keep" "Wrap")'),
        f"(let (stage-at $_ (stage $path $base)) (ex:m 0) {missing})")
    [all_copies] = forms(copies)
    plans = [slots(display(result), 1) for result in all_copies]
    assert sorted(tuple(r[1] for r in plan) for plan in plans) == [
        ("0", "1", "2"), ("1", "0", "2")], copies
    for plan in plans:
        assert plan[0][2] == plan[1][2] and '"Again"' in display(plan[0][2]), plan
        assert '"Here"' in display(plan[2][2]), plan
    assert wrong.startswith('(gslt:invalid "no permutation preserves the parameter origins"'), wrong
    [(_, _, last)] = slots(dropped, 1)
    assert '"Here"' in display(last), last
    assert "^2" in display(slots(deeper, 1)[0]), deeper
    assert "^1" in display(slots(binder, 1)[0]), binder
    assert mismatch.startswith('(gslt:invalid "expected a declared operator at this arity"'), mismatch
    assert absent.startswith('(gslt:invalid "the receiving stage drops a relation declaration or fact"'), absent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source, initial = work / "Wider.module", work / "Ordered.module"
    source.write_text(_TARGET)
    initial.write_text(_SOURCE)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_event_maps.metta"
    collection_square(binary, work, library)
    contribution(binary, work, library)
    check_diagram(binary, work, library)
    setup = f'''!(import! &self {json.dumps(str(library))})
(= (ex:m $i) (stage-at $i (stage {json.dumps(str(source))} "Result")))
(= (ex:root $r) (prove "T" ("Keep" ("A") ("B")) ~> ("B") (witness (rewrite $r (at) ("B")))))
(= (ex:open $r) (scope (sorts "T") (lam (prove "T" ("Keep" ("Scope" (w. ^1)) ^0)
  ~> ^0 (witness (rewrite $r (at) ^0))))))
(= (ex:copy $x $y) (arrow (ex:m $x) (to (ex:m $y) (interpret (sorts) (operators) (judgments)))))
(= (ex:small) (diagram (stages (ex:m 0) (ex:m 1)) (arrows (ex:copy 0 1))
   (cone (ex:m 1) (routes (word 0) (word)))))
(= (ex:data) (tables (at (ex:m 0) (ex:root "Here") (ex:root "Again") (ex:open "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:open "Again") (ex:root "Here"))))
(= (ex:inspect $actions) (gslt:check-transform-event-cone (ex:small) (ex:data) $actions LNil 15000))
'''

    setup += '''
(= (ex:tables) (tables (at (ex:m 0) (ex:root "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:root "Again") (ex:root "Here"))
  (at (ex:m 2) (ex:root "Here") (ex:root "Again"))))
(= (ex:legs) (actions (at 0 0) (at 1 1) (at 2 1 1 0)))
(= (ex:parallel) (arrows (ex:copy 0 1) (ex:copy 0 1) (ex:copy 1 2)))
(= (ex:later) (parallel (ex:m 0) (ex:m 2) (word 0 2) (word 1 2)))
(= (ex:early) (parallel (ex:m 0) (ex:m 1) (word 0) (word 1)))
(= (ex:tip $tail) (cone (ex:m 2) (proved (routes (word 0 2) (word 2) (word))
    (proofs (edits) (edits (use 0 (word) $tail)) (edits)))))
(= (ex:all) (stages (ex:m 0) (ex:m 1) (ex:m 2)))
(= (ex:d $law $ext) (diagram (ex:all) (presented (ex:parallel) (equations $law)) (ex:tip $ext)))
(= (ex:hover $i) (if (== $i 0) (some (ex:later)) none))
(= (ex:arrow $i) (gslt:arrow-at (ex:parallel) $i))
(= (ex:submitted) (fragment (ex:all) (presented ex:arrow (listed ex:hover))
    (indices 0 1 2) (ex:tip (word))))
(= (ex:cone $d) (gslt:check-transform-event-cone $d (ex:tables) (ex:legs) LNil 15000))
'''

    setup += f'''
(= (ex:start) (stage {json.dumps(str(initial))} "Initial"))
(= (ex:turn) (stage {json.dumps(str(initial))} ("Switch" "Initial")))
''' + r'''
(= (ex:direct) (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments)))
(= (ex:after) (interpret (sorts) (operators ("View" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments)))
(= (ex:arc) (diagram (stages (ex:start) (ex:turn) (ex:m 0))
  (arrows (arrow (ex:start) (grow "Switch")) (arrow (ex:turn) (to (ex:m 0) (ex:after)))
          (arrow (ex:start) (to (ex:m 0) (ex:direct))))
  (cone (ex:m 0) (routes (word 0 1) (word 1) (word)))))
(= (ex:base $x $y) (prove "T" ("Pair" $x $y) ~> $x (witness (rewrite "Choose" (at) $x))))
(= (ex:turned $x $y) (prove "T" ("View" $y $x) ~> $x (witness (rewrite "Choose" (at) $x))))
(= (ex:hit $x $y) (prove "T" ("Keep" ("Wrap" $y) $x) ~> $x (witness (rewrite "Here" (at) $x))))
(= (ex:all-rows) (tables
  (at (ex:start) (ex:base ("A") ("B")) (scope (sorts "T") (lam (ex:base ^0 ("Badge" ^0)))))
  (at (ex:turn) (scope (sorts "T") (lam (ex:turned ^0 ("Badge" ^0)))) (ex:turned ("A") ("B")))
  (at (ex:m 0) (ex:hit ("A") ("B")) (scope (sorts "T") (lam (ex:hit ^0 ("Scope" (w. ^1))))))))
'''
    setup += '''
(= (ev:arrow $i) (to (ex:m $i) (interpret (sorts) (operators) (judgments))))
(= (ev:one $i) (diagram (stages (ex:m $i)) (arrows) (cone (ex:m $i) (routes (word)))))
(= (ev:both) (along (ex:small) (legs (via (ev:arrow 2)) (via (ev:arrow 2))) (ev:one 2)))
(= (ev:input) (along (ev:one 0) (legs (via (ev:arrow 1))) (ev:one 1)))
(= (ev:output) (along (ev:one 1) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:composed) (then-map (ev:input) (ev:output)))
(= (ev:rows) (tables (at (ex:m 0) (ex:root "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:root "Again") (ex:root "Here"))
  (at (ex:m 2) (ex:root "Here") (ex:root "Again") (ex:root "Again"))))
(= (ev:send $a $b) (gslt:check-transform-event-map (ev:both) (ev:rows) (actions (at 0 0))
   (legs (at (ex:m 0) $a) (at (ex:m 1) $b 1 0)) LNil 15000))

(= (probe:base) (diagram (stages (ex:m 0)) (arrows) (cone (ex:m 0) (routes (word)))))
(= (probe:before) (at (ex:m 0) (ex:root "Again") (ex:root "Again") (ex:root "Here")))
(= (probe:q $i)
   (if (== $i 0)
     (some (events (probe:base) (tables (probe:before)) (actions)))
     (if (== $i 1)
        (some (events (ex:small) (tables (probe:before) (at (ex:m 1) (ex:root "Here") (ex:root "Again")))
                      (actions (at 0 1 1 0)))) none)))
(= (probe:never $i) none)
(= (probe:points) (together (coincide (source (ex:m 0) 0) (source (ex:m 0) 2))
                              (coincide (target (ex:m 0) 0) (target (ex:m 0) 2))))
(= (probe:events $i) (together (coincide (at (ex:m 0) 0) (at (ex:m 0) $i))))
(= (probe:ask $q $r) (gslt:search-transform-events probe:q $q LNil (rounds $r $r 14000)))
'''

    def issue(case, *commands):
        script = work / (case + ".metta")
        script.write_text(setup + "\n".join("!" + cmd for cmd in commands) + "\n")
        lines = run(binary, script).splitlines()
        assert lines[0] == "true" and len(lines) == len(commands) + 1, (case, lines)
        return lines[1:]

    def submit(case, request, record, part, call=None):
        refuses_calls(binary, work / (case + "-call.metta"), setup, request, record, part, call)

    matched_occurrences(issue, submit)

    # The first two proofs have equal endpoints. Only one uses Again.
    ok, swapped, missing, short, repeated, malformed = issue("positions",
        "(ex:inspect (actions (at 0 2 0 1)))",
        "(ex:inspect (actions (at 0 0 2 1)))",
        "(ex:inspect (actions (at 0 2 0 3)))",
        "(ex:inspect (actions (at 0 2 0)))",
        "(ex:inspect (actions (at 0 2 0 1) (at 0 2 0 1)))",
        "(ex:inspect (actions (at 0 2 0 $invalid)))")
    assert positions(ok) == [(2, 0, 1), (0, 1, 2)]
    for reply, reason in [
        (swapped, "the receiving position has a different proof"),
        (missing, "no such receiving position"),
        (short, "expected one position per event"),
        (repeated, "expected a distinct generator index"),
        (malformed, "proof tables and positions must be ground"),
    ]:
        assert reply.startswith(f'(gslt:invalid "{reason}"'), reply

    # An empty interpretation on the same presentation has the same
    # proof action as the empty route, including after reindexing.
    piece = "(diagram (stages (ex:m 0)) (arrows) (cone (ex:m 0) (routes (word))))"
    step = '(observe declared step (at (ex:m 0) "T" ("Keep" ("A") ("B"))) (at (ex:m 0) "T" ("B")))'
    [first] = issue("first",
        f"(gslt:search-transform-family (fixed {piece}) {step} LNil (rounds 0 0 12000))")
    # Family search records the actual Transform firings. Move the
    # second possible rule, with no change to the endpoints or probe.
    here, again = '(0 "Here")', '(0 "Again")'
    assert first.startswith("(found ") and first.count(here) == 1, first
    other = first.replace(here, again, 1)
    forged = other.replace(again, '(0 "Missing")', 1)

    def transfer(proof, via, tip):
        target = piece.replace("(ex:m 0)", tip)
        action = f"(along {piece} (legs {via}) {target})"
        return f"(gslt:transport-transform-family (fixed {piece}) {step} {proof} {action} LNil 15000)"

    def identity(tip):
        return f"(via (to {tip} (interpret (sorts) (operators) (judgments))))"

    a, b = "(ex:m 0)", "(ex:m 1)"
    *moved, invalid = issue("identities", transfer(other, "(via)", a),
        transfer(other, identity(a), a), transfer(other, identity(b), b),
        transfer(forged, identity(a), a))
    assert all(r.startswith("(found ") and again in r and here not in r for r in moved), moved
    assert "(stage-at 1 " in moved[-1]
    assert invalid.startswith("(gslt:invalid "), invalid

    # Two distinct positions contain identical derivations. The two
    # arrows agree on terms. They first agree on slots after a merger.
    same, early, late, partial = issue("equations",
        "(gslt:check-transform-cone (ex:d (ex:early) (word 2)) LNil 15000)",
        "(ex:cone (ex:d (ex:early) (word 2)))",
        "(ex:cone (ex:d (ex:later) (word)))",
        "(ex:cone (ex:submitted))")
    assert same.startswith("(Ok (index-cone finite"), same
    assert early.startswith('(gslt:invalid "a path equation changes a proof occurrence"'), early
    assert late.startswith("(Ok (event-cone finite"), late
    assert partial.startswith("(Ok (event-cone (fragment "), partial
    assert positions(late) == positions(partial) == [(1,), (1, 1, 0), (0, 1)]

    # A replacement exchanges operands. The next interpretation
    # introduces a binder. Its ^1 still points at the caller.
    [image] = issue("templates",
        "(gslt:check-transform-event-cone (ex:arc) (ex:all-rows) "
        "(actions (at 0 1 0) (at 1 1 0) (at 2 0 1)) LNil 33000)")
    assert positions(image) == [(0, 1), (1, 0), (0, 1)]

    # A morphism between different index diagrams sends two objects
    # to one. Each leg can have the right proof but miss the square.
    square, wrong_slot, wrong_rule, composite = issue("cross",
        "(ev:send 1 1)", "(ev:send 2 1)", "(ev:send 0 1)",
        "(gslt:check-transform-event-map (ev:composed) (ev:rows) (actions) "
        "(legs (at (ex:m 0) 1)) LNil 15000)")
    assert positions(square) == [(1,), (1, 1, 0)]
    assert positions(composite) == [(1,)]
    assert wrong_slot.startswith('(gslt:invalid "a generator changes the receiving occurrence"'), wrong_slot
    assert wrong_rule.startswith('(gslt:invalid "the receiving position has a different proof"'), wrong_rule
    [selection] = issue("selection", "(legs (at (ex:m 0) 1))")
    for name, request, record, part in (
            ("cone", "(gslt:check-transform-event-cone (ex:small) (ex:data) (parse $record) LNil 15000)",
             "(actions (at 0 2 0 1))", "2"),
            ("map", "(gslt:check-transform-event-map (ev:composed) (ev:rows) (actions) (parse $record) LNil 15000)",
             selection, '"Result"')):
        submit(name, request, record, part)

    # Endpoints already coincide. Two copies of Again first coincide
    # at rank one, while Here remains separate in every supplied probe.
    endpoints, before, merged, separate = issue("trials",
        "(probe:ask (probe:points) 0)", "(probe:ask (probe:events 1) 0)",
        "(probe:ask (probe:events 1) 1)", "(probe:ask (probe:events 2) 1)")
    assert endpoints.startswith("(found (probe-at 0 "), endpoints
    assert before == "(not-yet 1)" and separate == "(not-yet 2)", (before, separate)
    assert merged.startswith("(found (probe-at 1 "), merged

    # Change just the proposed image of position zero, leaving the
    # presentation, generating action, observations and budget intact.
    [(found, rank, tests, probe, (tag, kind, tip, (legs, first, last)))] = forms(merged)
    assert first[2:] == ("1", "1", "0"), first
    changed = (*first[:2], "0", *first[3:])
    altered = display((found, rank, tests, probe, (tag, kind, tip, (legs, changed, last))))
    known, unlisted, wrong, forged = issue("reads",
        *(f"(gslt:check-transform-events {listing} (probe:events {i}) {receipt} LNil 15000)"
          for listing, i, receipt in [
              ("probe:q", 1, merged), ("probe:never", 1, merged),
              ("probe:q", 2, merged), ("probe:q", 1, altered)]))
    assert positions(known) == [(1, 1, 0), (0, 1)]
    for reply, reason in [
        (unlisted, "the probe is absent from the supplied listing"),
        (wrong, "the event comparisons differ"),
        (forged, "the event positions changed"),
    ]:
        assert reply.startswith(f'(gslt:invalid "{reason}"'), reply
    # A proof and a position are different data. Only a declared arrow can
    # exchange equal copies. The empty route has no such choice.
    # The same explicitly declared syntax action can support several slot maps.
    setup += '''
(= (ev:left $a) (through (legs (at (ex:m 0) $a)) (actions)))
(= (ev:right $a $b) (through (legs (at (ex:m 1) $a $b 0)) (actions)))
(= (ev:seq $a $b $c) (then-legs (ev:left $a) (ev:right $b $c)))
(= (ev:follow $map $plan) (gslt:check-transform-event-map $map (ev:rows) (actions) $plan LNil 15000))
(= (ev:test $a $b $c) (ev:follow (ev:composed) (ev:seq $a $b $c)))
(= (ev:diagram) (diagram (stages (ex:m 1) (ex:m 2)) (arrows (ex:copy 1 2))
    (cone (ex:m 2) (routes (word 0) (word)))))
(= (ev:grow $i) (along (ev:one 0) (legs (via (ev:arrow $i))) (ev:diagram)))
(= (ev:to-two $slot $other) (through (legs (at (ex:m 0) $slot)) (actions (at 0 1 $other 0))))
(= (ev:pair $f $g $x $y)
    (gslt:compare-transform-event-maps $f $g (ev:rows) (actions) $x $y LNil 15000))
(= (ev:agree $i)
    (if (== $i 0)
      (some (compare-events (ev:input) (ev:input) (ev:rows) (actions) (ev:left 0) (ev:left 1)))
      (if (== $i 1)
        (some (compare-events (ev:grow 1) (ev:grow 1) (ev:rows) (actions)
          (ev:to-two 0 1) (ev:to-two 1 1))) none)))
(= (ev:search $n) (gslt:search-transform-events ev:agree same-positions LNil (rounds $n $n 15000)))
(= (ev:frag) (fragment (stages (ex:m 1)) ex:arrow (indices)))
(= (ev:land) (along (ev:one 0) (legs (via (ev:arrow 1)))
   (fragment (stages (ex:m 1)) ex:arrow (indices) (cone (ex:m 2) (routes (word 2))))))
(= (ev:fragment-image) (supported (ev:frag) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:pick $i) (through (legs (at (ex:m 0) $i)) (actions (at 2 2 1 0))))
(= (ev:collapse) (along (ev:one 2) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:join) (through (legs (at (ex:m 2) 0 1 1)) (actions)))
(= (ev:broken $i) (through (legs (at (ex:m 0) $i) (at (ex:m 1) 1 1 0)) (actions)))
(= (ev:hide $i) (gslt:check-transform-event-map (then-map (ev:both) (ev:collapse))
   (ev:rows) (actions (at 0 0)) (then-legs (ev:broken $i) (ev:join)) LNil 15000))
'''
    fixed_slots, swapped, collapsed, empty, missing = issue("slot-units",
        "(ev:follow (ev:one 1) identity)",
        "(ev:follow (ev:one 1) (legs (at (ex:m 1) 1 0 2)))",
        "(ev:follow (ev:one 1) (legs (at (ex:m 1) 0 0 2)))",
        "(ev:follow (along (ev:one 1) (legs (via)) (ev:one 1)) (legs (at (ex:m 1) 0 0 2)))",
        "(ev:follow (along wrong (legs (via)) (ev:one 1)) (ev:left 1))")
    assert positions(fixed_slots) == [(0, 1, 2)]
    for bad in (swapped, collapsed, empty, missing):
        assert bad.startswith("(gslt:invalid "), bad

    # The first cone ends outside the receiving fragment. The second map
    # inspects the representative at stage 1, where slot zero still exists.
    landed, composed, square, broken, left, right, unit_l, unit_r = issue("slot-transport",
        "(ev:follow (ev:land) (ev:pick 0))",
        "(ev:follow (then-map (ev:land) (ev:fragment-image)) (then-legs (ev:pick 0) (ev:right 1 2)))",
        "(ev:hide 1)", "(ev:hide 2)",
        "(ev:follow (then-map (ev:composed) (ev:collapse)) (then-legs (ev:seq 0 2 1) (ev:join)))",
        "(ev:follow (then-map (ev:input) (then-map (ev:output) (ev:collapse))) "
        "(then-legs (ev:left 0) (then-legs (ev:right 2 1) (ev:join))))",
        "(ev:follow (then-map (ev:one 0) (ev:input)) (then-legs identity (ev:left 1)))",
        "(ev:follow (then-map (ev:input) (ev:one 1)) (then-legs (ev:left 1) identity))")
    assert positions(landed) == [(2,)] and positions(composed) == [(1,)]
    assert positions(square) == [(1,), (1, 1, 0)]
    assert broken.startswith('(gslt:invalid "a generator changes the receiving occurrence"'), broken
    assert left == right and positions(left) == [(1,)]
    assert unit_l == unit_r and positions(unit_l) == [(1,)]

    separate, common, wrong_actions, missed, bad, early, later, unrelated = issue("slot-agreement",
        "(ev:pair (ev:composed) (ev:composed) (ev:seq 0 2 1) (ev:seq 1 2 1))",
        "(ev:pair (ev:grow 1) (ev:grow 2) (ev:to-two 0 1) (ev:to-two 1 1))",
        "(ev:pair (ev:grow 1) (ev:grow 1) (ev:to-two 0 2) (ev:to-two 1 1))",
        "(ev:test 3 1 1)", "(ev:test 2 1 1)",
        "(ev:search 0)", "(ev:search 1)",
        "(gslt:search-transform-events probe:q same-positions LNil (rounds 0 0 14000))")
    assert separate.startswith('(gslt:invalid "the maps choose different proof positions'), separate
    assert positions(common) == [(1,)]
    assert wrong_actions.startswith('(gslt:invalid "the receiving generator actions differ"'), wrong_actions
    assert missed.startswith('(gslt:invalid "no such receiving position"'), missed
    assert bad.startswith('(gslt:invalid "the receiving position has a different proof"'), bad
    assert early == unrelated == "(not-yet 1)" and later.startswith("(found (probe-at 1 "), later

    [(tag, rank, tests, probe, (kind, base, tip, (legs, first)))] = forms(later)
    assert first[2:] == ("1",)
    altered = display((tag, rank, tests, probe, (kind, base, tip, (legs, (*first[:2], "2")))))
    submit("comparison", "(gslt:check-transform-events ev:agree same-positions $record LNil 15000)", later, '"Result"')
    [plan] = issue("plan", "(ev:to-two 0 1)")
    submit("agreement", "(gslt:compare-transform-event-maps (ev:grow 1) (ev:grow 2) (ev:rows) (actions) "
           "(parse $record) (ev:to-two 1 1) LNil 15000)", plan, '"Result"')
    [asked] = issue("asked", "(probe:events 1)")
    request = f"(gslt:check-transform-events probe:q (parse $record) {merged} LNil 15000)"
    submit("question", request, asked, '"Result"')
    # What follows the head of a tuple can look like a call by itself.
    submit("question-rest", request, asked, asked[len("(together "):-1], "add-atom &self (called)")
    original, changed, other = issue("slot-replay",
        *(f"(gslt:check-transform-events {listing} same-positions {claim} LNil 15000)"
          for listing, claim in [("ev:agree", later), ("ev:agree", altered), ("probe:q", later)]))
    assert positions(original) == [(1,)]
    assert changed.startswith('(gslt:invalid "the event positions changed"'), changed
    assert other.startswith('(gslt:invalid "the probe is absent'), other
    # The target has two different declarations for the same open rule.
    # An explicit choice fixes the declaration for the whole interpretation.
    setup += r'''
(= (ev:map $w) (along (diagram (stages (ex:start)) (arrows) (cone (ex:start) (routes (word))))
   (legs (via (to (ex:m 0) $w))) (ev:one 0)))
(= (ev:b $name $x $y) (prove "T" ("Keep" ("Wrap" $y) $x) ~> $x (witness (rewrite $name (at) $x))))
(= (ev:choose $w $i) (gslt:check-transform-event-map (ev:map $w)
  (tables (at (ex:start) (ex:base ("A") ("B")))
   (at (ex:m 0) (ev:b "Here" ("A") ("B")) (ev:b "Again" ("A") ("B"))))
  (actions) (through (legs (at (ex:start) $i)) (actions)) LNil 15000))
(= (ev:select $name) (ev:select-many (rewrites ("Choose" $name))))
(= (ev:select-many $rules)
   (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments) $rules))
'''
    here, again, wrong, absent, unknown, repeated, malformed = issue("rule-selection",
        '(ev:choose (ev:select "Here") 0)', '(ev:choose (ev:select "Again") 1)',
        '(ev:choose (ev:select "Again") 0)', '(ev:choose (ev:select "Missing") 0)',
        '(ev:choose (ev:select-many (rewrites ("Missing" "Here"))) 0)',
        '(ev:choose (ev:select-many (rewrites ("Choose" "Here") ("Choose" "Again"))) 0)',
        '(ev:choose (ev:select-many (rewrites ("Choose"))) 0)')
    assert positions(here) == [(0,)] and positions(again) == [(1,)]
    for bad in (wrong, absent, unknown, repeated, malformed):
        assert bad.startswith("(gslt:invalid "), bad

    # Both declarations still prove this particular step at A. The second
    # fails on an arbitrary x, so its successful example is insufficient.
    narrow = work / "Restricted.module"
    narrow.write_text(_TARGET.replace('Again . u:T, v:T |- "Keep"(u,v) ~> v;',
                                      'Again . u:T |- "Keep"(u,"A"()) ~> "A"();'))
    setup = setup.replace(json.dumps(str(source)), json.dumps(str(narrow)))
    accepted, too_specific = issue("rule-generality",
        '(ev:choose (ev:select "Here") 0)', '(ev:choose (ev:select "Again") 1)')
    assert positions(accepted) == [(0,)]
    assert too_specific.startswith('(gslt:invalid "the selected rewrite does not cover'), too_specific
    print("Proof positions, open templates, composition, commuting squares and eventual agreement checked.")


if __name__ == "__main__":
    main()
