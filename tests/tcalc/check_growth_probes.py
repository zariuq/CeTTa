#!/usr/bin/env python3
"""Generate probes from adjacent theory applications and from listed arrows."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run
from recorded_actions import moves, words


def one_path(packet):
    [path] = words(packet)
    return path


def below_box(packet):
    path = one_path(packet)
    assert list(moves(packet)) == ["Beneath"] * path.count("stage.move"), path
    assert path.count("reading.supply") == 1, path
    return [path[i+1] for i, site in enumerate(path) if site == "Beneath"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    location = json.dumps(str(here / "stage_search.module"))
    library = json.dumps(str(here.parents[1] / "lib/tcalc_gslt_growth.metta"))
    providers = '(relations (relation-table "Enabled" (sorts "Value") (tuple ("Seed"))))'
    prefix = f'''!(import! &self {library})
(= (early) (stage {location} "Early"))
(= (joined) (stage {location} "Joined" {providers}))
(= (advance $rank $stage)
   (case $rank ((0 (grow "AddFlag")) (1 (grow "Grow" {providers})) ($later (grow "Keep")))))
(= (first) (at 0 "Term" ("Box" (lam ("Begin" ^0)))))
(= (second) (at 1 "Term" ("Box" (lam ("Goal" ("Flag" ^0))))))
(= (left) (stage {location} "Left"))
(= (right) (stage {location} "Right"))
(= (arrows 0) (some (arrow (left)
   (to (early) (interpret (sorts) (operators ("Start" "\\"Begin\\"(x)")) (judgments))))))
(= (arrows 1) (some (arrow (early) (to (joined) (extend "Grow")))))
(= (arrows 2) (some (arrow (right)
   (to (joined) (interpret (sorts ("Term" "Value")) (operators ("Ready" "\\"Prepared\\"(x)")) (judgments))))))
(= (from-left) (at (left) "Term" ("Box" (lam ("Start" ^0)))))
(= (from-right) (at (right) "Term" ("Box" (lam ("Goal" ^0)))))
'''
    driver = work / "growth.metta"
    driver.write_text(prefix + f'''
!(gslt:search-transform-sequence advance (early) (first) (second) LNil (rounds 0 0 1200))
!(gslt:search-transform-sequence advance (early) (first) (second) LNil (rounds 1 1 4000))
!(case (gslt:compile-transform {location} ("Keep" ("Keep" ("Grow" ("AddFlag" "Early")))) LNil)
   (((Compiled $rules $frames $text) (compiled $rules $frames)) ($bad $bad)))
!(let ((Compiled $a $af $ap) (Compiled $b $bf $bp))
       ((gslt:compile-transform {location} ("Enrich" ("AddFlag" "Early") "Tokens") LNil)
        (gslt:compile-transform {location} "Enriched" LNil))
   (same-program (== $ap $bp) $a $af))
!(gslt:search-transform-diagram arrows (from-left) (from-right) LNil (rounds 59 59 1800))
!(gslt:diagram-probe (DiagramProbes arrows (left) (right) LNil) 58)
!(gslt:compile-transform {location} ("Grow" "Right") LNil)
''')
    prefix_result, sequence, nested, multi, diagram, earlier, invalid = run(binary, driver).splitlines()[1:]
    assert prefix_result == "(not-yet 1)", prefix_result
    assert sequence.startswith("(found (probe-at 1 4000)"), sequence
    assert sequence.count('(grow "AddFlag")') == 1 and sequence.count('(grow "Grow"') == 2, sequence
    assert '("Grow" ("AddFlag" "Early"))' in sequence, sequence
    assert below_box(sequence) == ["Open", "Arrive", "Finish", "Mark"], sequence
    # Five root rewrites, the open Enabled provider and one frame.
    assert nested == "(compiled 6 1)", nested
    assert multi == "(same-program True 5 1)" or multi == "(same-program true 5 1)", multi
    assert diagram.startswith("(found (probe-at 59 1800)"), diagram
    assert below_box(diagram) == ["Open", "Arrive", "Finish"], diagram
    assert '(extend "Grow")' in diagram and diagram.count("(interpret ") == 2, diagram
    assert earlier == "none", earlier
    assert invalid.startswith('(gslt:invalid "an argument that is not an instance of'), invalid[:350]

    receipt_checker = work / "receipts.metta"
    receipt_checker.write_text(prefix + f'''
(= (frozen $n $stage) stay)
(= (missing-link $i) (if (== $i 1) none (arrows $i)))
!(gslt:check-transform-stage-path {sequence} LNil 4000)
!(gslt:check-transform-stage-path {diagram} LNil 4000)
!(gslt:check-transform-sequence advance (early) (first) (second) {sequence} LNil 4000)
!(gslt:check-transform-diagram arrows (from-left) (from-right) {diagram} LNil 4000)
!(gslt:check-transform-sequence frozen (early) (first) (second) {sequence} LNil 4000)
!(gslt:check-transform-diagram missing-link (from-left) (from-right) {diagram} LNil 4000)
!(gslt:check-transform-diagram arrows (from-left) (from-right) {diagram.replace('probe-at 59', 'probe-at 58')} LNil 4000)
''')
    seq, diag, bound_seq, bound_diag, frozen, missing, earlier = run(binary, receipt_checker).splitlines()[1:]
    assert seq.startswith('(Ok (prove "Value"') and seq == bound_seq, (seq, bound_seq)
    assert diag.startswith('(Ok (prove "Value"') and diag == bound_diag, (diag, bound_diag)
    assert frozen.startswith('(gslt:invalid "the receipt belongs to different endpoints"'), frozen
    assert all(x.startswith('(gslt:invalid "the probe is absent from the supplied listing"')
               for x in (missing, earlier)), (missing, earlier)
    for name, question, record in (
            ("sequence", "gslt:check-transform-sequence advance (early) (first) (second)", sequence),
            ("diagram", "gslt:check-transform-diagram arrows (from-left) (from-right)", diagram)):
        refuses_calls(binary, work / f"{name}-call.metta", prefix, f"({question} $record LNil 4000)",
                      record, '(0 "Open")')
    check_observation(binary, work, prefix)
    check_providers(binary, work, library, location)
    check_authored_families(binary, work)
    print("Authored growth and effective arrow listings both generate replayable common-stage probes.")


def check_authored_families(binary, work):
    root = Path(__file__).resolve().parents[2]
    family = json.dumps(str(root / "lib/tcalc_gslt_family.metta"))
    flat = json.dumps(str(root / "examples/FlatGrowth.module"))
    vault = json.dumps(str(root / "examples/EffectiveGrowth.module"))

    def batch(label, requests):
        test = work / f"{label}.metta"
        test.write_text(f"!(import! &self {family})\n" + "".join(f"!{q}\n" for q in requests))
        lines = run(binary, "--lang", "petta", test).splitlines()
        assert lines[0] == "true" and len(lines) == len(requests) + 1, lines
        return lines[1:]

    # Under a set split the selected member may also occur in the
    # remainder. A bag with one member has only the empty remainder.
    # The vector must have exactly the suffix following its first slot.
    def covering(a, b, mod=flat):
        return (f'(bs:validate-cover-hop (stage {mod} "{a}") (to (stage {mod} "{b}") '
                '(interpret (sorts) (operators) (judgments))) LNil '
                '(gslt:stage-allowance 30000 presentation))')

    flat_extra = work / "FlatGrowthExtra.module"
    flat_text = (root / "examples/FlatGrowth.module").read_text()
    assert flat_text.count("  Family Drop {") == 1 and flat_text.splitlines().count("  theory Base") == 1
    extra_theories = '''  Theory SharedIdle() { Shared() Terms { New . |- "new" : T; } }
  Theory SharedBare() { Base() Terms { Also . xs:HashBag(T) |- "also(" xs sep(",") ")" : T ![bare]; } }
  Theory SharedRuleBound() {
    Shared()
    Rewrites { DropAlso . x:T, xs:HashBag(T) |- "Also"({x, ...xs}) ~> "Also"({...xs}); }
  }
  Theory SharedRuleBoundIdle() { SharedRuleBound() Terms { New . |- "new" : T; } }
  Theory SharedRuleUnbound() {
    Shared()
    Rewrites { GrowAlso . x:T, xs:HashBag(T) |- "Also"({...xs}) ~> "Also"({x, ...xs}); }
  }
  Theory SharedRuleUnboundIdle() { SharedRuleUnbound() Terms { New . |- "new" : T; } }
  Theory SharedBagRule() { Shared() Rewrites { ClearBag . xs:HashBag(T) |- "Bag"({...xs}) ~> "A"(); } }
  Theory SharedEq() { Shared() Equations { EqBagA . |- "Bag"({}) = "A"(); } }
  Theory SharedChoose() { Shared() Rewrites { Choose . x:T, xs:HashBag(T) |- "Bag"({...xs}) ~> "Bag"({x, ...xs}); } }
  Theory SharedChooseIdle() { SharedChoose() Terms { New . |- "new" : T; } }
  Theory TargetFlatAlg() { Base() Terms { FlatBag . xs:HashBag(T) |- "fb(" xs sep(",") ")" : T ![bare, flatten]; } }
  Theory BaseRigid() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; Wrap . x:T |- "w" x : T; }
    Rewrites { Step . |- "A"() ~> "B"(); }
  }
  Theory RigidPlusUnitAlg() {
    BaseRigid()
    Terms { FlatBag . xs:HashBag(T) |- "fb(" xs sep(",") ")" : T ![bare, flatten, unit "A"]; }
  }
  Family Drop {'''
    extra_family = '''  Family DropShared {
    a = stage("Base");
    b = stage("Shared");
    id = interpret(sorts(),operators(),judgments());
    edges = arrows(arrow(a,to(b,id)),arrow(b,to(b,id)));
    graph = refinements(diagram(stages(a,b),edges));
    x = free("T","p");
    ask bag = graph, «modal-question»(declared,at(a,"T","Bag"(x)),yes,box(is(point("T","Bag"()))));
  }
  theory Base()'''
    flat_extra.write_text(
        flat_text.replace("  Family Drop {", extra_theories, 1)
                 .replace("  theory Base\n", extra_family + "\n", 1)
    )
    extra = json.dumps(str(flat_extra))

    answers = batch("flat-growth", [
        *(f'(gslt:run-family {flat} "Drop" "{name}" LNil (rounds 0 1 30000))'
          for name in ("bag", "set", "vector")),
        f'(gslt:run-family {extra} "DropShared" "bag" LNil (rounds 0 1 30000))',
        covering("Base", "Shared"),
        covering("Shared", "SharedIdle", extra),
        covering("Base", "SharedBare", extra),
        covering("SharedRuleBound", "SharedRuleBoundIdle", extra),
        covering("Loose", "LooseIdle"),
        covering("Base", "Loose"),
        covering("SharedRuleUnbound", "SharedRuleUnboundIdle", extra),
        covering("Base", "SharedBagRule", extra),
        covering("Base", "SharedEq", extra),
        covering("SharedChoose", "SharedChooseIdle", extra),
        covering("Base", "TargetFlatAlg", extra),
        covering("BaseRigid", "RigidPlusUnitAlg", extra)])
    for answer, name, size in zip(answers[:3], ("DropB", "DropS", "DropV"), (1, 2, 1), strict=True):
        assert answer.startswith("(Ok (modal yes ") and '"Idle"' in answer, answer
        assert answer.count("(at-edge ") == size and sum(path.count(name) for path in words(answer)) == size, answer
    shared_drop, ok_shared, ok_shared_idle, ok_shared_bare, ok_bound_also, *refused = answers[3:]
    assert shared_drop.startswith("(Ok (modal yes ") and '"Shared"' in shared_drop, shared_drop
    assert shared_drop.count("(at-edge ") == 1 and sum(path.count("DropB") for path in words(shared_drop)) == 1, shared_drop
    assert ok_shared == f'(Ok (stage {flat} "Shared"))', ok_shared
    assert ok_shared_idle == f'(Ok (stage {extra} "SharedIdle"))', ok_shared_idle
    assert ok_shared_bare == f'(Ok (stage {extra} "SharedBare"))', ok_shared_bare
    assert ok_bound_also == f'(Ok (stage {extra} "SharedRuleBoundIdle"))', ok_bound_also
    assert len(refused) == 8 and all(v.startswith("(gslt:invalid ") for v in refused), refused

    def ask(name, first, last):
        return (f'(gslt:run-family {vault} "GrowingVault" "{name}" LNil '
                f'(rounds {first} {last} 2000))')

    sample, prefix, direct, moved, presented, supported, alternative = batch("effective-growth", [
        f'(gslt:family-sample {vault} "GrowingVault" "later" 5)',
        ask("later", 0, 2), ask("later", 3, 3), ask("reindexed", 6, 6),
        ask("presentedVault", 3, 3), ask("explicitSupport", 3, 3), ask("repeated", 3, 3)])
    value, rows = '("Zero")', []
    for _ in range(6):
        rows.append(f"(tuple {value})")
        value = f'("S" {value})'
    assert "(offered 5 (arrow (stage-at 5 " in sample and "(to (stage-at 6 " in sample, sample
    for n in (5, 6):
        table = '(relation-table "Allowed" (sorts "Nat") ' + " ".join(rows[:n]) + ")"
        assert table in sample, sample
    assert prefix == "(not-yet 3)", prefix
    assert direct == moved and direct.startswith('(Ok (prove "State" '), (direct, moved)
    assert direct == presented == supported == alternative, (direct, presented, supported, alternative)
    assert list(moves(direct)) == ["Step", "Step", "Arrive", "Unlock"], direct
    assert one_path(direct).count("reading.supply") == 1, direct
    # A branch that is ill-formed only when reached must be diagnosed
    # when evaluated, even though the initial index was well formed.
    malformed = work / "LaterBranch.module"
    text = (root / "examples/EffectiveGrowth.module").read_text()
    text = text.replace("    ask early =", "    delayed = each[i] select(i,arrow(v0,to(v1,id)),bogus(i));\n    ask early =", 1)
    malformed.write_text(text.replace("ask later = generated(edges)", "ask later = generated(delayed)", 1))
    [bad] = batch("later-branch", [ask("later", 3, 3).replace(vault, json.dumps(str(malformed)))])
    assert bad == '(gslt:invalid "unknown family constructor" bogus)', bad
    print("Flat collection covers and the growing provider table agree at the receiving stage.")


def check_observation(binary, work, prefix):
    """Observe the binding, regardless of the native display name recorded for it."""
    setup = prefix + '''
(= (point) (at (early) "Term" ("Box" (lam ("Begin" ^0)))))
(= (sequence) (gslt:sequence-visits advance (point) LNil))
(= (routes) (gslt:diagram-visits arrows (from-left) LNil))
(= (arrived $stage $sort $term $n)
   (and (== $sort "Value") (gslt:alpha-eq $term ("Box" (lam ("Goal" ^0))))))
'''
    script = work / "observations.metta"
    script.write_text(setup + '''
!(gslt:observe-transform-stages (sequence) (point) arrived LNil (rounds 2 2 2500))
!(gslt:observe-transform-stages (routes) (from-left) arrived LNil (rounds 6 6 2500))
''')
    seq, diag = run(binary, script).splitlines()[1:]
    assert seq.startswith("(found (probe-at 2 ") and diag.startswith("(found (probe-at 6 "), (seq, diag)
    for result in (seq, diag):
        assert below_box(result) == ["Open", "Arrive", "Finish"], result
        assert one_path(result).count("Beneath") == 3 and "reading.supply" in one_path(result), result
    script.write_text(setup + f'''
!(gslt:check-transform-observation (sequence) (point) arrived {seq} LNil 5000)
!(gslt:check-transform-observation (routes) (from-left) arrived {diag} LNil 5000)
''')
    checks = run(binary, script).splitlines()[1:]
    assert len(checks) == 2 and all(x.startswith('(Ok (prove "Value"') for x in checks), checks


def check_providers(binary, work, library, location):
    """A growth arrow carries earlier facts, including those unused by a particular proof."""
    original = ('(relations (collection-members "Member" (sorts (HashSet "Term") "Term")) '
                '(relation-step "Moves" (sorts "Term" "Term") (from "Term" "Begin" 0) (to "Term" "Ready" 1)) '
                '(relation-table "Enabled" (sorts "Term") (tuple ("Seed")) (tuple ("Ready" ("Seed")))))')
    mapped = original.replace('"Term"', '"Value"').replace('"Ready"', '"Prepared"')
    extra = mapped.replace('(tuple ("Seed"))', '(tuple ("Goal" ("Seed"))) (tuple ("Seed"))')
    dropped = mapped.replace(' (tuple ("Prepared" ("Seed")))', '')
    changed = mapped.replace('(to "Value" "Prepared" 1)', '(to "Value" "Middle" 1)')
    replaced = mapped.replace('collection-members "Member"', 'relation-table "Member"')
    script = work / "providers.metta"
    setup = f'''!(import! &self {library})
(= (before) (stage {location} "Early" {original}))
(= (after $env) (stage {location} ("Grow" "Early") $env))
(= (first) (at (before) "Term" ("Ready" ("Seed"))))
(= (second $env) (at (after $env) "Value" ("Goal" ("Seed"))))
(= (attempt $env)
   (gslt:probe-transform-stage (first) (second $env)
     (probe (after $env) (via (grow "Grow" $env)) (via)) LNil 1000))
(= (next-stage $n $stage) (grow "Grow"))
'''
    script.write_text(setup + f'''
!(gslt:search-transform-sequence next-stage (before)
  (at 0 "Term" ("Ready" ("Seed"))) (at 1 "Value" ("Goal" ("Seed"))) LNil (rounds 0 0 1000))
!(attempt {extra})
!(attempt {dropped})
!(attempt {changed})
!(attempt {replaced})
''')
    carried, added, *lost = run(binary, script).splitlines()[1:]
    assert carried.startswith("(found ") and mapped in carried and "Finish" in one_path(carried), carried
    assert added.startswith('(Ok (prove "Value"') and "Finish" in one_path(added), added
    assert len(lost) == 3 and all(
        x.startswith('(gslt:invalid "the receiving stage drops a relation declaration or fact"') for x in lost
    ), lost
    script.write_text(setup + f'!(gslt:check-transform-stage-path {carried} LNil 2000)\n')
    assert run(binary, script).splitlines()[-1].startswith('(Ok (prove "Value"')


if __name__ == "__main__":
    main()
