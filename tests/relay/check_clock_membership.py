"""Positive and negative verification joining the marked clock picture to dependent set-reading."""
import argparse
from itertools import product
from pathlib import Path

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/clock_membership.metta"
NODES = [("tick", 0), ("tock", 1), ("marker", 2)]


def bisim_member(rows, i, j):
    """Independently compute whether node i belongs to node j under Aczel extensionality."""
    n = len(rows)
    rel = set(product(range(n), range(n)))
    while True:
        bad = {
            (a, b) for a, b in rel
            if any(not any((x, y) in rel for y in rows[b]) for x in rows[a])
            or any(not any((x, y) in rel for x in rows[a]) for y in rows[b])
        }
        if not bad:
            return any((i, c) in rel for c in rows[j])
        rel -= bad


def format_rows(rows):
    return "(" + " ".join("(" + " ".join(map(str, r)) + ")" for r in rows) + ")"


def check_example(r):
    three = "(succ (succ (succ zero)))"
    five = "(succ (succ (succ (succ (succ zero)))))"
    seven = "(succ (succ (succ (succ (succ (succ (succ zero)))))))"
    el_tick_ty = (
        "(Sigma Clock (IndG Clock (Params) (Lam (Sort 0)) "
        "(Cases (Case tick empty::Void) (Case tock vectors::End) (Case marker vectors::End)) "
        "(Indices) (idx 0)))"
    )
    want = [
        *["()"] * 21,
        "(DerivedRelation Checked Equal)",
        (
            "(AllNinePairs ("
            "(PairCheck tick tick False True True True True (Excluded 2)) "
            "(PairCheck tick tock True True True True True (Possible 2)) "
            "(PairCheck tick marker False True True True True (Excluded 2)) "
            "(PairCheck tock tick True True True True True (Possible 2)) "
            "(PairCheck tock tock False True True True True (Excluded 2)) "
            "(PairCheck tock marker False True True True True (Excluded 2)) "
            "(PairCheck marker tick True True True True True (Established 2)) "
            "(PairCheck marker tock False True True True True (Excluded 2)) "
            "(PairCheck marker marker False True True True True (Excluded 2))))"
        ),
        (
            f"(DependentPrograms (Normal Clock tock) (Normal vectors::End vectors::end) "
            f"(Refl marker) (Refl (Pair tock vectors::end)) "
            f"(Normal Nat {three}) (Normal Nat {five}) (Normal Nat {seven}) "
            f"(Normal {el_tick_ty} (Pair tock vectors::end)) "
            f"Typed Typed (Normal vectors::End vectors::end))"
        ),
        (
            "(DistinctEvidence True 3 2 (Equal Clock) (Equal Nat) "
            "(Rejected not-convertible) (Rejected endpoints) Typed Typed (Rejected endpoints))"
        ),
        (
            "(RefusedEndpoints (Rejected type-mismatch) (Rejected type-mismatch) "
            "(Rejected type-mismatch) (Rejected type-mismatch) (Rejected endpoints))"
        ),
        (
            "(RefusedEditedPictures (Rejected not-convertible) (Rejected not-convertible) "
            "(Rejected type-mismatch) False 0 3 1)"
        ),
        (
            "(RefusedFoundationCycle (Outside foundation cyclic) "
            "(BlockedReading (Origin aczel) (Target foundation) Member (Outside foundation cyclic)) "
            "(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) "
            "(UnsupportedRules (DecorationIn)) "
            "(Support (Refl AndIntro OrLeft OrRight PairIn UnionIn DecorationIn)) "
            "(FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            "(Material foundation 2 ((1 2) (0) ())) "
            "(CarriedReading (Origin aczel) (Target foundation) Equal "
            "(Material foundation 2 ((1 2) (0) ())) (Material foundation 0 (())) "
            "(Yes (Bisimulation (0 1 2 2) (0)))))"
        ),
        (
            "(FiniteVsAllSets (AgreeThrough 1) (DifferentAt 2) Alternatives Determined "
            "Typed Typed Typed Typed (NotDerived Common) (NotDerived Aczel) "
            "(AllSetsIrrefl (VerifiedTransport Foundation Foundation HOTG) (SetInduction) Checked))"
        ),
    ]
    r.check(EXAMPLE.read_text(), *want)


def check_picture_correspondence(r, preamble):
    # Cross-check derived Membership Clock relations against independent Python
    # bisimulation for the marked clock, duplicated-port equivalent, and 5 edits.
    clock_rows = [[1, 2], [0], []]
    clock_table = {(i, j): bisim_member(clock_rows, i, j) for i in range(3) for j in range(3)}
    assert clock_table == {
        (0, 0): False, (0, 1): True, (0, 2): False,
        (1, 0): True, (1, 1): False, (1, 2): False,
        (2, 0): True, (2, 1): False, (2, 2): False,
    }, clock_table

    cases = [
        ("marked", [[1, 2], [0], []], True),
        ("duplicated-port", [[1, 1, 2], [0], []], True),
        ("dropped-marker", [[1], [0], []], False),
        ("self-loop-tick", [[0, 1, 2], [0], []], False),
        ("broken-tock-edge", [[1, 2], [], []], False),
        ("symmetric-marker", [[1, 2], [0, 2], []], False),
        ("looping-marker", [[1, 2], [0], [2]], False),
    ]

    lines = [preamble]
    want = ["()"] * 21
    for name, rows, same_as_clock in cases:
        pic = f"(Picture 0 {format_rows(rows)})"
        expected_table = {(i, j): bisim_member(rows, i, j) for i in range(3) for j in range(3)}
        mismatches = sum(1 for k in clock_table if expected_table[k] != clock_table[k])
        assert (mismatches == 0) == same_as_clock, (name, mismatches)
        lines.append(
            f"!(let $rel (clock:relation-from-picture {pic}) "
            f"(Case {name} "
            f"(car-atom (type:check $rel (Ref Membership Clock))) "
            f"(clock:status (type:equal (Ref Membership Clock) $rel (Ref InClock))) "
            f"(size-atom (clock:mismatches {pic}))))"
        )
        eq_status = "Equal" if same_as_clock else "(Rejected not-convertible)"
        want.append(f"(Case {name} Checked {eq_status} {mismatches})")
        for x, i in NODES:
            for y, j in NODES:
                lines.append(
                    f"!(let $rel (clock:relation-from-picture {pic}) "
                    f"(type:normal (App (App $rel {x}) {y})))"
                )
                ty = "vectors::End" if expected_table[(i, j)] else "empty::Void"
                want.append(f"(Normal (Sort 0) {ty})")

    # Malformed, wrong-size, and open pictures are refused before building a relation.
    lines.extend([
        "!(clock:relation-from-picture (Picture 0 ((1) (0))))",
        "!(clock:relation-from-picture (Picture 0 ((9) (0) ())))",
        "!(clock:relation-from-picture (quote (Picture 0 $r)))",
    ])
    want.extend([
        "(InvalidClock size)",
        "(Invalid picture)",
        "(Unresolved open picture)",
    ])
    r.check("\n".join(lines), *want)


def check_dependent_and_negative(r, preamble):
    lines = [preamble]
    want = ["()"] * 21

    # 1. Exhaustive 9-pair check of `the` and `decide-clock-in` and wrong-endpoint rejection.
    true_pairs = {("tick", "tock"), ("tock", "tick"), ("marker", "tick")}
    for x, _ in NODES:
        for y, _ in NODES:
            lines.append(f"!(clock:status (type:infer (Ref the Clock (Ref InClock) {y} {x} end)))")
            want.append("Typed" if (x, y) in true_pairs else "(Rejected type-mismatch)")

    # 2. Interface laws (elem, member, elem-the, the-member, the-elem, the-independent)
    #    on all three valid elements, plus wrong vector lengths and distinct constructors.
    lines.extend([
        "!(let (Normal $T $v) (type:normal (Ref the-elem Clock (Ref InClock) tick (Ref tock-in-tick) (Ref unique-clock-in tock tick) end)) $v)",
        "!(let (Normal $T $v) (type:normal (Ref the-elem Clock (Ref InClock) tick (Ref marker-in-tick) (Ref unique-clock-in marker tick) end)) $v)",
        "!(let (Normal $T $v) (type:normal (Ref the-elem Clock (Ref InClock) tock (Ref tick-in-tock) (Ref unique-clock-in tick tock) end)) $v)",
        "!(clock:status (type:infer (Ref read-schedule tick (Cons Nat 0 1 (Nil Nat)) (Ref tock-in-tick))))",
        "!(clock:status (type:infer (Ref read-schedule tock (Cons Nat 0 7 (Nil Nat)) (Ref tock-in-tick))))",
        "!(clock:status (type:check (Refl tick) (Id Clock tick tock)))",
        "!(clock:status (type:check (Refl tick) (Id Clock tick marker)))",
        "!(clock:status (type:check (Refl tock) (Id Clock tock marker)))",
        "!(clock:status (type:infer (Ref classical-at Clock (Ref InClock tick) (App (Ref decide-clock-in) tick) tick (fn no (App no end)))))",
    ])
    want.extend([
        "(Refl (Pair tock vectors::end))",
        "(Refl (Pair marker vectors::end))",
        "(Refl (Pair tick vectors::end))",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(Rejected endpoints)",
        "(Rejected endpoints)",
        "(Rejected endpoints)",
        "(Rejected type-mismatch)",
    ])

    # 3. Equal projected elements with distinct evidence on the marker edge too,
    #    confirming channel separation does not depend on cyclicity.
    lines.extend([
        "!(let* (($m1 (quote (Ref the Clock (Ref ObservedIn) tick marker (Pair end primary))))"
        "        ($m2 (quote (Ref the Clock (Ref ObservedIn) tick marker (Pair end echo)))))"
        "   (MarkerObs"
        "     (type:equal Clock (Ref elem Clock (Ref ObservedIn) tick $m1)"
        "                       (Ref elem Clock (Ref ObservedIn) tick $m2))"
        "     (clock:status (type:equal (Ref TickObs) $m1 $m2))"
        "     (clock:status (type:check (Refl $m1) (Id (Ref TickObs) $m1 $m2)))))",
    ])
    want.append("(MarkerObs (Equal Clock) (Rejected not-convertible) (Rejected endpoints))")

    # 4. Depth-1 vs depth-2 finite observation honesty:
    #    at depth 1, tick in tick is still Possible (false positive), while marker in tick
    #    is already Established; at depth 2, tick in tick becomes Excluded while tock in tick
    #    stays Possible (cyclic, never established by a finite horizon alone).
    lines.extend([
        "!(set:probe-view (set:observe &tick 1) (set:observe &tick 2))",
        "!(set:probe-view (set:observe &tick 2) (set:observe &tick 3))",
        "!(set:probe-view (set:observe &marker 1) (set:observe &tick 2))",
        "!(set:probe-view (set:observe &tock 2) (set:observe &tick 3))",
    ])
    want.extend([
        "(Possible 1)",
        "(Excluded 2)",
        "(Established 1)",
        "(Possible 2)",
    ])

    # 5. Finite evidence is not a proof for all sets:
    #    clock-irrefl cannot inhabit universal irreflexivity over arbitrary (V, In),
    #    and both individual clock edges in Aczel fail to cross to Foundation.
    lines.extend([
        "!(clock:status (type:check (Ref clock-irrefl) "
        "(Pi V (Sort 1) (Pi In (Ref Membership V) (Pi x V (Pi h (App (App In x) x) Void))))))",
        "!(clock:status (type:check (fn V (fn In (fn x (fn h h)))) "
        "(Pi V (Sort 1) (Pi In (Ref Membership V) (Pi x V (Pi h (App (App In x) x) Void))))))",
        "!(transport:derive Aczel Foundation (set:edge-claim &tick 0) 60000)",
        "!(transport:derive Aczel Foundation (set:edge-claim &tock 0) 60000)",
        "!(transport:derive Aczel Foundation (set:edge-claim &tick 1) 60000)",
        "!(transport:derive Foundation Aczel (set:no-self-members) 5000)",
    ])
    edge_sup = "(Refl OrLeft OrRight PairIn UnionIn DecorationIn)"
    want.extend([
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        f"(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (UnsupportedRules (DecorationIn)) (Support {edge_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
        f"(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (UnsupportedRules (DecorationIn)) (Support {edge_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
        f"(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (UnsupportedRules (DecorationIn)) (Support {edge_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
        "(BlockedTransport (Origin Foundation) (Via Common) (Target Aczel) (UnsupportedRules (MembershipInduction)) (Support (ImpIntro ImpElim AllElim MembershipInduction)) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
    ])

    r.check("\n".join(lines), *want)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    preamble = r.preamble(EXAMPLE.read_text())
    check_example(r)
    check_picture_correspondence(r, preamble)
    check_dependent_and_negative(r, preamble)
    print(f"PASS: {r.count} clock membership and dependent set-reading checks")


if __name__ == "__main__":
    main()
