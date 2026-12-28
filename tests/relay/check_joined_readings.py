"""Independent verification of multi-leg native match/transform joins, stored binders, work:live, revalidation, and controls."""
import argparse
from collections import Counter
from pathlib import Path
import random
import subprocess

from conformance import Relay, paired_presentations

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/joined_readings.metta"

BASE_ROUTES = [
    ("harbour", "bridge", 4),
    ("harbour", "bridge", 4),
    ("harbour", "ferry", 5),
    ("east", "dock", 2),
]
BASE_RELAYS = [
    ("bridge", "town", 6),
    ("ferry", "town", 5),
    ("dock", "cove", 3),
]
BASE_TARIFFS = [
    ("town", 2),
]


def py_join(routes, relays, tariffs, origin):
    """Independent Python multiset oracle for the three-leg scalar join."""
    out = Counter()
    for o, h, c1 in routes:
        if o != origin:
            continue
        for rh, d, c2 in relays:
            if rh != h:
                continue
            for td, fee in tariffs:
                if td == d:
                    out[f"(Trip {h} {d} {c1 + c2 + fee})"] += 1
    return out


def format_items(counter):
    return [item for item, n in counter.items() for _ in range(n)]


def check_example(r):
    north_cal = "(Calibrated north (Lam (+ (idx 0) 5)) 15)"
    south_cal = "(Calibrated south (Lam (* (idx 0) 2)) 14)"
    want = [
        [
            "(MatchThreeLeg (Trip ferry town 12))",
            "(MatchThreeLeg (Trip bridge town 12))",
            "(MatchThreeLeg (Trip bridge town 12))",
        ],
        [
            "(TransformThreeLeg (Trip ferry town 12))",
            "(TransformThreeLeg (Trip bridge town 12))",
            "(TransformThreeLeg (Trip bridge town 12))",
        ],
        "(EmptyCounts 0 0)",
        (
            f"(StoredBinders (Page ({south_cal} {north_cal} {north_cal} {north_cal} {north_cal}) complete) "
            f"True (Page (4) more) revalidated invalidated invalidated)"
        ),
        (
            "(RetainedEmptyLegs "
            "(EmptyFirst (Page (0) more) revalidated (Page (3) complete)) "
            "(EmptyLast (Page (0) more) revalidated invalidated invalidated) "
            "(EmptyFirstInvalidated (Page (0) more) invalidated invalidated))"
        ),
        (
            "(LiveVsSnapshotVsFresh "
            "(Page ((Trip ferry town 12) (Trip bridge town 12) (Trip bridge town 12)) complete) "
            "(OneMatch (Page ((Trip ferry town 12)) more) "
            "(Page ((Trip bridge town 12) (Trip bridge town 12)) complete)) "
            "(Page ((Trip ferry town 12)) more) "
            "(Page ((Trip ferry town 12)) more) "
            "2 selected invalidated invalidated "
            "(Page ((Trip bridge town 19) (Trip bridge town 12) (Trip bridge town 19) (Trip bridge town 12)) complete) "
            "(Page ((Trip ferry town 19) (Trip ferry town 12) (Trip bridge town 19) (Trip bridge town 12) (Trip bridge town 19) (Trip bridge town 12)) complete))"
        ),
        (
            "(Controls () watching "
            "(Page ((Permitted town 12)) (interrupted revoked)) "
            "(Page () (interrupted revoked)) "
            "(interrupted revoked) 0 cancelled cancelled "
            "(Page ((Trip ferry town 19)) more) cancelled cancelled)"
        ),
    ]
    paired_presentations(r, EXAMPLE.parent, EXAMPLE.stem, *want)


def check_preamble_and_randomized_joins(r, preamble):
    # Verify the clean preamble from conformance.Relay.preamble directly.
    base_expected = py_join(BASE_ROUTES, BASE_RELAYS, BASE_TARIFFS, "harbour")
    assert sum(base_expected.values()) == 3
    r.check(
        preamble + """
!(three-leg-match harbour)
!(three-leg-transform harbour)
!(staged-join harbour)
!(Counts (trip-count harbour) (trip-count pier) (trip-count east))
""",
        format_items(base_expected),
        format_items(base_expected),
        format_items(base_expected),
        "(Counts 3 0 0)",
    )

    # Randomized multigraph seeds with deliberate duplicates and empty legs.
    origins = ["o0", "o1", "o2"]
    hubs = ["h0", "h1", "h2", "h3"]
    dests = ["d0", "d1", "d2"]
    for seed in range(12):
        rng = random.Random(7000 + seed)
        routes = [(rng.choice(origins[:2]), rng.choice(hubs), rng.randrange(1, 6)) for _ in range(7)]
        # Guarantee duplicate first-leg records on odd seeds.
        if seed % 2:
            routes.append(routes[0])
        relays = [(rng.choice(hubs[:3]), rng.choice(dests[:2]), rng.randrange(1, 6)) for _ in range(6)]
        if seed % 3 == 0:
            relays.append(relays[0])
        tariffs = [(rng.choice(dests[:2]), rng.randrange(1, 5)) for _ in range(4)]
        if seed % 4 == 0:
            tariffs.append(tariffs[0])

        facts = (
            [f"(route {o} {h} {c})" for o, h, c in routes]
            + [f"(relay {h} {d} {c})" for h, d, c in relays]
            + [f"(tariff {d} {f})" for d, f in tariffs]
        )
        helpers = """
(= (trip-cost $c1 $c2 $fee) (+ (+ $c1 $c2) $fee))
(= (three-leg-match $origin)
   (match &self (, (route $origin $hub $c1) (relay $hub $dest $c2) (tariff $dest $fee))
     (Trip $hub $dest (trip-cost $c1 $c2 $fee))))
(= (three-leg-transform $origin)
   (transform &self (, (route $origin $hub $c1) (relay $hub $dest $c2) (tariff $dest $fee))
     (Trip $hub $dest (trip-cost $c1 $c2 $fee))))
"""
        queries = []
        expected = []
        for orig in origins:
            want_bag = py_join(routes, relays, tariffs, orig)
            queries.append(f"!(count (reify (three-leg-match {orig})))")
            expected.append(str(sum(want_bag.values())))
            if want_bag:
                queries.append(f"!(three-leg-match {orig})")
                expected.append(format_items(want_bag))
                queries.append(f"!(three-leg-transform {orig})")
                expected.append(format_items(want_bag))
            else:
                queries.append(f"!(count (reify (three-leg-transform {orig})))")
                expected.append("0")
        r.check("\n".join(facts) + helpers + "\n".join(queries), *expected)


def check_live_edits_vs_snapshot_and_fresh(r, preamble):
    # 1. Later-leg add-atom on tariff town -> live remaining (4) != original (3) != fresh (6).
    # 2. Later-leg remove-atom on tariff town -> live delivered 1st answer, remaining empty, fresh empty.
    # 3. Later-leg relay + tariff addition on bridge -> remaining duplicate bridge branches pick up mill.
    orig_harbour = py_join(BASE_ROUTES, BASE_RELAYS, BASE_TARIFFS, "harbour")
    added_tariffs = BASE_TARIFFS + [("town", 9)]
    fresh_added = py_join(BASE_ROUTES, BASE_RELAYS, added_tariffs, "harbour")
    assert sum(orig_harbour.values()) == 3 and sum(fresh_added.values()) == 6

    r.check(
        preamble + """
; Remove-atom on later leg after selection: first answer already delivered, remaining & fresh empty.
!(let* (($orig (take (search (staged-join harbour)) 10))
        ($snap (search (staged-join harbour)))
        ($_ss (work:schedule $snap dfs))
        ($live (work:live (staged-join harbour)))
        ($_sl (work:schedule $live dfs))
        ($s1 (take $snap 1))
        ($l1 (take $live 1))
        ($ticket (let (InFlight $id $v) (car-atom (work:choices $live)) $id))
        ($sel (work:select $live $ticket))
        ($_rm (remove-atom &self (tariff town 2)))
        ($reval (work:revalidate $snap))
        ($lrest (take $live 10))
        ($fresh (take (search (staged-join harbour)) 10)))
   (AfterRemove $orig $s1 $l1 $sel $reval $lrest $fresh))
""",
        "(AfterRemove (Page ((Trip ferry town 12) (Trip bridge town 12) (Trip bridge town 12)) complete) "
        "(Page ((Trip ferry town 12)) more) (Page ((Trip ferry town 12)) more) "
        "selected invalidated (Page () complete) (Page () complete))",
    )

    r.check(
        preamble + """
; Add relay+tariff on bridge->mill after ferry was already taken: both duplicate bridge branches see mill.
!(let* (($live (work:live (staged-join harbour)))
        ($_sl (work:schedule $live dfs))
        ($l1 (take $live 1))
        ($ticket (let (InFlight $id $v) (car-atom (work:choices $live)) $id))
        ($sel (work:select $live $ticket))
        ($_a1 (add-atom &self (relay bridge mill 1)))
        ($_a2 (add-atom &self (tariff mill 3)))
        ($lrest (take $live 10))
        ($fresh (take (search (staged-join harbour)) 10)))
   (AddBridgeMill $l1 $sel $lrest $fresh))
""",
        "(AddBridgeMill (Page ((Trip ferry town 12)) more) selected "
        "(Page ((Trip bridge mill 8) (Trip bridge town 12) (Trip bridge mill 8) (Trip bridge town 12)) complete) "
        "(Page ((Trip ferry town 12) (Trip bridge mill 8) (Trip bridge town 12) (Trip bridge mill 8) (Trip bridge town 12)) complete))",
    )


def check_retained_revalidation_matrix(r, preamble):
    # Matrix of irrelevant edits (must revalidate) vs relevant edits (must invalidate),
    # covering populated legs, empty first leg, empty middle leg, empty third leg, and removals.
    r.check(
        preamble + """
; Populated harbour search: irrelevant edits across all 3 relation names + unrelated relation revalidate.
!(let* (($s (search (amb (trip-count harbour) (trip-count east))))
        ($_d (work:schedule $s dfs))
        ($p1 (take $s 1))
        ($_1 (add-atom &self (weather harbour rain)))
        ($_2 (add-atom &self (route cove bridge 1)))
        ($_3 (add-atom &self (relay island town 1)))
        ($_4 (add-atom &self (tariff island 5)))
        ($r-ok (work:revalidate $s))
        ($p2 (take $s 1)))
   (PopulatedIrrel $p1 $r-ok $p2))
""",
        "(PopulatedIrrel (Page (3) more) revalidated (Page (0) complete))",
    )

    # Relevant edits on leg 1, leg 2, leg 3, removal, and empty middle leg (west -> quay -> empty relay).
    relevant_cases = [
        ("leg1-add", "harbour", "(add-atom &self (route harbour bridge 1))", 3),
        ("leg2-add", "harbour", "(add-atom &self (relay bridge town 1))", 3),
        ("leg3-add", "harbour", "(add-atom &self (tariff town 9))", 3),
        ("leg3-remove", "harbour", "(remove-atom &self (tariff town 2))", 3),
        ("empty-leg1", "pier", "(add-atom &self (route pier bridge 1))", 0),
        ("empty-leg3", "east", "(add-atom &self (tariff cove 4))", 0),
    ]
    for label, origin, edit, first_count in relevant_cases:
        r.check(
            preamble + f"""
!(let* (($s (search (amb (trip-count {origin}) (trip-count harbour))))
        ($_d (work:schedule $s dfs))
        ($p1 (take $s 1))
        ($_e {edit})
        ($rv (work:revalidate $s))
        ($p2 (take $s 1)))
   (Rel {label} $p1 $rv $p2))
""",
            f"(Rel {label} (Page ({first_count}) more) invalidated invalidated)",
        )

    # Empty middle leg: (route west quay 3) exists, (relay quay ...) is empty.
    r.check(
        preamble + """
(route west quay 3)
!(let* (($s (search (amb (trip-count west) (trip-count harbour))))
        ($_d (work:schedule $s dfs))
        ($p1 (take $s 1))
        ($_irrel (add-atom &self (relay other-hub town 2)))
        ($r-irrel (work:revalidate $s))
        ($_rel (add-atom &self (relay quay town 4)))
        ($r-rel (work:revalidate $s))
        ($after (take $s 1)))
   (EmptyMiddle $p1 $r-irrel $r-rel $after))
""",
        "(EmptyMiddle (Page (0) more) revalidated invalidated invalidated)",
    )


def check_stored_binders_and_controls(r, preamble):
    # Higher-order stored named binder (nested lambda without capture) + duplicate alpha variants
    # + work:watch permission controls (mismatched grant, non-live search, revocation blocking effect).
    r.check(
        preamble + """
!(let* (($s (new-space))
        ($_1 (add-atom $s (reading north 10)))
        ($_2 (add-atom $s (reading north 10)))
        ($_3 (add-atom $s (bias north 7)))
        ($_4 (add-atom $s (combiner north (fn a (fn b (+ a b))))))
        ($_5 (add-atom $s (combiner north (fn x (fn y (+ x y))))))
        ($m (take (search (match $s (, (reading $k $v) (bias $k $b) (combiner $k $f))
                    (Combined $k $f (($f $v) $b)))) 10))
        ($t (take (search (transform $s (, (reading $k $v) (bias $k $b) (combiner $k $f))
                    (Combined $k $f (($f $v) $b)))) 10)))
   (HigherOrderBinder $m (== $m $t)))

!(let* (($hall (world:recorded (quote ((Active)))))
        ($g1 (world:grant $hall (quote (Rule (read (Active)) (,)))))
        ($g2 (world:grant $hall (quote (Rule (read (Active)) (,)))))
        ($p1 (propose $g1))
        ($_prev (preview $p1))
        ($w (work:live (amb
              (match &self (, (route harbour ferry $c1) (relay ferry $d $c2) (tariff $d $f))
                (Ok $d (trip-cost $c1 $c2 $f)))
              (let* (($n (+ 2 3))
                     ($_rev (world:revoke $hall $g1))
                     ($_eff (add-atom &self (unpermitted $n))))
                (Denied $n)))))
        ($_sw (work:schedule $w dfs))
        ($bad-search (work:watch (search 1) $g1 $p1))
        ($bad-grant (work:watch $w $g2 $p1))
        ($good-watch (work:watch $w $g1 $p1))
        ($dup-watch (work:watch $w $g1 $p1))
        ($r1 (take $w 3 (Dispatches 100)))
        ($r2 (take $w 2))
        ($effects (count (reify (match &self (unpermitted $x) $x))))
        ($can (work:cancel $w))
        ($after (take $w 1)))
   (GuardControls $bad-search $bad-grant $good-watch $dup-watch $r1 $r2 $effects $can $after))

; Mid-stream work:cancel on work:live prevents unreached side-effecting arm.
!(let* (($w (work:live (amb
              (match &self (, (route harbour ferry $c1) (relay ferry $d $c2) (tariff $d $f))
                (First $d (trip-cost $c1 $c2 $f)))
              (let $_ (add-atom &self (after-cancel-effect 1)) Never))))
        ($_sw (work:schedule $w dfs))
        ($p1 (take $w 1))
        ($c (work:cancel $w))
        ($p2 (take $w 2))
        ($eff (count (reify (match &self (after-cancel-effect $x) $x)))))
   (CancelControl $p1 $c $p2 $eff))
""",
        (
            "(HigherOrderBinder (Page ("
            "(Combined north (Lam (Lam (+ (idx 1) (idx 0)))) 17) "
            "(Combined north (Lam (Lam (+ (idx 1) (idx 0)))) 17) "
            "(Combined north (Lam (Lam (+ (idx 1) (idx 0)))) 17) "
            "(Combined north (Lam (Lam (+ (idx 1) (idx 0)))) 17)) complete) True)"
        ),
        (
            "(GuardControls protected (interrupted unauthorized) watching protected "
            "(Page ((Ok town 12)) (interrupted revoked)) "
            "(Page () (interrupted revoked)) 0 cancelled cancelled)"
        ),
        "(CancelControl (Page ((First town 12)) more) cancelled cancelled 0)",
    )


def check_pending_occurrences(r):
    # Every level has two continuations. A rejected middle candidate
    # must never receive a ticket. Generate the expected order directly
    # from the binary digits of each complete path.
    for depth in (2, 3, 5, 8):
        source, legs = [], []
        key = "0"
        for i in range(depth):
            name, value = f"edge{i}", f"$v{i}"
            for k in range(1 << i):
                source.extend((f"({name} {k} {2*k} {2*k})", f"({name} {k} 1 0)",
                               f"({name} {k} {2*k+1} {2*k+1})"))
            legs.append(f"({name} {key} {value} {value})")
            key = value
        n = 1 << depth
        values = list(reversed(range(n)))
        source += [f"!(bind! &q (work:live (match &self (, {' '.join(legs)}) {key})))",
                   "!(take &q 1 9)", "!(work:view &q)"]
        expected = ["()", "(Page () paused)", f"(Frontier 0 {n} 0 fifo 9)"]
        # Edit a leg that may still be unopened. Selection must consult
        # the pinned facts when locating a ticket inside a clipped suffix.
        source += [f"!(remove-atom &self (edge{depth-1} 0 0 0))",
                   f"!(add-atom &self (edge{depth-1} 0 500 500))"]
        expected.extend(("()", "()"))
        for pos in (n // 2, n - 1, 0, n // 4, n - 2):
            source += [f"!(let (InFlight $id $next) (index-atom (work:choices &q) {pos})"
                       " (work:select &q $id))",
                       "!(map-atom (work:choices &q) (InFlight $id $next) $next)"]
            values.insert(0, values.pop(pos))
            expected += ["selected", "(" + " ".join(map(str, values)) + ")"]
        source += [f"!(take &q {n})"]
        expected += ["(Page (" + " ".join(map(str, values)) + ") complete)"]
        r.check("\n".join(source), *expected)

    # The retained reader has successful paths and an empty final key
    # at the same time. Only one of the two new rows could fill that gap.
    r.check("""
        (path a 0) (path a 1) (switch 1 r) (switch 1 b) (switch 0 k)
        (result k 11) (result k 19) (result r 7)
        !(bind! &q (search (match &self (, (path a $x) (switch $x $y) (result $y $z)) $z)))
        !(take &q 1 9)
        !(add-atom &self (result unused 18))
        !(work:revalidate &q)
        !(take &q 1)
        !(add-atom &self (result b 4))
        !(work:revalidate &q)
        !(take &q 1)
    """, "()", "(Page () paused)", "()", "revalidated", "(Page (7) more)",
        "()", "invalidated", "invalidated")


def check_entry_order(r):
    # A single comma reads both legs at entry. The first body removes
    # a row belonging to a later prefix. The next match sees the edit.
    for copies in (1, 2, 19):
        prefix = "(left a 0) " * copies + "(left a 1) "
        facts = "(right 1 11) (right 0 2) (right 1 12) (right 0 1)"
        ordered = ["(ans 0 2)", "(ans 0 1)"] * copies + ["(ans 1 11)", "(ans 1 12)"]
        for language in ("he", "relay"):
            victim = "(right 1 11)" if language == "he" else "(right 0 2)"
            query = ("!(match &self (, (left a $x) (right $x $y)) "
                     f"(let $_ (remove-atom &self {victim}) (ans $x $y)))\n"
                     f"!(match &self {victim} still-here)")
            rows = ordered if language == "he" else ordered[::-1]
            result = subprocess.run([r.binary, "--lang", language, "-e", prefix + facts + "\n" + query],
                                    text=True, capture_output=True, timeout=30, check=True)
            expected = "[" + ", ".join(rows) + "]"
            if result.stdout.strip() != expected or result.stderr:
                raise AssertionError((language, copies, expected, result.stdout, result.stderr))
            r.count += 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    preamble = r.preamble(EXAMPLE.read_text())
    check_example(r)
    check_preamble_and_randomized_joins(r, preamble)
    check_live_edits_vs_snapshot_and_fresh(r, preamble)
    check_retained_revalidation_matrix(r, preamble)
    check_stored_binders_and_controls(r, preamble)
    check_pending_occurrences(r)
    check_entry_order(r)
    print(f"PASS: {r.count} joined-readings, stored-binder, work:live, revalidation and control checks")


if __name__ == "__main__":
    main()
