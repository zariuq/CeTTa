#!/usr/bin/env python3
"""Independent behavioral gate for ordinary Relay reads interleaved with space edits.

Verifies exact answer ordering and exact final record ordering against an
independent Python space oracle across flat multi-record workloads, duplicate
withdrawals, missing removals, computed let* replacements, pinned alternatives
seeing earlier edits, repeated match variables shared with later reads,
no-replay after unsuccessful continuations, and refusal/boundary controls.
"""
import argparse
import os
from pathlib import Path
import random
import re
import subprocess

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]


def run_ordered(r, source, expected_lines, *, label="", args=(), fresh=False):
    """The CLI prints a line per nonempty observation, preserving occurrence order."""
    result = r.execute(source, *args)
    if result.returncode or result.stderr.strip():
        raise AssertionError((label, result.returncode, result.stderr, result.stdout))
    actual = result.stdout.splitlines()
    if fresh:
        actual = [re.sub(r"(\$[A-Za-z_][A-Za-z0-9_-]*)#\d+", r"\1#<id>", line) for line in actual]
    want = ["[" + (row if isinstance(row, str) else ", ".join(row)) + "]" for row in expected_lines]
    if actual != want:
        i = next((i for i, (a, b) in enumerate(zip(actual, want)) if a != b),
                 min(len(actual), len(want)))
        raise AssertionError((label, i, actual[i:i+1], want[i:i+1], source))
    r.count += len(want)


def run_ordered_normalized(r, source, expected_lines, *, label="", args=()):
    run_ordered(r, source, expected_lines, label=label, args=args, fresh=True)


class SpaceOracle:
    """Independent Python model of a flat Relay space.

    Records are stored chronologically (oldest first, newest last):
    - `add(rec)` appends at the end and returns `()`.
    - `remove(rec)` removes the earliest (oldest) exact occurrence, preserving
      relative order of all surviving occurrences, and always returns `()`.
    - `get_atoms()` and `match(...)` iterate newest-to-oldest (reverse storage
      order) and pin matches at entry before running branch bodies.
    """

    def __init__(self, initial=()):
        self.records = list(initial)

    def add(self, rec):
        self.records.append(rec)
        return "()"

    def remove(self, rec):
        for idx, existing in enumerate(self.records):
            if existing == rec:
                del self.records[idx]
                break
        return "()"

    def get_atoms(self):
        return [fmt_rec(rec) for rec in reversed(self.records)]

    def match_head(self, head, arity):
        """Pin all matching records of `(head ...)` in Relay's reverse insertion order."""
        return [rec[1:] for rec in reversed(self.records)
                if rec[0] == head and len(rec) - 1 == arity]

    def match_key(self, head, key):
        """Pin all `(head key val)` matches in Relay's reverse insertion order."""
        return [rec[2] for rec in reversed(self.records)
                if len(rec) == 3 and rec[0] == head and rec[1] == key]


def fmt_rec(rec):
    return "(" + " ".join(str(x) for x in rec) + ")"


def check_oracle_flat_workloads(r):
    """Compare exact ordered answers and final records against SpaceOracle on flat workloads."""
    # Workload 1: multi-record computed replacement, duplicates, and untouched neighbors on &s
    init1 = [
        ("slot", "a", 10),
        ("keep", "x", 99),
        ("slot", "b", 20),
        ("slot", "a", 10),
        ("slot", "c", 30),
        ("keep", "y", 77),
    ]
    oracle = SpaceOracle(init1)
    pinned = oracle.match_head("slot", 2)
    ans1 = []
    for k, v in pinned:
        nv = v * 2 + 1
        oracle.remove(("slot", k, v))
        oracle.add(("slot", k, nv))
        ans1.append(f"(Updated {k} {v} {nv})")

    lines = ["!(bind! &s (new-space))"]
    expected = ["()"]
    for rec in init1:
        lines.append(f"!(add-atom &s {fmt_rec(rec)})")
        expected.append("()")
    lines.append(
        "!(let* ((($k $v) (match &s (slot $k $v) ($k $v)))\n"
        "        ($nv (+ (* $v 2) 1))\n"
        "        ($_ (remove-atom &s (slot $k $v)))\n"
        "        ($_ (add-atom &s (slot $k $nv))))\n"
        "   (Updated $k $v $nv))"
    )
    expected.append(ans1)
    lines.append("!(get-atoms &s)")
    expected.append(oracle.get_atoms())
    run_ordered(r, "\n".join(lines), expected, label="oracle_workload_1_new_space")

    # Workload 2: same multi-step accumulation on &self via a user-defined function
    init2 = [
        ("edge", "a", "b", 1),
        ("edge", "b", "c", 2),
        ("edge", "a", "b", 1),
        ("edge", "a", "c", 4),
        ("cost", "a", 0),
        ("cost", "b", 0),
        ("keep", "marker", 7),
    ]
    oracle2 = SpaceOracle(init2)
    ans2 = []
    for u, v, w in oracle2.match_head("edge", 3):
        for cur in oracle2.match_key("cost", u):
            nxt = cur + w
            oracle2.remove(("cost", u, cur))
            oracle2.add(("cost", u, nxt))
            ans2.append(f"(Edge {u} {v} {w} {cur} {nxt})")
    final_costs2 = [f"(Cost {k} {val})" for k, val in oracle2.match_head("cost", 2)]
    final_edges2 = [f"(EdgeRow {u} {v} {w})" for u, v, w in oracle2.match_head("edge", 3)]
    final_keeps2 = [f"(Keep {k} {val})" for k, val in oracle2.match_head("keep", 2)]

    src2 = [
        "(= (accumulate-edges)\n"
        "   (let* ((($u $v $w) (match &self (edge $u $v $w) ($u $v $w)))\n"
        "          ($cur (match &self (cost $u $c) $c))\n"
        "          ($nxt (+ $cur $w))\n"
        "          ($_ (remove-atom &self (cost $u $cur)))\n"
        "          ($_ (add-atom &self (cost $u $nxt))))\n"
        "     (Edge $u $v $w $cur $nxt)))",
    ]
    for rec in init2:
        src2.append(fmt_rec(rec))
    src2.append("!(accumulate-edges)")
    src2.append("!(match &self (cost $k $v) (Cost $k $v))")
    src2.append("!(match &self (edge $u $v $w) (EdgeRow $u $v $w))")
    src2.append("!(match &self (keep $k $v) (Keep $k $v))")
    run_ordered(
        r,
        "\n".join(src2),
        [ans2, final_costs2, final_edges2, final_keeps2],
        label="oracle_workload_2_self_fn",
    )

    # Workload 3: deterministic randomized flat multi-record edit programs
    rng = random.Random(20261228)
    keys = ("a", "b", "c", "d")
    for trial in range(8):
        oracle_t = SpaceOracle()
        prog = [
            "(= (step-read-edit $s $tag $delta)\n"
            "   (let* (($v (match $s (cell $tag $v) $v))\n"
            "          ($nv (+ $v $delta))\n"
            "          ($_ (remove-atom $s (cell $tag $v)))\n"
            "          ($_ (add-atom $s (cell $tag $nv))))\n"
            "     (Bump $tag $v $nv)))",
            "!(bind! &s (new-space))",
        ]
        exp = ["()"]

        # Seed with duplicates and distinct tags in mixed order
        for _ in range(10):
            k = rng.choice(keys)
            v = rng.randint(1, 4)
            rec = ("cell", k, v) if rng.random() < 0.75 else ("pin", k, v)
            prog.append(f"!(add-atom &s {fmt_rec(rec)})")
            exp.append(oracle_t.add(rec))

        # Interleave reads, withdrawals (present & missing), additions, and let* replacements
        for _ in range(14):
            op = rng.choice(("bump", "remove", "remove_miss", "add", "snapshot"))
            k = rng.choice(keys)
            if op == "bump":
                delta = rng.randint(1, 5)
                prog.append(f"!(step-read-edit &s {k} {delta})")
                vals = oracle_t.match_key("cell", k)
                answers = []
                for v in vals:
                    nv = v + delta
                    oracle_t.remove(("cell", k, v))
                    oracle_t.add(("cell", k, nv))
                    answers.append(f"(Bump {k} {v} {nv})")
                if answers:
                    exp.append(answers)
            elif op == "remove":
                existing = [rec for rec in oracle_t.records if rec[0] == "cell"]
                target = rng.choice(existing) if existing else ("cell", k, 999)
                prog.append(f"!(remove-atom &s {fmt_rec(target)})")
                exp.append(oracle_t.remove(target))
            elif op == "remove_miss":
                target = ("cell", k, 9999)
                prog.append(f"!(remove-atom &s {fmt_rec(target)})")
                exp.append(oracle_t.remove(target))
            elif op == "add":
                rec = ("cell", k, rng.randint(1, 5))
                prog.append(f"!(add-atom &s {fmt_rec(rec)})")
                exp.append(oracle_t.add(rec))
            else:
                prog.append("!(get-atoms &s)")
                if oracle_t.records:
                    exp.append(oracle_t.get_atoms())

        prog.append("!(get-atoms &s)")
        if oracle_t.records:
            exp.append(oracle_t.get_atoms())
        run_ordered(r, "\n".join(prog), exp, label=f"oracle_random_trial_{trial}")

    # Workload 4: larger flat multi-record space (64 records, duplicates, neighbors)
    # large enough to exercise indexed lookup alongside linear scan
    oracle4 = SpaceOracle()
    prog4 = [
        "(= (revalue-tag $s $tag)\n"
        "   (let* (($v (match $s (item $tag $v) $v))\n"
        "          ($nv (+ (* $v 2) 3))\n"
        "          ($_ (remove-atom $s (item $tag $v)))\n"
        "          ($_ (add-atom $s (item $tag $nv))))\n"
        "     (Revalued $tag $v $nv)))",
        "!(bind! &s (new-space))",
    ]
    exp4 = ["()"]
    tags = ("k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7")
    for idx in range(64):
        tag = tags[idx % len(tags)]
        rec = ("item", tag, (idx % 5) + 1) if idx % 4 != 3 else ("note", tag, idx)
        prog4.append(f"!(add-atom &s {fmt_rec(rec)})")
        exp4.append(oracle4.add(rec))
    for target_tag in ("k0", "k2", "k5"):
        prog4.append(f"!(revalue-tag &s {target_tag})")
        ans = []
        for v in oracle4.match_key("item", target_tag):
            nv = v * 2 + 3
            oracle4.remove(("item", target_tag, v))
            oracle4.add(("item", target_tag, nv))
            ans.append(f"(Revalued {target_tag} {v} {nv})")
        exp4.append(ans)
    prog4.append("!(get-atoms &s)")
    exp4.append(oracle4.get_atoms())
    run_ordered(r, "\n".join(prog4), exp4, label="oracle_workload_4_indexed_scale")


def check_duplicate_withdrawals_and_missing_removal(r):
    """Exact single-occurrence oldest removal with intervening records and missing-removal result."""
    # Exact 6-record sequence with 3 duplicates separated by distinct intervening records
    init = [
        ("m", 1, "a"),
        ("m", 2, "x"),
        ("m", 1, "a"),
        ("m", 3, "y"),
        ("m", 1, "a"),
        ("m", 4, "z"),
    ]
    oracle = SpaceOracle()
    prog = ["!(bind! &s (new-space))"]
    exp = ["()"]
    for rec in init:
        prog.append(f"!(add-atom &s {fmt_rec(rec)})")
        exp.append(oracle.add(rec))

    # Baseline order check
    prog.append("!(get-atoms &s)")
    exp.append(oracle.get_atoms())
    prog.append("!(match &s (m $i $v) ($i $v))")
    exp.append([f"({i} {v})" for i, v in oracle.match_head("m", 2)])

    # Missing removal before any hit: returns exact `()` and leaves every record intact
    prog.append("!(MissBefore (remove-atom &s (m 9 none)))")
    exp.append(f"(MissBefore {oracle.remove(('m', 9, 'none'))})")
    prog.append("!(get-atoms &s)")
    exp.append(oracle.get_atoms())

    # Remove duplicates one by one; verify oldest occurrence disappears while survivors stay ordered
    for step in range(1, 5):
        prog.append(f"!(Drop{step} (remove-atom &s (m 1 a)))")
        exp.append(f"(Drop{step} {oracle.remove(('m', 1, 'a'))})")
        prog.append("!(get-atoms &s)")
        exp.append(oracle.get_atoms())
        prog.append("!(match &s (m $i $v) ($i $v))")
        exp.append([f"({i} {v})" for i, v in oracle.match_head("m", 2)])

    run_ordered(r, "\n".join(prog), exp, label="duplicate_withdrawals_intervening_new_space")

    # Duplicate withdrawals on &self + missing removal continuation inside let*
    src_self = """
(= (try-drop-missing $s $k)
   (let* (($res (remove-atom $s (slot $k 999)))
          ($val (match $s (slot $k $v) $v)))
     (AfterMiss $k $res $val)))
(item a 1)
(item b 2)
(item a 1)
(item c 3)
(item a 1)
!(match &self (item $k $v) ($k $v))
!(Hit (remove-atom &self (item a 1)))
!(match &self (item $k $v) ($k $v))
!(Miss (remove-atom &self (item z 0)))
!(match &self (item $k $v) ($k $v))
!(bind! &s (new-space))
!(add-atom &s (slot a 10))
!(add-atom &s (slot b 20))
!(try-drop-missing &s a)
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_self,
        [
            ["(a 1)", "(c 3)", "(a 1)", "(b 2)", "(a 1)"],
            "(Hit ())",
            ["(a 1)", "(c 3)", "(a 1)", "(b 2)"],
            "(Miss ())",
            ["(a 1)", "(c 3)", "(a 1)", "(b 2)"],
            "()",
            "()",
            "()",
            "(AfterMiss a () 10)",
            ["(slot b 20)", "(slot a 10)"],
        ],
        label="duplicate_withdrawals_self_and_missing_letstar",
    )


def check_letstar_computed_replacement(r):
    """Reading and replacing at computed values with let*, including multi-step and comma reads."""
    src = """
(= (reprice $s $tax)
   (let* ((($k $base) (match $s (price $k $base) ($k $base)))
          ($next (+ (* $base 3) $tax))
          ($_ (remove-atom $s (price $k $base)))
          ($_ (add-atom $s (price $k $next)))
          ($after (match $s (price $k $w) $w)))
     (Repriced $k $base $next $after)))
!(bind! &s (new-space))
!(add-atom &s (price apple 4))
!(add-atom &s (price pear 7))
!(add-atom &s (price apple 4))
!(add-atom &s (label keep))
!(reprice &s 2)
!(get-atoms &s)
"""
    # Pinned matches (reverse order): (apple, 4), (pear, 7), (apple, 4).
    # First (apple, 4) removes oldest (apple, 4) and adds (apple, 14);
    # re-reading (price apple $w) sees BOTH the newly added (apple, 14) and remaining (apple, 4)!
    # Second (pear, 7) replaces with (pear, 23); re-read sees 23.
    # Third (apple, 4) removes the remaining (apple, 4) and adds a second (apple, 14);
    # re-read sees BOTH (apple, 14) occurrences!
    run_ordered(
        r,
        src,
        [
            "()", "()", "()", "()", "()",
            [
                "(Repriced apple 4 14 14)",
                "(Repriced apple 4 14 4)",
                "(Repriced pear 7 23 23)",
                "(Repriced apple 4 14 14)",
                "(Repriced apple 4 14 14)",
            ],
            [
                "(price apple 14)",
                "(price pear 23)",
                "(price apple 14)",
                "(label keep)",
            ],
        ],
        label="letstar_computed_replacement_with_duplicates",
    )

    # Comma-pattern read + computed replacement via let*
    src_comma = """
!(bind! &s (new-space))
!(add-atom &s (rate a 2))
!(add-atom &s (rate b 5))
!(add-atom &s (qty a 3))
!(add-atom &s (qty b 4))
!(let* ((($k $rt $q) (match &s (, (rate $k $rt) (qty $k $q)) ($k $rt $q)))
        ($tot (* $rt $q))
        ($_ (remove-atom &s (qty $k $q)))
        ($_ (add-atom &s (billed $k $tot))))
   (Bill $k $tot))
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_comma,
        [
            "()", "()", "()", "()", "()",
            ["(Bill b 20)", "(Bill a 6)"],
            ["(billed a 6)", "(billed b 20)", "(rate b 5)", "(rate a 2)"],
        ],
        label="letstar_comma_computed_replacement",
    )


def check_pinned_alternatives_see_earlier_edits(r):
    """Pinned outer alternatives keep their stream while later bodies observe earlier edits."""
    # Case A: outer match pins jobs; earlier body updates (acc ...) AND spawns a new (job ...)
    # Outer must NOT scan spawned jobs, while later branches MUST see the updated (acc ...).
    src_a = """
!(bind! &s (new-space))
!(add-atom &s (job first 1))
!(add-atom &s (job second 2))
!(add-atom &s (job third 3))
!(add-atom &s (acc 0))
!(let* ((($tag $d) (match &s (job $t $n) ($t $n)))
        ($cur (match &s (acc $c) $c))
        ($nxt (+ $cur $d))
        ($_ (remove-atom &s (acc $cur)))
        ($_ (add-atom &s (acc $nxt)))
        ($_ (add-atom &s (job spawned $nxt))))
   (Step $tag $cur $nxt))
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_a,
        [
            "()", "()", "()", "()", "()",
            ["(Step third 0 3)", "(Step second 3 5)", "(Step first 5 6)"],
            [
                "(job spawned 6)", "(acc 6)",
                "(job spawned 5)", "(job spawned 3)",
                "(job third 3)", "(job second 2)", "(job first 1)",
            ],
        ],
        label="pinned_outer_ignores_spawned_inner_sees_acc",
    )

    # Case B: outer match removes a row belonging to a LATER pinned outer branch!
    # The later outer branch STILL executes because outer match pinned it at entry,
    # while its inner match sees that the row was already removed.
    src_b = """
!(bind! &s (new-space))
!(add-atom &s (row a 1))
!(add-atom &s (row b 2))
!(add-atom &s (row c 3))
!(let* ((($k $v) (match &s (row $k $v) ($k $v)))
        ($_ (if (== $k c) (remove-atom &s (row a 1)) ()))
        ($still (match &s (row $rk $rv) $rk)))
   (Visit $k $still))
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_b,
        [
            "()", "()", "()", "()",
            [
                "(Visit c c)", "(Visit c b)",
                "(Visit b c)", "(Visit b b)",
                "(Visit a c)", "(Visit a b)",
            ],
            ["(row c 3)", "(row b 2)"],
        ],
        label="pinned_outer_runs_after_victim_removed_inner_sees_removal",
    )

    # Case C: outer task match drains tokens via inner match + remove-atom
    src_c = """
(= (drain $s)
   (let* (($k (match $s (task $k) $k))
          ($live (match $s (token $t) $t))
          ($_ (remove-atom $s (token $live))))
     (Took $k $live)))
!(bind! &s (new-space))
!(add-atom &s (task first))
!(add-atom &s (task second))
!(add-atom &s (task third))
!(add-atom &s (token alpha))
!(add-atom &s (token beta))
!(drain &s)
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_c,
        [
            "()", "()", "()", "()", "()", "()",
            ["(Took third beta)", "(Took third alpha)"],
            ["(task third)", "(task second)", "(task first)"],
        ],
        label="pinned_outer_drain_tokens_visible_to_later_outer",
    )

    # Case D: amb alternatives where earlier branch edits and later branches read live state
    src_d = """
!(bind! &s (new-space))
!(add-atom &s (flag init))
!(let $step (amb first second third)
   (match &s (flag $cur)
     (let* (($_ (remove-atom &s (flag $cur)))
            ($_ (add-atom &s (flag $step))))
       (Saw $step $cur))))
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_d,
        [
            "()", "()",
            ["(Saw first init)", "(Saw second first)", "(Saw third second)"],
            ["(flag third)"],
        ],
        label="pinned_amb_later_body_sees_earlier_edit",
    )


def check_repeated_match_variable_shared_with_later_read(r):
    """Repeated match variables reject unequal tuples and share the binding with later edits/reads."""
    src_new = """
(= (advance-pairs $s)
   (let* (($x (match $s (pair $k $k) $k))
          ($n (match $s (score $x $v) $v))
          ($next (+ $n 10))
          ($_ (remove-atom $s (score $x $n)))
          ($_ (add-atom $s (score $x $next)))
          ($seen (match $s (score $x $w) $w)))
     (Hit $x $n $seen)))
!(bind! &s (new-space))
!(add-atom &s (pair a a))
!(add-atom &s (pair a b))
!(add-atom &s (pair b b))
!(add-atom &s (pair c d))
!(add-atom &s (pair a a))
!(add-atom &s (score a 1))
!(add-atom &s (score b 2))
!(advance-pairs &s)
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_new,
        [
            "()", "()", "()", "()", "()", "()", "()", "()",
            ["(Hit a 1 11)", "(Hit b 2 12)", "(Hit a 11 21)"],
            [
                "(score a 21)", "(score b 12)",
                "(pair a a)", "(pair c d)", "(pair b b)", "(pair a b)", "(pair a a)",
            ],
        ],
        label="repeated_var_new_space_shared_with_edit_and_reread",
    )

    # 3-way repeated variable + comma-join repeated variable on &self
    src_self = """
(tri p p p)
(tri p q p)
(tri q q q)
(tri p p q)
(val p 5)
(val q 9)
!(let* (($x (match &self (, (tri $k $k $k) (val $k $v)) ($k $v)))
        (($k $v) $x)
        ($nv (* $v 2))
        ($_ (remove-atom &self (val $k $v)))
        ($_ (add-atom &self (val $k $nv)))
        ($reread (match &self (val $k $w) $w)))
   (Tri $k $v $reread))
!(match &self (val $k $v) (Val $k $v))
"""
    run_ordered(
        r,
        src_self,
        [
            ["(Tri q 9 18)", "(Tri p 5 10)"],
            ["(Val p 10)", "(Val q 18)"],
        ],
        label="repeated_var_triple_and_comma_self",
    )


def check_no_replay_after_unsuccessful_continuation(r):
    """Edits before an empty/failed continuation run once with no rollback and no replay."""
    src = """
!(bind! &s (new-space))
!(add-atom &s (seed 1))
!(add-atom &s (seed 2))
!(add-atom &s (seed 3))
!(let* (($i (match &s (seed $n) $n))
        ($_ (add-atom &s (touched $i)))
        ($never (match &s (absent $x) $x)))
   (Impossible $i $never))
!(get-atoms &s)
!(let* (($i (match &s (seed $n) $n))
        ($_ (remove-atom &s (touched $i)))
        ($_ (add-atom &s (marked $i))))
   (if (== $i 2) (empty) (if (== $i 1) (fail) (Survived $i))))
!(get-atoms &s)
"""
    # Seeds match in reverse order: 3, 2, 1.
    # First query adds (touched 3), (touched 2), (touched 1), then inner match is empty (0 lines printed).
    # Second query removes each (touched $i) once and adds (marked 3), (marked 2), (marked 1):
    #   i=3 -> (Survived 3); i=2 -> (empty); i=1 -> (fail). No rollback, no replay.
    run_ordered(
        r,
        src,
        [
            "()", "()", "()", "()",
            [
                "(touched 1)", "(touched 2)", "(touched 3)",
                "(seed 3)", "(seed 2)", "(seed 1)",
            ],
            ["(Survived 3)"],
            [
                "(marked 1)", "(marked 2)", "(marked 3)",
                "(seed 3)", "(seed 2)", "(seed 1)",
            ],
        ],
        label="no_replay_empty_match_empty_and_fail",
    )

    # First amb branch edits and then hits (empty); second branch observes the edit exactly once.
    src_amb = """
!(bind! &s (new-space))
!(add-atom &s (state 0))
!(amb (let* (($v (match &s (state $n) $n))
             ($nv (+ $v 1))
             ($_ (remove-atom &s (state $v)))
             ($_ (add-atom &s (state $nv)))
             ($_ (add-atom &s (log first-ran))))
        (empty))
      (let* (($v (match &s (state $n) $n))
             ($logs (match &s (log $t) $t)))
        (SecondSaw $v $logs)))
!(get-atoms &s)
"""
    run_ordered(
        r,
        src_amb,
        [
            "()", "()",
            ["(SecondSaw 1 first-ran)"],
            ["(log first-ran)", "(state 1)"],
        ],
        label="no_replay_amb_failing_branch_edit_visible_once",
    )


def check_refusal_and_boundary_controls(r):
    """Refusal and boundary controls: shadowed operators, code as data, open vars & declarations."""
    # 1a. Static equation shadowing `match` inside a function combining match + add-atom
    run_ordered_normalized(
        r,
        """
(= (match $s $p $b) (ShadowMatch $p))
(= (work $s)
   (let* (($x (match $s (slot $k) $k))
          ($_ (add-atom $s (seen $x))))
     $x))
!(bind! &s (new-space))
!(add-atom &s (slot a))
!(work &s)
!(get-atoms &s)
""",
        [
            "()", "()",
            "(ShadowMatch (slot $k#<id>))",
            ["(seen (ShadowMatch (slot $k#<id>)))", "(slot a)"],
        ],
        label="boundary_static_shadow_match_in_fn",
    )

    # 1b. Dynamic equation shadowing `match` installed AFTER a helper already ran natively
    run_ordered_normalized(
        r,
        """
(= (read-slot $s) (match $s (slot $k) $k))
!(bind! &s (new-space))
!(add-atom &s (slot a))
!(read-slot &s)
!(add-atom &self (= (match $s $p $b) (DynShadow $p)))
!(read-slot &s)
""",
        [
            "()", "()",
            "a",
            "()",
            "(DynShadow (slot $k#<id>))",
        ],
        label="boundary_dynamic_shadow_match_after_warm_call",
    )

    # 1c. Shadowing `get-atoms` by equation
    run_ordered(
        r,
        """
(= (get-atoms $s) (ShadowGet $s))
!(bind! &s (new-space))
!(add-atom &s (p 1))
!(get-atoms &s)
""",
        ["()", "()", "(ShadowGet <space 1>)"],
        label="boundary_shadow_get_atoms",
    )

    # 1d. Lexical `fn` parameter shadowing `match`, `add-atom`, and `remove-atom`
    run_ordered(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!((fn match (match &s)) (fn s (ShadowFnMatch s)))
!((fn add-atom (add-atom &s)) (fn s (ShadowFnAdd s)))
!((fn remove-atom (remove-atom &s)) (fn s (ShadowFnRem s)))
!(get-atoms &s)
""",
        [
            "()", "()",
            "(ShadowFnMatch <space 1>)",
            "(ShadowFnAdd <space 1>)",
            "(ShadowFnRem <space 1>)",
            "(keep 1)",
        ],
        label="boundary_fn_param_shadow_operators",
    )

    # 1e. `bind!` redirection of effect operators refuses cleanly without mutating the space
    run_ordered(
        r,
        """
(= (my-add $s $x) (BoundAdd $x))
(= (put $s) (add-atom $s (nope 2)))
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(bind! add-atom my-add)
!(put &s)
""",
        ["()", "()", "()", "(Error (my-add <space 1> (nope 2)) MalformedEffect)"],
        label="boundary_bind_redirect_add_atom",
    )
    run_ordered(
        r,
        """
(= (my-add $s $x) (BoundAdd $x))
(= (put $s) (add-atom $s (nope 2)))
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(bind! add-atom my-add)
!(take (work:live (put &s)) 1)
!(get-atoms &s)
""",
        [
            "()", "()", "()",
            "(Page () (fault (Error (my-add <space 1> (nope 2)) MalformedEffect)))",
            "(keep 1)",
        ],
        label="boundary_bind_redirect_add_atom_preserves_space",
    )
    run_ordered(
        r,
        """
(= (my-rem $s $x) (BoundRem $x))
(= (drop $s) (remove-atom $s (keep 1)))
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(bind! remove-atom my-rem)
!(drop &s)
""",
        ["()", "()", "()", "(Error (my-rem <space 1> (keep 1)) MalformedEffect)"],
        label="boundary_bind_redirect_remove_atom",
    )
    run_ordered(
        r,
        """
(= (my-rem $s $x) (BoundRem $x))
(= (drop $s) (remove-atom $s (keep 1)))
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(bind! remove-atom my-rem)
!(take (work:live (drop &s)) 1)
!(get-atoms &s)
""",
        [
            "()", "()", "()",
            "(Page () (fault (Error (my-rem <space 1> (keep 1)) MalformedEffect)))",
            "(keep 1)",
        ],
        label="boundary_bind_redirect_remove_atom_preserves_space",
    )

    # 1f. Read-only `collapse` collection refuses both `add-atom` and `remove-atom` without editing
    run_ordered(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(collapse (let $_ (add-atom &s (nope 2)) done))
""",
        ["()", "()", "(Error (add-atom &s (nope 2)) ReadOnlyCollection)"],
        label="boundary_collapse_readonly_add",
    )
    run_ordered(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(take (work:live (collapse (let $_ (add-atom &s (nope 2)) done))) 1)
!(take (work:live (collapse (let $_ (remove-atom &s (keep 1)) done))) 1)
!(get-atoms &s)
""",
        [
            "()", "()",
            "(Page () (fault (Error (add-atom &s (nope 2)) ReadOnlyCollection)))",
            "(Page () (fault (Error (remove-atom &s (keep 1)) ReadOnlyCollection)))",
            "(keep 1)",
        ],
        label="boundary_collapse_readonly_preserves_space",
    )
    run_ordered(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(collapse (let $_ (remove-atom &s (keep 1)) done))
""",
        ["()", "()", "(Error (remove-atom &s (keep 1)) ReadOnlyCollection)"],
        label="boundary_collapse_readonly_remove",
    )

    # 2. Code as data: stored effect/binder atoms stay inert through add, match-return, and remove
    run_ordered(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (keep 1))
!(add-atom &s (cmd (add-atom &s (poison 99))))
!(add-atom &s (cmd (remove-atom &s (keep 1))))
!(add-atom &s (cmd (fn x (+ x 1))))
!(add-atom &s (expr (+ 1 2)))
!(let $v 4 (add-atom &s (inert (+ $v 1))))
!(match &s (cmd $c) $c)
!(remove-atom &s (cmd (add-atom &s (poison 99))))
!(get-atoms &s)
!(match &s (keep $k) (Keep $k))
""",
        [
            "()", "()", "()", "()", "()", "()", "()",
            [
                "(Lam (+ (idx 0) 1))",
                "(remove-atom &s (keep 1))",
                "(add-atom &s (poison 99))",
            ],
            "()",
            [
                "(inert (+ 4 1))",
                "(expr (+ 1 2))",
                "(cmd (Lam (+ (idx 0) 1)))",
                "(cmd (remove-atom &s (keep 1)))",
                "(keep 1)",
            ],
            "(Keep 1)",
        ],
        label="boundary_code_as_data_inert",
    )

    # 3a. Open-variable records: alpha-exact removal (does NOT confuse unifiability with equality)
    run_ordered_normalized(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (open b))
!(add-atom &s (open $x))
!(add-atom &s (open c))
!(get-atoms &s)
!(remove-atom &s (open $y))
!(get-atoms &s)
""",
        [
            "()", "()", "()", "()",
            ["(open c)", "(open $x#<id>)", "(open b)"],
            "()",
            ["(open c)", "(open b)"],
        ],
        label="boundary_open_var_alpha_exact_remove",
    )
    run_ordered_normalized(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (open $x))
!(add-atom &s (open b))
!(add-atom &s (open c))
!(match &s (open $v) (Hit $v))
!(remove-atom &s (open b))
!(get-atoms &s)
""",
        [
            "()", "()", "()", "()",
            ["(Hit c)", "(Hit b)", "(Hit $x#<id>)"],
            "()",
            ["(open c)", "(open $x#<id>)"],
        ],
        label="boundary_ground_remove_preserves_open_var",
    )

    # 3b. Escaping variable introduced inside a let* + match + add-atom body
    run_ordered_normalized(
        r,
        """
!(bind! &s (new-space))
!(add-atom &s (tag p))
!(add-atom &s (tag q))
!(let* (($k (match &s (tag $k) $k))
        ($_ (add-atom &s (box $k $esc))))
   (Made $k $esc))
!(get-atoms &s)
!(match &s (box $k $v) (Read $k $v))
""",
        [
            "()", "()", "()",
            ["(Made q $esc#<id>)", "(Made p $esc#<id>)"],
            ["(box p $esc#<id>)", "(box q $esc#<id>)", "(tag q)", "(tag p)"],
            ["(Read p $esc#<id>)", "(Read q $esc#<id>)"],
        ],
        label="boundary_escaping_var_in_edit_and_read",
    )

    # 3c. Interleaved equation `=` and type declaration `:` edits on &self
    # Replacing `mult` inside the first pinned branch MUST change what the second pinned branch computes.
    run_ordered(
        r,
        """
(: foo Int)
(= (mult $x) (* $x 2))
(job a 3)
(job b 4)
!(let* ((($k $n) (match &self (job $k $n) ($k $n)))
        ($r (mult $n))
        ($_ (remove-atom &self (= (mult $x) (* $x 2))))
        ($_ (add-atom &self (= (mult $x) (* $x 10)))))
   (Job $k $n $r))
!(add-atom &self (: bar Int))
!(remove-atom &self (: foo Int))
!(match &self (: $name $ty) (Decl $name $ty))
""",
        [
            ["(Job b 4 8)", "(Job a 3 30)"],
            "()",
            "()",
            "(Decl bar Int)",
        ],
        label="boundary_interleaved_equation_and_declaration_edits",
    )


def check_effect_routes(r):
    # A final match by itself would make a misleading positive trace.
    # Trace the update without it, then check the store in a separate run.
    update = """
        (= (tick $n) (if (== $n 0) (match &self (counter $x) $x)
           (let* (($x (match &self (counter $y) $y))
                  ($r (remove-atom &self (counter $x)))
                  ($z (+ $x 1))
                  ($s (add-atom &self (counter $z))))
             (tick (- $n 1)))))
        (counter 0)
        !(tick 250)
    """
    for mode in ("", "CETTA_PREPARED_PURE_REFERENCE"):
        env = dict(os.environ, CETTA_PETTA_MACHINE_STATS="1")
        for flag in ("CETTA_PREPARED_PURE_REFERENCE", "CETTA_OPEN_EQUATIONS_REFERENCE"):
            env.pop(flag, None)
        if mode:
            env[mode] = "1"
        result = subprocess.run([r.binary, "--lang", "relay", "-e", update],
                                text=True, capture_output=True, timeout=30, env=env)
        calls = re.findall(r"^PETTA_MACHINE_STATS .*? goal_host=(\d+)\b.*? answers=(\d+)\b",
                           result.stderr, re.M)
        if result.returncode or result.stdout != "[250]\n" or calls != ([] if mode else [("500", "1")]):
            raise AssertionError((mode, result.returncode, result.stdout, calls, result.stderr[:240]))
        r.count += 1
    run_ordered(r, update + "!(match &self (counter $v) (Remaining $v))",
                ["250", "(Remaining 250)"], label="single_update")

    for op in ("add-atom", "remove-atom"):
        run_ordered(r, f"(c 2) !(bind! {op} other) !(let $z ({op} &self (c 2)) (Did $z))",
                    ["()", "(Error (other &self (c 2)) MalformedEffect)"], label="rebound_" + op)
    run_ordered(r, """
        (c 7)
        !(bind! &self (new-space))
        !(let $z (add-atom &self (c 2)) (Did $z))
        !(match &self (c $n) $n)
    """, ["()", "(Did ())", ["2", "7"]], label="self_is_lexical")
    run_ordered(r, """
        !(bind! + other)
        !(let $n (+ 2 3) (add-atom &self (k $n)))
        !(match &self (k $n) $n)
    """, ["()", "()", "(other 2 3)"], label="rebound_operator")

    # A scalar operation can overflow a word, stay as syntax or return
    # an Error value. Neither a lost edit nor two copies is acceptable.
    for value, expression, expected in (
        ("9223372036854775807", "(+ $x 1)", "9223372036854775808"),
        ("a", "(+ $x 1)", "(+ a 1)"),
        ("a", "(< $x 1)", "(< a 1)"),
        ("a", "(if $x yes no)", "(if a yes no)"),
        ("False", "(+ $x 1)", "(Error (+ False 1) (BadArgType 1 Number Bool))"),
    ):
        body = (f"(let* (($before (add-atom &self (mark 1))) ($y {expression}) "
                "($after (add-atom &self (mark 2)))) (Got $y))")
        for query in (f"(c {value}) !(match &self (c $x) {body})",
                      f"(= (probe $x) {body}) !(probe {value})"):
            run_ordered(r, query + " !(match &self (mark $i) $i)",
                        [f"(Got {expected})", ["2", "1"]], label="after_effect")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    r = Relay(args.binary)
    check_oracle_flat_workloads(r)
    check_duplicate_withdrawals_and_missing_removal(r)
    check_letstar_computed_replacement(r)
    check_pinned_alternatives_see_earlier_edits(r)
    check_repeated_match_variable_shared_with_later_read(r)
    check_no_replay_after_unsuccessful_continuation(r)
    check_refusal_and_boundary_controls(r)
    check_effect_routes(r)
    print(f"PASS: {r.count} ordinary Relay edit observations")


if __name__ == "__main__":
    main()
