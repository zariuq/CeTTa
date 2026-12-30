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
from check_dependent_fields import check_dependent_fields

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


def check_symbolic_inputs(r):
    # The unseen second answer depends both on the arrow and on no
    # clause matching either the original or the converted input.
    for name, edit in (
        ("declaration", "(remove-atom &self (: first (-> Nat Nat)))"),
        ("ordinary", "(add-atom &self (= (first 0) (add-atom &self touched)))"),
        ("converted", "(add-atom &self (= (first zero) (add-atom &self touched)))"),
    ):
        for term in ("(first 0)", "(quote (first 0))"):
            run_ordered(r, f"""
                (: first (-> Nat Nat)) (= (first 3) 1)
                (: any (-> Nat Nat)) (= (any $x) 7) (= (any $x) 8)
                !(bind! &read (search (any {term})))
                !(take &read 1 20000)
                !(work:revalidate &read)
                !(add-atom &self (weather hot))
                !(work:revalidate &read)
                !{edit}
                !(work:revalidate &read)
                !(take &read 3 20000)
                !(any (quote (first 0)))
                !(count (reify (match &self touched yes)))
            """, ["()", "(Page (8) more)", "current", "()", "revalidated",
                  "()", "invalidated", "invalidated",
                  "(Residual unknown (type:check (first 0) Nat))", "0"],
                label=f"symbolic input {name} {term}")


def check_denial_at_cuts(r, label, setup, initial, job, error, finish, suffix, cuts):
    """Spend the first budget at every cut. A second visit owes exactly one denial."""
    for fuel in range(1, cuts + 1):
        source = f"{setup} !(take {job} 8 {fuel}) !(take {job} 8 20000) {finish}"
        reply = r.execute(source)
        denied = f"(Page ({error}) complete)"
        pages = reply.stdout.splitlines()
        if reply.returncode or reply.stderr or not any(
            pages == [f"[{row}]" for row in [*initial, *pair, *suffix]]
            for pair in (("(Page () paused)", denied), (denied, "(Page () complete)"))
        ):
            raise AssertionError((label, fuel, reply))
        r.count += 2


def check_live_arrows(r):
    """A missing producer arrow can arrive after the caller has run effects."""
    for role, body, call, success, writes in (
        ("input", "(= (any $x) 7) (= (any $x) 8)", "(any (first 5))",
         "(Seen 8) (Seen 7)", [["7", "8"]]),
        ("result", "(= (any $x) (let $_ (add-atom &self body) (first $x)))", "(any 5)",
         "(Seen (first 5))", ["(first 5)"]),
    ):
        start = f"""
            (= (first 0) 1)
            (: any (-> Nat Nat)) {body}
            !(bind! &read (work:live
                (let* (($_ (add-atom &self before)) ($y {call})
                       ($_ (add-atom &self (after $y)))) (Seen $y))))
            !(take &read 8 20000)
            !(bind! &front (work:view &read))
            !(work:obligations &read)
            !(add-atom &self (weather hot))
            !(take &read 8 20000)
            !(== &front (work:view &read))
        """
        initial = ["()", "(Page () waiting)", "()", "(Protected)", "()", "(Page () waiting)", "True"]
        end = """
            !(take &read 8 20000)
            !(take &read 8 20000)
            !(count (reify (match &self before yes)))
            !(count (reify (match &self body yes)))
            !(count (reify (match &self touched yes)))
            !(match &self (after $y) $y)
        """
        counts = ["1", "1" if role == "result" else "0", "0"]
        add = "!(add-atom &self (: first (-> Nat Nat)))"
        wrong = "!(add-atom &self (: first (-> Nat Bool)))"
        change = "!(add-atom &self (= (first 5) (add-atom &self touched)))"
        stale = "(Residual stale-type-check (type:check (first 5) Nat))"
        error = "(Error (first 5) (TypeMismatch Nat))"
        for edit, reply, expected, suffix in (
            (add, ["()"], success, writes),
            (wrong, ["()"], error, []),
            (change, ["()"], stale, []),
            ("!(remove-atom &self (: any (-> Nat Nat)))" + add, ["()", "()"], stale, []),
            (add + "!(take &read 8 2)" + change, ["()", "(Page () paused)", "()"], stale, []),
            ("!(bind! &next (work:transfer &read)) !(take &read 8)" + add,
             ["()", "moved", "()"], success, writes),
        ):
            finish = end.replace("&read", "&next") if "transfer" in edit else end
            run_ordered(r, start + edit + finish, [
                *initial, *reply, f"(Page ({expected}) complete)", "(Page () complete)",
                *counts, *suffix], label=f"live {role} {edit}")
        check_denial_at_cuts(r, role, start + wrong, [*initial, "()"], "&read", error,
                             end.replace("!(take &read 8 20000)", ""), counts, 224)


def check_revised_waits(r):
    """Keep earlier observations, including misses, specific to each alternative."""
    preamble = """
        (= (first 3) 1) (: check-call (-> Nat Nat))
        (= (check-call $x) (let $_ (add-atom &self ran) 42))
        (= (prior 8) 6)
        (= (unused 8) 4)
        (= (helper $n) (prior $n))
        (= (failed $n) (miss $n)) (= (miss 4) (empty))
    """
    claim = "(type:check (Refl zero) (Id Nat (twice zero) zero))"
    arithmetic = """
        (: scale (-> Nat Nat)) (= (scale $n) (+ $n $n))
        (: twice (-> Nat Nat)) (= (twice $n) (scale $n))
    """
    start = """
        !(bind! &read (work:live (let* (($_ (add-atom &self started)) ($x PREVIOUS))
                                          (check-call INPUT))))
        !(take &read 8 20000)
        !(bind! &front (work:view &read))
    """
    end = """
        !(take &read 8 20000)
        !(== &front (work:view &read))
        !(add-atom &self (: first (-> Nat Nat)))
        !(take &read 8 20000)
        !(count (reify (match &self started yes)))
        !(count (reify (match &self ran yes)))
    """
    waiting = "(Page () waiting)"
    stale = "(Page ((Residual stale-type-check (type:check (first 0) Nat))) complete)"
    earlier = "(if True (helper 8) (unused 8))"
    for before, edit, survives in (
        (earlier, "!(add-atom &self (= (unused 9) 4))", True),
        (earlier, "!(remove-atom &self (= (unused 8) 4))", True),
        (earlier, "!(remove-atom &self (= (prior 8) 6))", False),
        (earlier, "!(add-atom &self (= (helper 8) 6))", False),
        (earlier, "!(add-atom &self (= (check-call 5) 9))", False),
        ("(absent 8)", "!(add-atom &self (= (absent 8) 6))", False),
        ("(count (reify (failed 4)))", "!(add-atom &self (= (miss 4) 6))", False),
        ("(case (failed 4) ((Empty 6) ($_ 7)))", "!(add-atom &self (= (miss 4) 6))", False),
        ("(case (failed 4) ((Empty 6) ($_ 7)))", "!(add-atom &self (= (unused 8) 6))", True),
        (claim, "!(add-atom &self (= (scale 8) 6))", False),
        (claim, "!(add-atom &self (= (unused 8) 6))", True),
        (earlier, "!(add-atom &self (: prior (-> Nat Bool)))", False),
        (earlier, "!(add-atom &self (: (Strategy prior) (demand eager)))", False),
        (earlier, "!(add-atom &self (: Counter (Inductive 0 (Sort 0) (Constructors (origin Counter)))))", False),
        (earlier, "!(add-atom &self (= (first 0) (add-atom &self ran)))", False),
        (earlier, "!(add-atom &self (= (first zero) (add-atom &self ran)))", False),
    ):
        for term in ("(first 0)", "(quote (first 0))"):
            source = preamble + (arithmetic if before == claim else "")
            source += start.replace("PREVIOUS", before).replace("INPUT", term) + edit + end
            replies = ([waiting, "True", "(Page (42) complete)", "1", "1"] if survives else
                       [stale, "False", "(Page () complete)", "1", "0"])
            run_ordered(r, source, [waiting, *replies], label=(before, edit, term), args=("--quiet",))

    for rule in ("(= (ctx $f $x) bad)", "(= ($fn $x) bad)"):
        # Stop before a new general equation can also rewrite the caller's probes.
        source = preamble + start.replace("PREVIOUS", earlier).replace("INPUT", "(first 0)")
        source += f"!(add-atom &self (quote {rule})) !(take &read 8 20000)"
        run_ordered(r, source, [waiting, stale], label=rule, args=("--quiet",))

    # A directly observed miss can be rechecked. One such recheck
    # cannot validate a second lookup, a quoted term, or a joined result.
    for before, edit, term, keep in (
        (earlier, "!(add-atom &self (= (first 4) 9))", "(first 0)", True),
        (earlier, "!(remove-atom &self (= (first 6) 4))", "(first 0)", True),
        (earlier, "!(add-atom &self (= (first 4) 9))", "(quote (first 0))", False),
        ("(first 3)", "!(add-atom &self (= (first 3) 9))", "(first 0)", False),
        ("(first 4)", "!(add-atom &self (= (first 4) 9))", "(first 0)", False),
        ("(count (reify (first 3)))", "!(remove-atom &self (= (first 3) 1))", "(first 0)", False),
        (earlier, "!(add-atom &self (= (first 4) 9)) !(remove-atom &self (= (prior 8) 6))",
         "(first 0)", False),
        (earlier, "!(remove-atom &self (: prior (-> Nat Nat))) !(add-atom &self (: prior (-> Nat Bool)))",
         "(first 0)", False),
    ):
        source = preamble + "(: prior (-> Nat Nat)) (= (first 6) 4)"
        source += start.replace("PREVIOUS", before).replace("INPUT", term) + edit + end
        replies = ([waiting, "False", "(Page (42) complete)", "1", "1"] if keep else
                   [stale, "False", "(Page () complete)", "1", "0"])
        run_ordered(r, source, [waiting, *replies], label=(before, edit, term), args=("--quiet",))

    # Insert another rule across a budget cut in the recheck. Both the
    # early checks and the late checks must consult the new program.
    for fuel in range(1, 81):
        for value in (0, 6):
            source = preamble + start.replace("PREVIOUS", earlier).replace("INPUT", "(first 0)")
            source += f"""
                !(add-atom &self (= (first 4) 9))
                !(take &read 8 {fuel})
                !(add-atom &self (= (first {value}) (add-atom &self ran)))
            """ + end
            want = ([stale, "False", "(Page () complete)", "1", "0"] if value == 0 else
                    [waiting, "False", "(Page (42) complete)", "1", "1"])
            reply = r.execute(source, "--quiet")
            rows = reply.stdout.splitlines()
            if (reply.returncode or reply.stderr or len(rows) != 7 or rows[0] != f"[{waiting}]" or
                    rows[1] not in ("[(Page () paused)]", f"[{waiting}]") or
                    rows[2:] != [f"[{row}]" for row in want]):
                raise AssertionError(("revised during recheck", fuel, value, reply))
            r.count += len(rows)

    # A reply for one request must never be treated as a replacement
    # for the other. Reverse the branches to catch a shared mutable set.
    for arms in ("(any (first 5)) (other (second 5))", "(other (second 5)) (any (first 5))"):
        run_ordered(r, f"""
            (= (first 0) 1) (= (second 0) 2)
            (: any (-> Nat Nat)) (= (any $x) 7)
            (: other (-> Nat Nat)) (= (other $x) 9)
            !(bind! &job (work:live (amb {arms})))
            !(take &job 8 20000)
            !(add-atom &self (= (first 5) 3))
            !(take &job 8 20000)
            !(add-atom &self (: second (-> Nat Nat)))
            !(take &job 8 20000)
        """, [waiting, "(Page ((Residual stale-type-check (type:check (first 5) Nat))) waiting)",
              "(Page (9) complete)"], label=arms, args=("--quiet",))


def check_repeated_observations(r):
    """The same operator can contribute hits, misses and a later wait."""
    waiting = "(Page () waiting)"
    stale = "(Residual stale-type-check (type:check (first 5) Nat))"
    setup = """
        (= (prior 8) 6)
        (: receive (-> Nat Nat))
        (= (receive $x) (let $_ (add-atom &self delivered) 42))
    """
    def job(before):
        return f"""
            !(bind! &read (work:live (let* (($_ (add-atom &self started)) ($old {before}))
                                          (receive (first 5)))))
            !(take &read 8 20000)
        """
    end = """
        !(add-atom &self (: first (-> Nat Nat)))
        !(take &read 8 20000)
        !(count (reify (match &self started yes)))
        !(count (reify (match &self delivered yes)))
        !(count (reify (match &self touched yes)))
    """
    for before, edit, keep in (
        ("(first 0)", "(first 4) 9", True),
        ("(first 2)", "(first 4) 9", True),
        ("(let $v (first 0) (first 2))", "(first 4) 9", True),
        ("(count (reify (first 2)))", "(first 4) 9", True),
        ("(first 0)", "(first 0) 1", False),
        ("(first 2)", "(first 2) (add-atom &self touched)", False),
        ("(let $v (first 2) (first 3))", "(first 2) 1", False),
    ):
        code = setup + "(= (first 0) 1)" + job(before)
        code += f"!(add-atom &self (= {edit})) !(take &read 8 20000)" + end
        expected = ([waiting, "(Page (42) complete)", "1", "1", "0"] if keep else
                    [f"(Page ({stale}) complete)", "(Page () complete)", "1", "0", "0"])
        run_ordered(r, code, [waiting, *expected], label=(before, edit), args=("--quiet",))

    # Earlier outputs must fit a newly supplied declaration even if the
    # handoff itself would have ignored them. Keep the two paths distinct.
    for output, answers, delivered in (
        ("1", "42", 1), ("True", stale, 0), ("(+ 1 4)", "42", 1),
        ("(amb 1 True)", f"{stale} 42", 1), ("(amb 1 1)", "42 42", 2),
    ):
        code = setup + f"(= (first 0) (let $_ (add-atom &self touched) {output}))"
        run_ordered(r, code + job("(first 0)") + end,
                    [waiting, f"(Page ({answers}) complete)", "1", str(delivered), "1"],
                    label=output, args=("--quiet",))

    # The input 0 previously had no match. Its new natural-number
    # reading has one. Checking the changed observation cannot run it.
    code = setup + "(= (first zero) (let $_ (add-atom &self touched) 1))"
    run_ordered(r, code + job("(first 0)") + end + "!(first 0)",
                [waiting, f"(Page ({stale}) complete)", "1", "0", "0", "1"],
                label="late conversion", args=("--quiet",))

    for count in (1, 30, 31, 32, 33, 40, 65):
        prefix = " ".join("($_ (prior 8))" for _ in range(count))
        code = setup + "(= (first 0) True)"
        for before in ("(first 0)", "(prior 8)"):
            keep = before == "(prior 8)"
            run_ordered(r, code + job(f"(let* ({prefix}) {before})") + end,
                        [waiting, f"(Page ({'42' if keep else stale}) complete)", "1",
                         "1" if keep else "0", "0"], label=(count, before), args=("--quiet",))


def check_converted_postings(r):
    setup = """
        (: tune (-> Nat Nat))
        (= (tune zero) 12)
        (= (tune (succ $n)) 15)
        (= (sensor 3) 0)
        (: record (-> Nat Atom))
        (= (record $z) (let $_ (add-atom &self seen) (reading $z)))
        !(bind! &read (work:live (let* (($x (tune 0)) ($y (tune 5)) ($z (record (sensor 8))))
                                       (Pair $x $y $z))))
        !(take &read 8 20000)
    """
    end = """
        !(take &read 8 20000)
        !(add-atom &self (: sensor (-> Nat Nat)))
        !(take &read 8 20000)
        !(count (reify (match &self seen yes)))
        !(count (reify (match &self touched yes)))
    """
    for pattern in ("4", "0", "zero", "5", "(succ 4)", "$x"):
        edit = f"!(add-atom &self (= (tune {pattern}) (add-atom &self touched)))"
        if pattern == "4":
            expected = ["(Page () waiting)", "(Page ((Pair 12 15 (reading (sensor 8)))) complete)", "1"]
        else:
            expected = ["(Page ((Residual stale-type-check (type:check (sensor 8) Nat))) complete)",
                        "(Page () complete)", "0"]
        run_ordered(r, setup + edit + end, ["(Page () waiting)", *expected, "0"],
                    label=("paired", pattern), args=("--quiet",))


def check_waiting_readings(r):
    path = ROOT / "benchmarks/relay/waiting_readings.metta"
    for n in (0, 1, 2, 3, 5, 6, 32, 127, 512, 2048):
        ids = range(n, 0, -1)
        east = " ".join(f"(reading (east {i}))" for i in ids if i % 2 == 0 and i != 2)
        west = " ".join(f"(reading (west {i}))" for i in ids if i % 2)
        changed = "(Residual stale-type-check (type:check (east 2) Nat))" if n >= 2 else ""
        status = "waiting" if n else "complete"
        last = "waiting" if east else "complete"
        expected = [f"(Observed {label} {status} ())" for label in ("start", "added", "removed")]
        expected += [f"(Observed changed {status} ({changed}))",
                     f"(Observed west-ready {last} ({west}))",
                     f"(Observed east-ready complete ({east}))", "[cancelled]"]
        # A file owns the argument vector. Keep the benchmark itself
        # independent of the order and membership calculations above.
        for rebuild in (False, True):
            env = os.environ.copy()
            switch = "CETTA_SPACE_STABLE_OCCURRENCE_TRANSPORT_REFERENCE"
            if rebuild:
                env[switch] = "1"
            else:
                env.pop(switch, None)
            p = subprocess.run([r.binary, "--quiet", "--lang", "relay", path, str(n), "rows"],
                               text=True, capture_output=True, timeout=30, env=env)
            if p.returncode or p.stderr or p.stdout.splitlines() != expected:
                raise AssertionError(("waiting readings", n, rebuild, p.returncode, p.stderr, p.stdout[:300]))
            r.count += len(expected)
    for args, expected in ((["-1"], "InvalidSize -1"), (["wrong"], "InvalidSize wrong"),
                           (["1", "extra"], "Usage size optional-rows")):
        p = subprocess.run([r.binary, "--quiet", "--lang", "relay", path, *args],
                           text=True, capture_output=True, timeout=30)
        if p.returncode or p.stderr or p.stdout != f"[({expected})]\n":
            raise AssertionError(("invalid width", args, p))
        r.count += 1
    p = subprocess.run([r.binary, "--quiet", "--lang", "relay", path],
                       text=True, capture_output=True, timeout=30)
    visits = re.findall(r"\(Visit (\S+) \S+ \(Returned (\d+)\) \(Total (\d+)\) "
                        r"\(Ready 0\) \(Waiting (\d+)\) \(Steps (\d+)\) \(ElapsedNs \d+\)\)", p.stdout)
    if p.returncode or p.stderr or [v[:4] for v in visits] != [
        ("start", "0", "0", "128"), ("added", "0", "0", "128"),
        ("removed", "0", "0", "128"), ("changed", "1", "1", "127"),
        ("west-ready", "64", "65", "63"), ("east-ready", "63", "128", "0"),
    ] or len({v[4] for v in visits[:3]}) != 1:
        raise AssertionError(("waiting visits", p))
    r.count += len(visits)


def check_rearmed_readings(r):
    """Keep the original publication through repeated, independently observed erasures."""
    source = """
        (= (prior 8) 1) (= (prior 7) 2) (= (prior 0) 12) (= (sensor 0) 4)
        (: receive (-> Nat Atom))
        (= (receive $x) (let $_ (add-atom &self delivered) (reading $x)))
        !(bind! &input 0)
    """
    waiting = "(Page () waiting)"
    refusal = "(Page ((Residual stale-type-check (type:check (sensor 5) Nat))) complete)"
    valid = "(Page ((Pair 12 (reading (sensor 5)))) complete)"
    change = "!(bind! &input 3)"
    bind = "!(bind! &unbound 4)"
    first = "!(take &job 4 200000) !(remove-atom &self (= (prior 8) 1)) !(take &job 4 200000)"
    second = """
        !(remove-atom &self (= (prior 7) 2))
        !(take &job 4 200000)
        !(add-atom &self (: sensor (-> Nat Nat)))
        !(take &job 4 200000)
        !(count (reify (match &self delivered yes)))
    """
    for expression, edit, expected in (
        ("(prior 0)", "", valid),
        ("(prior &input)", bind, valid),
        ("(prior &input)", change, None),
        ("(count (reify (prior &input)))", change, None),
        ("(prior $v)", change, valid),
        ("(prior &unbound)", bind, None),
        ("(prior (quote &unbound))", bind, valid.replace("12", "(prior &unbound)")),
        ("(prior 0)", "!(add-atom &self (: prior (-> Nat Nat)))", None),
        ("(prior 0)", "!(add-atom &self (: (Strategy prior) (demand eager)))", None),
        ("(prior 0)", "!(remove-atom &self (= (prior 0) 12)) !(add-atom &self (= (prior 0) 12))", None),
    ):
        make = (f"(bind! &job (work:live (let* (($x {expression}) ($y (receive (sensor 5)))) "
                "(Pair $x $y))))")
        # A fresh lexical slot already holds its value when the job opens.
        if "$v" in expression:
            make = f"(let $v &input {make})"
        end = [waiting, expected, "1"] if expected else [refusal, "(Page () complete)", "0"]
        run_ordered(r, source + "!" + make + first + edit + second, [waiting, waiting, *end],
                    args=("--quiet",), label=("rearmed reading", expression, edit))

    # A name consulted by only one alternative cannot stop its sibling.
    run_ordered(r, source + """
        !(bind! &job (work:live (let* (($x (amb (prior &input) (prior 0)))
                                       ($y (receive (sensor 5)))) (Pair $x $y))))
        !(take &job 4 200000)
        !(bind! &input 3)
        !(take &job 4 200000)
        !(add-atom &self (: sensor (-> Nat Nat)))
        !(take &job 4 200000)
        !(count (reify (match &self delivered yes)))
    """, [waiting, refusal.replace("complete", "waiting"), valid, "1"],
                args=("--quiet",), label="live symbol read on one path")


def check_insertions(r):
    """A constructor pattern can expose a numeral only with a type declaration."""
    for typed in (False, True):
        for pattern in ("north", "(succ $n)", "zero", "1", "$x"):
            altered = typed and pattern not in ("1", "$x")
            fresh = ["3", "12"] if pattern == "$x" else (
                ("3" if pattern == "zero" else "(prior zero)") if altered else "12")
            keep = fresh == "12"
            waiting = "(Page () waiting)"
            valid = "(Page ((Pair 12 (reading (sensor 5)))) complete)"
            stale = "(Page ((Residual stale-type-check (type:check (sensor 5) Nat))) complete)"
            declaration = "(: prior (-> Nat Nat))" if typed else ""
            run_ordered(r, declaration + f"""
                (= (prior 0) 12)
                (= (sensor 0) 4)
                (: receive (-> Nat Atom))
                (= (receive $x) (let $_ (add-atom &self delivered) (reading $x)))
                !(bind! &read (work:live (let* (($_ (add-atom &self seen)) ($x (prior 0))
                                               ($v (receive (sensor 5)))) (Pair $x $v))))
                !(take &read 4)
                !(add-atom &self (= (prior {pattern}) 3))
                !(take &read 4)
                !(add-atom &self (: sensor (-> Nat Nat)))
                !(take &read 4)
                !(count (reify (match &self seen yes)))
                !(count (reify (match &self delivered yes)))
                !(prior 0)
            """, [waiting, waiting if keep else stale, valid if keep else "(Page () complete)",
                  "1", str(int(keep)), fresh], label=("new pattern", typed, pattern), args=("--quiet",))


def check_review_chain(r):
    """Only a completed review of the same calls can shorten a later insertion scan."""
    waiting = "(Page () waiting)"
    stopped = "(Page () paused)"
    stale = "(Page ((Residual stale-type-check (type:check (sensor 5) Nat))) complete)"
    valid = "(Page ((Pair 12 (reading (sensor 5)))) complete)"
    empty = "(Page () complete)"
    job = """
        (= (prior 0) (let $_ (add-atom &self touched) 12))
        (= (other 0) 2)
        (= (sensor 0) 4)
        (: receive (-> Nat Atom))
        (= (receive $x) (let $_ (add-atom &self delivered) (reading $x)))
        !(bind! &read (work:live (let* (($x (prior 0)) ($y (other 0)) OWNEDIT
            ($v (receive (sensor 5)))) (Pair $x $v))))
        !(take &read 4)
        !(add-atom &self (= (other 15) 7))
        !(take &read 4 200000)
        !(add-atom &self (= (prior 15) 7))
        !(take &read 4 200000)
        FINALE
        !(add-atom &self (: sensor (-> Nat Nat)))
        !(take &read 4 200000)
        !(count (reify (match &self touched yes)))
        !(count (reify (match &self delivered yes)))
    """
    block = """
        !(bind! &block (map-atom (range-atom 20 224) $i (add-atom &self (= (prior $i) 4))))
        LATE
        !(take &read 4 64)
        !(add-atom &self (= (prior 255) 3))
        !(take &read 4 200000)
    """
    # A self-edit occurs between the original dispatch and the first
    # wait. Reviewing the other head must not certify this new version.
    write = "($_ (add-atom &self (= (prior 0) 12)))"
    add = "!(add-atom &self (= (prior 0) 12))"
    drop = "!(remove-atom &self (= (prior 0) (let $_ (add-atom &self touched) 12)))"
    for own, edit, tail in [
        ("", "", [waiting, valid, "1", "1"]),
        (write, "", [stale, empty, "1", "0"]),
        ("", add + " !(take &read 4)", [waiting, stale, empty, "1", "0"]),
        ("", drop + " !(take &read 4)", [waiting, stale, empty, "1", "0"]),
    ]:
        source = job.replace("OWNEDIT", own).replace("FINALE", edit)
        run_ordered(r, source, [waiting, waiting, *tail], args=("--quiet",),
                    label=("origins of reviewed calls", own, edit))

    # The last entry may hit after all the misses. Intervene before
    # the scan reaches that entry and force another comparison.
    for charge in (4, 17, 64, 128, 200):
        for hit in (False, True):
            step = block.replace("LATE", add if hit else "").replace("4 64)", f"4 {charge})")
            source = job.replace("OWNEDIT", "").replace("FINALE", step)
            tail = [stale, empty, "1", "0"] if hit else [waiting, valid, "1", "1"]
            run_ordered(r, source, [waiting]*3 + [stopped] + tail, args=("--quiet",),
                        label=("edited while checking a suffix", charge, hit))


def check_review_cuts(r):
    """A pause can be followed by another edit on either side of the check."""
    prelude = """
        (= (prior 0) 12)
        (= (sensor 0) 4)
        (: receive (-> Nat Atom))
        (= (receive $x) (let $_ (add-atom &self sent) (read $x)))
        !(bind! &w (work:live JOB))
        !(take &w 4)
        !(add-atom &self (= (prior 1) 3))
        !(take &w 4)
    """
    count = "!(count (reify (match &self sent yes)))"
    wait, pause = "(Page () waiting)", "(Page () paused)"
    first = "(let $x (prior 0) (receive (sensor 5)))"
    # One unit to open the review, one for a previously checked miss,
    # one to see the conflicting occurrence. A later withdrawal cannot
    # undo an already reached denial, even if its page is still pending.
    for grant in (1, 2, 3):
        source = prelude.replace("JOB", first) + f"""
            !(add-atom &self (= (prior 0) 99))
            !(take &w 4 {grant})
            !(remove-atom &self (= (prior 0) 99))
            !(take &w 4)
            !(add-atom &self (: sensor (-> Nat Nat)))
            !(take &w 4)
        """ + count
        tail = ([wait, "(Page ((read (sensor 5))) complete)", "1"] if grant < 3 else
                ["(Page ((Residual stale-type-check (type:check (sensor 5) Nat))) complete)",
                 "(Page () complete)", "0"])
        run_ordered(r, source, [wait, wait, pause, *tail], args=("--quiet",),
                    label=("withdraw during review", grant))

    # On a second branch a prior miss becomes a hit. Advancing either
    # branch too early can admit a write before the edit is seen.
    both = f"(amb {first} (let $x (prior 8) (receive (alarm 7))))"
    for grant in (148, 300):
        source = "(= (alarm 0) 4)\n" + prelude.replace("JOB", both) + f"""
            !(add-atom &self (= (prior 2) 3))
            !(take &w 4 54)
            !(add-atom &self (: alarm (-> Nat Nat)))
            !(take &w 4 {grant})
            !(add-atom &self (= (prior 8) 99))
            !(take &w 4)
        """ + count
        tail = ([pause, "(Page ((Residual stale-type-check (type:check (alarm 7) Nat))) waiting)", "0"]
                if grant == 148 else ["(Page ((read (alarm 7))) waiting)", wait, "1"])
        run_ordered(r, source, [wait, wait, pause, *tail], args=("--quiet",),
                    label=("insert during review", grant))


def check_long_rechecks(r):
    """Charge the insertion independently of the size of the preserved prefix."""
    workload = ROOT / "benchmarks/relay/recheck_readings.metta"

    def review(n, fuel, *mode):
        result = subprocess.run([r.binary, "--quiet", "--lang", "relay", workload,
                                 str(n), str(fuel), *mode], capture_output=True, text=True, timeout=30)
        m = re.fullmatch(
            rf"\[\(Review {n} {fuel} \(Stopped waiting \(\) (\d+)\) \(Steps (\d+)\) "
            r"\(ElapsedNs \d+\) \(Delivery \(Page \(\(Pair 12 \(reading \(first 5\)\)\)\) "
            r"complete\) (\d+)\) \(Effects 1 1\)\)\]\n", result.stdout)
        if result.returncode or result.stderr or not m:
            raise AssertionError(("long review", n, fuel, mode, result))
        r.count += 1
        return tuple(map(int, m.groups()))

    one = review(1, 100000)
    if one[0] != 1:
        raise AssertionError(("single insertion", one))
    # Reusing a comparison saves matching work. The charge still
    # measures the insertion interval since the original dispatch.
    for n, fuel in ((8, 64), (64, 128), (256, 100000)):
        run = subprocess.run([r.binary, "--quiet", "--lang", "relay", workload,
                              str(n), str(fuel), "series"], capture_output=True,
                             text=True, timeout=30)
        reports = " ".join(f"(CheckedEdit 1 {one[1]+i})" for i in range(n))
        steps = n * one[1] + n * (n - 1) // 2
        expected = (f"[(Reviews {n} {fuel} ({reports}) (Steps {steps}) (ElapsedNs time) "
                    f"(Delivery (Page ((Pair 12 (reading (first 5)))) complete) {one[2]}) (Effects 1 1))]\n")
        if run.returncode or run.stderr or re.sub(r"ElapsedNs \d+", "ElapsedNs time", run.stdout) != expected:
            raise AssertionError(("review changed the source charge", n, fuel, run))
        r.count += 1
    for n in (1, 128, 1024):
        for fuel, mode in ((64, ()), (128, ()), (100000, ()), (64, ("home",))):
            observed = review(n, fuel, *mode)
            if observed != one:
                raise AssertionError(("prefix charged again", n, fuel, mode, observed, one))
        for added in (128, 1024):
            large = review(n, 100000, str(added))
            if large != (1, one[1] + added - 1, one[2]):
                raise AssertionError(("insertion range", n, added, large, one))
            for fuel in (64, 128):
                visits, spent, final = review(n, fuel, str(added))
                if visits < 2 or not (large[1] <= spent <= large[1] + visits + fuel) or final != one[2]:
                    raise AssertionError(("lost position on pause", n, added, visits, spent, final))

    earlier = """
        !(bind! &hall (world:recorded (quote ((Active)))))
        !(bind! &g (world:grant &hall (quote (Rule (read (Active)) (,)))))
        !(bind! &ticket (propose &g))
        (: receive (-> Nat Atom))
        (= (receive $x) (let $_ (add-atom &self delivered) (reading $x)))
        (= (read-until-answer $job $left)
           (let $page (take $job 4 256)
             (if (and (== $page (Page () paused)) (> $left 1))
                 (read-until-answer $job (- $left 1)) $page)))
    """

    def begin(head, clauses, expression):
        return earlier + clauses + f"""
            !(bind! &rows (map-atom (range-atom 20 532) $i (add-atom &self (= ({head} $i) 1))))
            !(bind! &job (work:live (let* (($_ (add-atom &self started)) ($x {expression})
                                             ($v (receive (sensor 5)))) (Pair $x $v))))
            !(work:watch &job &g &ticket)
            !(take &job 4 200000)
            !(add-atom &self (= ({head} 1000) 9))
        """

    counts_source = """
        !(count (reify (match &self started yes)))
        !(count (reify (match &self delivered yes)))
        !(count (reify (match &self danger yes)))
    """
    prefix = ["[watching]", "[(Page () waiting)]", "[(Page () paused)]"]
    declare = "!(add-atom &self (: sensor (-> Nat Nat)))"
    stale = "(Residual stale-type-check (type:check (sensor 5) Nat))"
    accepted = "(Pair 12 (reading (sensor 5)))"
    tuned = begin("tune", "(: tune (-> Nat Nat)) (= (tune zero) 12) (= (sensor 0) 4)", "(tune 0)")
    prior = begin("prior", "(= (prior 0) 12) (= (sensor 0) 4)", "(prior 0)")
    named = begin("prior", "!(bind! &input 0) (= (prior 0) 12) (= (sensor 0) 4)", "(prior &input)")
    shifted = begin("prior", "(= (prior 7) 99) (= (prior 0) 12) (= (sensor 0) 4)", "(prior 0)")
    copies = begin("prior", "(= (prior 7) 99) (= (prior 0) 12) (= (prior 0) 12) (= (sensor 0) 4)",
                   "(prior 0)")
    long_miss = begin("sensor", "(= (sensor 0) 12)", "(sensor 0)")
    mixed = begin("sensor", "(= (sensor 0) (amb 12 True))", "(sensor 0)")
    verdicts = [
        (prior, "", accepted), (long_miss, "", accepted), (mixed, "", f"{stale} {accepted}"),
        (named, "!(bind! &other 3)", accepted), (named, "!(bind! &input 3)", stale),
        (tuned, "", accepted), (tuned, "!(add-atom &self (= (tune 4) 9))", accepted),
        (tuned, "!(add-atom &self (= (tune 0) (add-atom &self danger)))", stale),
        (tuned, "!(add-atom &self (= (tune zero) 12))", stale),
        (tuned, "!(remove-atom &self (= (tune 20) 1))", accepted),
        (shifted, "!(remove-atom &self (= (prior 7) 99))", accepted),
        (copies, "!(remove-atom &self (= (prior 7) 99))", f"{accepted} {accepted}"),
        # Delete one copy and put an identical rule at the end. Both
        # original branches depended on the same pair of occurrences.
        (copies, "!(remove-atom &self (= (prior 0) 12)) !(add-atom &self (= (prior 0) 12))",
         f"{stale} {stale}"),
        (shifted, "!(remove-atom &self (= (prior 0) 12)) !(add-atom &self (= (prior 0) 12))",
         stale),
        (prior, "!(remove-atom &self (= (prior 0) 12))", stale),
        (prior, "!(add-atom &self (= (prior 0) 12))", stale),
        (prior, "!(add-atom &self (= (sensor 5) 9))", stale)
    ]
    for before, edit, wanted in verdicts:
        # A later cut in the typed case reaches the converted posting.
        cuts = (64, 384, 768, 1280, 1920, 2432) if before == tuned else (64, 384, 768)
        for first in cuts:
            transfer = "!(bind! &next (work:transfer &job)) !(take &job 4)"
            later = "!(read-until-answer &next 56)" * 3
            source = (before + declare + f"!(take &job 4 {first})" + edit + transfer + later
                      + counts_source)
            result = r.execute(source, "--quiet")
            lines = result.stdout.splitlines()
            if (result.returncode or result.stderr or lines[:4] != [*prefix, "[moved]"] or
                    lines[-3:] != ["[1]", f"[{wanted.count(accepted)}]", "[0]"]):
                raise AssertionError(("edit during review", first, edit, result))
            answers = []
            ended = False
            for line in lines[4:-3]:
                page = re.fullmatch(r"\[\(Page \((.*)\) (paused|complete)\)\]", line)
                if not page or line == "[(Page () paused)]" or (ended and line != "[(Page () complete)]"):
                    raise AssertionError(("review page", line, result))
                if page[1]:
                    answers.append(page[1])
                ended = page[2] == "complete"
            if not ended or " ".join(answers) != wanted:
                raise AssertionError(("ordered call checks", first, edit, wanted, result))
            r.count += len(lines)

    # Changing an unobserved operation on every visit must not starve
    # the caller. A late new hit on a protected operation still matters.
    block = "!(bind! &more (map-atom (range-atom 1100 2124) $i (add-atom &self (= (prior $i) 4))))"
    # A hit at the end of the new interval matters, including one
    # appended while the comparison is paused. Checking never enters
    # the added body. Retracting an original hit needs a full review.
    hit = "!(add-atom &self (= (prior 0) (add-atom &self danger)))"
    pause = "!(take &job 4 128)"
    shifted_owner = "!(bind! &next (work:transfer &job)) !(take &job 4) !(take &next 4 200000)"
    for edit, stale_now in (
        (block + hit + pause, True),
        (block + pause + hit, True),
        (block + pause + "!(remove-atom &self (= (prior 0) 12))", True),
        (block + pause + "!(remove-atom &self (= (prior 1100) 4))", False),
        (block + pause + "!(add-atom &self (= (prior 2600) 5))", False),
    ):
        end = ["(Page () waiting)", f"(Page ({accepted}) complete)", "1", "1", "0"]
        if stale_now:
            end = [f"(Page ({stale}) complete)", "(Page () complete)", "1", "0", "0"]
        run_ordered(r, prior + edit + shifted_owner + declare + "!(take &next 4)" + counts_source,
                    ["watching", "(Page () waiting)", "(Page () paused)", "moved", *end],
                    args=("--quiet",), label=("insertion across a transfer", edit))

    weather = "".join(f"!(add-atom &self (= (weather {i}) 9)) !(take &job 4 64)"
                      for i in range(36))
    for edit, expected, effects in (
        ("", accepted, "1"),
        ("!(add-atom &self (= (prior 0) 12))", stale, "0"),
    ):
        reply = r.execute(prior + block + weather + edit + declare + "!(take &job 4 200000)"
                          + counts_source, "--quiet")
        lines = reply.stdout.splitlines()
        if (reply.returncode or reply.stderr or lines[:3] != prefix or len(lines) != 42 or
                lines[-5:] != ["[(Page () waiting)]", f"[(Page ({expected}) complete)]",
                                "[1]", f"[{effects}]", "[0]"] or
                any(line not in ("[(Page () paused)]", "[(Page () waiting)]")
                    for line in lines[2:-4])):
            raise AssertionError(("unrelated edits during review", reply))
        r.count += len(lines)

    run_ordered(r, prior + declare + """
        !(take &job 4 256)
        !(world:revoke &hall &g)
        !(take &job 4 200000)
        !(work:cancel &job)
    """ + counts_source, ["watching", "(Page () waiting)", "(Page () paused)", "revoked",
                          "(Page () (interrupted revoked))", "cancelled", "1", "0", "0"],
                args=("--quiet",), label="revoked during a review")

    # A new reader sees the new clause. The old one may neither
    # run it silently nor publish its original pending application.
    run_ordered(r, prior + declare + """
        !(take &job 4 256)
        !(add-atom &self (= (sensor 5) 9))
        !(take &job 4 200000)
        !(bind! &fresh (work:live (receive (sensor 5))))
        !(take &fresh 4 200000)
    """ + counts_source, ["watching", "(Page () waiting)", "(Page () paused)",
                          f"(Page ({stale}) complete)", "(Page ((reading 9)) complete)", "1", "1", "0"],
                args=("--quiet",), label="fresh after changed miss")


def check_inner_judgments(r):
    """Repeated grants advance inside a check. Only the consumer can publish."""
    workload = ROOT / "benchmarks/relay/checked_return.metta"
    for fuel, extra, page, issued, effects, claim, later in (
        (1, (), "() paused", 0, "1 0 0", "Withheld ((Slot))", "paused"),
        (128, ("Bool",), "((Error 42 (TypeMismatch Bool))) complete", 1, "1 1 0",
         "Withheld ((Slot))", "complete"),
        *((n, (), "(42) complete", 1, "1 1 1", "(Committed ((Delivered 42))) ((Delivered 42))",
           "(interrupted spent)") for n in (64, 128, 200000)),
    ):
        result = subprocess.run([r.binary, "--quiet", "--lang", "relay", workload,
                                 str(fuel), *extra], capture_output=True, text=True, timeout=30)
        match = re.fullmatch(rf"\[\(Result {fuel} (\d+) \(Page {re.escape(page)}\) \(Steps (\d+)\) "
                             rf"\(Issued {issued}\) \(Effects {effects}\) {re.escape(claim)} "
                             rf"\(Page \(\) {re.escape(later)}\)\)\]\n", result.stdout)
        if result.returncode or result.stderr or not match:
            raise AssertionError(("checked return", fuel, extra, result))
        visits, spent = map(int, match.groups())
        if spent > fuel * visits or (fuel <= 128 and visits < 2) or (issued and visits > 20):
            raise AssertionError(("return visits", result))
        r.count += 1

    for n, outcome, used in (
        (42, "Accepted", 1),
        (43, "(Page ((Error (keyed 42) (TypeMismatch (Tag 43)))) complete)", 0),
    ):
        for fuel in (64, 128, 256, 384, 200000):
            result = subprocess.run([r.binary, "--quiet", "--lang", "relay", workload,
                                     str(fuel), "Tag", str(n)], capture_output=True, text=True, timeout=30)
            match = re.fullmatch(rf"\[\(Indexed {n} {fuel} (\d+) {re.escape(outcome)} "
                                 rf"\(Steps (\d+)\) \(Issued 1\) \(Effects 1 {used}\)\)\]\n", result.stdout)
            if result.returncode or result.stderr or not match:
                raise AssertionError(("indexed return", n, fuel, result))
            visits, spent = map(int, match.groups())
            if spent > fuel * visits or not (1 <= visits <= 32) or (visits == 1) != (fuel == 200000):
                raise AssertionError(("indexed visits", result))
            r.count += 1

    # Compare stopping inside the same source with an uninterrupted visit.
    # A returned operand and its enclosing type both need checking.
    driver = """
        (= (finish-read $job $budget $left)
           (let $page (take $job 4 $budget)
             (if (and (== $page (Page () paused)) (> $left 1))
                 (finish-read $job $budget (- $left 1)) $page)))
    """
    shape = "(: Shape (Inductive 0 (Sort 0) (Constructors (Square (Pi Nat Shape)))))"
    tag = "(: Tag (Inductive 0 (Pi Nat (Sort 0)) (Constructors (keyed (Pi n Nat (Tag n))))))"
    pair = """(: PairTag (Inductive 0 (Pi Nat (Pi Nat (Sort 0)))
                          (Constructors (labeled (Pi i Nat (Pi j Nat (PairTag i j)))))))"""
    packet = tag + """ (: Packet (Inductive 0 (Sort 0)
                                (Constructors (wrap-key (Pi n Nat (Pi f (Tag n) Packet))))))"""
    twelve = "(succ " * 12 + "zero" + ")" * 12
    keyed = f"(keyed {twelve})"
    half = "(succ " * 21 + "zero" + ")" * 21
    double = ("(Lam Nat (IndG Nat (Params) (Lam Nat) (Cases (Case zero (idx 0)) "
              "(Case succ (Lam (Lam (succ (idx 0)))))) (Indices) (idx 0)))")
    forty_two = f"(App {double} {half})"
    for setup, target, term, accepted in (
        *(("", "Nat", str(n), str(n)) for n in (31, 32, 33, 42, 63, 64, 128, 255, 10**9, 2**128)),
        ("", "Nat", "-1", None),
        (shape, "Shape", "(Square 42)", "(Square 42)"),
        (shape, "Nat", "(Square 42)", None),
        (tag, "(Tag 12)", "(keyed 12)", keyed),
        (tag, "(Tag 13)", "(keyed 12)", None),
        (tag, "(Tag 42)", "(keyed 42)", f"(keyed {forty_two})"),
        (tag, "(Tag 43)", "(keyed 42)", None),
        (pair, "(PairTag 42 1)", "(labeled 42 1)", f"(labeled {forty_two} (succ zero))"),
        (pair, "(PairTag 1 42)", "(labeled 1 42)", f"(labeled (succ zero) {forty_two})"),
        (pair, "(PairTag 43 1)", "(labeled 42 1)", None),
        (pair, "(PairTag 42 2)", "(labeled 42 1)", None),
        (packet, "Packet", "(wrap-key 12 (keyed 12))", f"(wrap-key {twelve} {keyed})"),
        (packet, "Packet", "(wrap-key 12 (keyed 13))", None),
    ):
        for fuel in (64, 128, -1):
            visit = "!(take &job 4)" if fuel < 0 else f"!(finish-read &job {fuel} 180)"
            code = driver + setup + f"""
                (: sample (-> Atom {target}))
                (= (sample $x) (let $_ (add-atom &self ran) {term}))
                !(bind! &job (work:live
                    (let* (($y (sample 0)) ($_ (add-atom &self (after $y)))) (Seen $y))))
                {visit}
                !(take &job 4)
                !(count (reify (match &self ran yes)))
                !(match &self (after $x) $x)
            """
            row = f"(Seen {accepted})" if accepted else f"(Error {term} (TypeMismatch {target}))"
            run_ordered(r, code, [f"(Page ({row}) complete)", "(Page () complete)", "1",
                                  *([accepted] if accepted else [])], args=("--quiet",),
                        label=("inner check", fuel, term, target))

    # Cut through formation, argument checking and reduction of the index.
    # The producer's effect has run. The consumer must still earn its turn.
    for budget in (150, 320, 900):
        setup = driver + tag + f"""
            (: sample (-> Atom (Tag 42)))
            (= (sample $v) (let $_ (add-atom &self ran) (keyed 42)))
            !(bind! &room (world:recorded (quote ((Active)))))
            !(bind! &g (world:grant &room (quote (Rule (read (Active)) (,)))))
            !(bind! &ticket (propose &g))
            !(bind! &job (work:live (let $y (sample 0) (let $_ (add-atom &self used) (Seen $y)))))
            !(work:watch &job &g &ticket)
            !(take &job 4 {budget})
        """
        for edit, reply, status in (
            ("!(add-atom &self data)", f"(Page ((Seen (keyed {forty_two}))) complete)", "ok"),
            ("!(remove-atom &self (: sample (-> Atom (Tag 42)))) "
             "!(add-atom &self (: sample (-> Atom (Tag 43))))",
             "(Page ((Residual stale-type-check (type:check (keyed 42) (Tag 42)))) complete)", "changed"),
            ("!(world:revoke &room &g)", "(Page () (interrupted revoked))", "revoked"),
        ):
            run_ordered(r, setup + edit + """
                !(finish-read &job 128 32)
                !(count (reify (match &self ran yes)))
                !(count (reify (match &self used yes)))
                !(work:cancel &job)
            """, ["watching", "(Page () paused)", *(["revoked"] if status == "revoked" else []),
                  reply, "1", "1" if status == "ok" else "0", "cancelled"],
                args=("--quiet",), label=("revision in indexed check", budget, edit))

    # The last field of a neutral application still owes the comparison
    # of its result type, even if all of its arguments have checked.
    for target in ("Nat", "Bool"):
        run_ordered(r, driver + f"""
            (= (first 0) 1) (: sample (-> Nat Atom))
            (= (sample $x) (let $_ (add-atom &self ran) (reading $x)))
            !(bind! &job (work:live (sample (first 42))))
            !(take &job 4)
            !(add-atom &self (: first (-> Nat {target})))
            !(finish-read &job 64 16)
            !(take &job 4)
            !(count (reify (match &self ran yes)))
        """, ["(Page () waiting)", ("(Page ((reading (first 42))) complete)" if target == "Nat" else
                                   "(Page ((Error (first 42) (TypeMismatch Nat))) complete)"),
              "(Page () complete)", "1" if target == "Nat" else "0"],
            args=("--quiet",), label=("inner range", target))

    for position in ("operand", "result"):
        value, argument = ("&id", "0") if position == "result" else ("1", "&id")
        setup = driver + f"""
            (: sample (-> Nat Nat)) (= (sample $x) (let $_ (add-atom &self ran) {value}))
            !(bind! &room (world:recorded (quote ((Active)))))
            !(bind! &g (world:grant &room (quote (Rule (read (Active)) (,)))))
            !(bind! &ticket (propose &g))
            !(bind! &id 42)
            !(bind! &job (work:live
                (let* (($y (sample {argument})) ($_ (add-atom &self used))) (Seen $y))))
            !(work:watch &job &g &ticket)
            !(take &job 4 128)
            !(count (reify (match &self ran yes)))
            !(bind! &next (work:transfer &job))
            !(take &job 4)
        """
        prior = "1" if position == "result" else "0"
        stale = "(Page ((Residual stale-type-check (type:check 42 Nat))) complete)"
        for edit, reply, status in (
            ("!(add-atom &self data)", f"(Page ((Seen {1 if position == 'operand' else 42})) complete)", "ok"),
            ("!(bind! &id 43)", stale, "changed"),
            ("!(remove-atom &self (: sample (-> Nat Nat))) !(add-atom &self (: sample (-> Nat Bool)))",
             stale, "changed"),
            ("!(world:revoke &room &g)", "(Page () (interrupted revoked))", "revoked"),
        ):
            run_ordered(r, setup + edit + """
                !(finish-read &next 128 8)
                !(count (reify (match &self ran yes)))
                !(count (reify (match &self used yes)))
                !(work:cancel &next)
            """, ["watching", "(Page () paused)", prior, "moved",
                  *(["revoked"] if status == "revoked" else []), reply,
                  "1" if status == "ok" else prior, "1" if status == "ok" else "0", "cancelled"],
                args=("--quiet",), label=("revision in check", position, edit))


def check_interrupted_arrows(r):
    """An incomplete result check must stay between the producer and its caller."""
    for head, source, answer in (
        ("plain", "(= (bad $x) True)", "True"),
        ("symbolic", "(: first (-> Nat Bool)) (= (first 0) False) (= (bad $x) (first $x))",
         "(first 4)"),
    ):
        setup = f"""
            (: bad (-> Nat Nat)) {source}
            !(bind! &job (search (let $y (bad 4) (Used $y))))
        """
        check_denial_at_cuts(r, head, setup, ["()"], "&job",
                             f"(Error {answer} (TypeMismatch Nat))", "", [], 200)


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
    check_symbolic_inputs(r)
    check_live_arrows(r)
    check_revised_waits(r)
    check_repeated_observations(r)
    check_converted_postings(r)
    check_waiting_readings(r)
    check_rearmed_readings(r)
    check_review_chain(r)
    check_review_cuts(r)
    check_insertions(r)
    check_long_rechecks(r)
    check_inner_judgments(r)
    check_dependent_fields(r)
    check_interrupted_arrows(r)
    check_effect_routes(r)
    print(f"PASS: {r.count} ordinary Relay edit observations")


if __name__ == "__main__":
    main()
