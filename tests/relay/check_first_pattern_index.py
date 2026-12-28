#!/usr/bin/env python3
"""Verify first-pattern match indexing soundness, order, and invalidation.

Every check avoids Python assert statements so the suite verifies identically
under both python3 and python3 -O.
"""
import argparse
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from conformance import Relay


class Failure(RuntimeError):
    pass


def require(label, condition, detail=""):
    if not condition:
        raise Failure(f"FAIL [{label}]: {detail}")


def run_raw(binary, source, cwd=None, args=(), env_extra=None):
    import os
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    done = subprocess.run(
        [str(binary), "--lang", "relay", *args, "--expr", source],
        text=True,
        capture_output=True,
        cwd=cwd,
        env=env,
        timeout=60,
    )
    return done.stdout, done.stderr, done.returncode


def check_exact(binary, label, source, expected_lines, cwd=None, env_extra=None):
    out, err, rc = run_raw(binary, source, cwd=cwd, env_extra=env_extra)
    require(label, rc == 0 and err == "", f"rc={rc} err={err!r} out={out!r}")
    got = out.splitlines()
    require(label, got == expected_lines, f"\n  got:      {got}\n  expected: {expected_lines}")


def test_selective_and_types(binary):
    rows = [f"(edge {i} {i + 1})" for i in range(40)]
    rows.extend([
        "(edge 1 100)",
        "(edge 1 2)",       # duplicate of (edge 1 2)
        "(edge 1 300)",     # non-palindromic order check!
        "(edge 1.0 999)",   # float must not match integer 1 in Relay
        '(label "alpha" 10)',
        '(label "beta" 20)',
        '(label "alpha" 30)',
        "(flag True yes1)",
        "(flag False no1)",
        "(flag True yes2)",
        "(weight 1.5 w1)",
        "(weight 2.5 w2)",
        "(edge -5 -6)",
        "(edge 1000000000000 1000000000001)",
    ])
    queries = [
        # Cold query (certifies space), then warm selective first-pattern queries
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        "!(take (search (match &self (edge $u 2) $u)) 10)",
        "!(take (search (match &self (edge 1 2) ok)) 10)",
        "!(take (search (match &self (edge 9999 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 2 3) ok)) 10)",
        '!(take (search (match &self (label "alpha" $v) $v)) 10)',
        "!(take (search (match &self (flag True $v) $v)) 10)",
        "!(take (search (match &self (flag False $v) $v)) 10)",
        "!(take (search (match &self (weight 1.5 $v) $v)) 10)",
        "!(take (search (match &self (edge -5 $v) $v)) 10)",
        "!(take (search (match &self (edge 1000000000000 $v) $v)) 10)",
    ]
    # Note: search enumerates matched occurrences in LIFO (reverse slot) order.
    expected = [
        "[(Page (1) complete)]",
        "[(Page (300 2 100 2) complete)]",
        "[(Page (1 1) complete)]",
        "[(Page (ok ok) complete)]",
        "[(Page () complete)]",
        "[(Page () complete)]",
        "[(Page (30 10) complete)]",
        "[(Page (yes2 yes1) complete)]",
        "[(Page (no1) complete)]",
        "[(Page (w1) complete)]",
        "[(Page (-6) complete)]",
        "[(Page (1000000000001) complete)]",
    ]
    # Check exact reversed-slot order with dense off, and oracle agreement with dense on
    check_exact(binary, "selective_and_types_dense_off", "\n".join(rows + queries),
                expected, env_extra={"CETTA_SPACE_DENSE": "off"})
    out_on, err_on, rc_on = run_raw(binary, "\n".join(rows + queries))
    out_or, err_or, rc_or = run_raw(binary, "\n".join(
        rows + ["(ctx (Contextual 0 (sentinel_unused 0)))"] + queries))
    require("selective_and_types_dense_on_rc", rc_on == 0 and rc_or == 0 and err_on == "" and err_or == "")
    require("selective_and_types_dense_on_eq", out_on == out_or,
            f"dense_on={out_on!r}\noracle={out_or!r}")


def test_repeated_vars_and_open_stored(binary):
    rows = [f"(p {i} {i + 1})" for i in range(30)]
    rows.extend([
        "(p 5 5)",
        "(p 7 7)",
        "(p 5 5)",         # duplicate self-loop
        "(p $z $z)",       # repeated variable in stored atom
        "(p $any 99)",     # open variable in stored atom
        "(q 1 2 1)",
        "(q 1 2 3)",
        "(q 4 2 4)",
        "($h 8 9)",        # variable head in stored atom
    ])
    queries = [
        # Warm certification on cold query
        "!(take (search (match &self (p 0 $v) $v)) 10)",
        # Repeated var in pattern on warm space
        "!(take (search (match &self (p $x $x) $x)) 20)",
        # Ground query meeting stored repeated var (p $z $z) and (p 5 5)x2
        "!(take (search (match &self (p 5 5) hit)) 10)",
        # Ground query (p 5 6) must match (p 5 6) ONLY, NOT (p $z $z)!
        "!(take (search (match &self (p 5 6) hit)) 10)",
        # Selective query meeting stored open var (p $any 99) AND (p $z $z)
        "!(take (search (match &self (p 99 $v) $v)) 10)",
        "!(take (search (match &self (p 42 99) hit)) 10)",
        # Repeated var + bound scalar in pattern
        "!(take (search (match &self (q $x 2 $x) $x)) 10)",
        # Variable-headed stored atom ($h 8 9) matched by rigid pattern
        "!(take (search (match &self (p 8 9) hit)) 10)",
        "!(take (search (match &self (other 8 9) hit)) 10)",
    ]
    # Note: (p $x $x) matches (p 5 5), (p 7 7), (p 5 5), (p $z $z), (p $any 99) [with $x=99], ($h 8 9)? No, 8!=9.
    # Instead of printing fresh var names for (p $z $z), count & check concrete hits explicitly!
    queries_clean = [
        "!(take (search (match &self (p 0 $v) $v)) 10)",
        "!(count (reify (match &self (p $x $x) $x)))",
        "!(take (search (match &self (p 5 5) hit)) 10)",
        "!(take (search (match &self (p 5 6) hit)) 10)",
        "!(take (search (match &self (p 99 $v) $v)) 10)",
        "!(take (search (match &self (p 42 99) hit)) 10)",
        "!(take (search (match &self (q $x 2 $x) $x)) 10)",
        "!(take (search (match &self (p 8 9) hit)) 10)",
        "!(take (search (match &self (other 8 9) hit)) 10)",
    ]
    expected = [
        "[(Page (99 0 1) complete)]",        # (p $any 99), (p $z $z), (p 0 1) in LIFO order
        "[5]",  # (p 5 5), (p 7 7), (p 5 5), (p $z $z), (p $any 99)
        "[(Page (hit hit hit) complete)]",  # (p 5 5), (p 5 5), (p $z $z)
        "[(Page (hit) complete)]",          # (p 5 6) only
        "[(Page (99 99) complete)]",        # (p $z $z) -> 99, (p $any 99) -> 99
        "[(Page (hit) complete)]",          # (p $any 99)
        "[(Page (4 1) complete)]",          # LIFO order: (q 4 2 4) after (q 1 2 1)
        "[(Page (hit hit) complete)]",      # (p 8 9) and ($h 8 9)
        "[(Page (hit) complete)]",          # ($h 8 9)
    ]
    check_exact(binary, "repeated_vars_and_open_stored", "\n".join(rows + queries_clean),
                expected, env_extra={"CETTA_SPACE_DENSE": "off"})

    # Top-level stored variable $wild in a large space
    rows_wild = [f"(edge {i} {i + 1})" for i in range(30)] + ["$wild"]
    q_wild = [
        "!(take (search (match &self (edge 0 $v) hit)) 10)",
        "!(count (reify (match &self (edge 5 $v) $v)))",
        "!(count (reify (match &self (edge 999 $v) $v)))",
    ]
    check_exact(binary, "top_level_stored_var", "\n".join(rows_wild + q_wild),
                ["[(Page (hit hit) complete)]", "[2]", "[1]"])


def test_contextual_and_dynamic_taint(binary):
    # 1) Top-level ctx, head-position ctx, nested-argument ctx, and sibling-head ctx
    base = [f"(edge {i} {i + 1})" for i in range(30)]
    # Top-level ctx
    p1 = base + [
        "(ctx (Contextual 0 (edge 1 via-top-ctx)))",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
    ]
    check_exact(binary, "ctx_top_level", "\n".join(p1), [
        "[(Page (1) complete)]",
        "[(Page (via-top-ctx 2) complete)]",
        "[(Page (via-top-ctx 2) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Head-position ctx: ((ctx (Contextual 0 edge)) 1 via-head-ctx)
    p2 = base + [
        "((ctx (Contextual 0 edge)) 1 via-head-ctx)",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
    ]
    check_exact(binary, "ctx_head_position", "\n".join(p2), [
        "[(Page (1) complete)]",
        "[(Page (via-head-ctx 2) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Nested argument ctx under same head vs unrelated head with ctx
    p3 = base + [
        "(other (ctx (Contextual 0 1)) via-other-ctx)",
        "(other 2 plain-other)",
        "(= (helper-ctx $c $x) (ctx $c $x))",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        "!(take (search (match &self (other 1 $v) $v)) 10)",
        "!(take (search (match &self (other 2 $v) $v)) 10)",
    ]
    check_exact(binary, "ctx_sibling_head_isolation", "\n".join(p3), [
        "[(Page (1) complete)]",
        "[(Page (2) complete)]",
        "[(Page (via-other-ctx) complete)]",
        "[(Page (plain-other) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Dynamic append-then-taint-then-remove-then-re-index!
    p4 = base + [
        # Cold query certifies plain space
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        # Warm indexed query
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        # Append plain atom -> append-only incremental certification stays hot
        "!(add-atom &self (edge 1 plain-added))",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        # Append argument-nested ctx -> must taint head `edge` immediately!
        "!(add-atom &self (edge (ctx (Contextual 0 2)) arg-ctx))",
        "!(take (search (match &self (edge 2 $v) $v)) 10)",
        # Append top-level ctx -> must set taint_all immediately!
        "!(add-atom &self (ctx (Contextual 0 (edge 1 top-ctx))))",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        # Remove both ctx atoms -> prefix_epoch changes -> recertifies clean!
        "!(remove-atom &self (ctx (Contextual 0 (edge 1 top-ctx))))",
        "!(remove-atom &self (edge (ctx (Contextual 0 2)) arg-ctx))",
        "!(take (search (match &self (edge 1 $v) $v)) 10)",
        "!(take (search (match &self (edge 2 $v) $v)) 10)",
        # Append again after removal to verify fresh cert works
        "!(add-atom &self (edge 2 post-remove))",
        "!(take (search (match &self (edge 2 $v) $v)) 10)",
    ]
    check_exact(binary, "ctx_dynamic_append_remove", "\n".join(p4), [
        "[(Page (1) complete)]",
        "[(Page (2) complete)]",
        "[()]",
        "[(Page (plain-added 2) complete)]",
        "[()]",
        "[(Page (arg-ctx 3) complete)]",
        "[()]",
        "[(Page (top-ctx plain-added 2) complete)]",
        "[()]",
        "[()]",
        "[(Page (plain-added 2) complete)]",
        "[(Page (3) complete)]",
        "[()]",
        "[(Page (post-remove 3) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})


def test_binders_and_notation(binary):
    # A query with no page owner is eligible for the eager machine.
    # The same binder check applies to its first read and an appended row.
    check_exact(binary, "direct_nested_notation", """
        (item 0 base)
        !(match &self (item 0 $f) $f)
        (item 1 (fn x Nat x))
        (item 2 (node (Pi x Nat Nat)))
        (item 3 (node (Sigma x Nat (Id Nat x x))))
        !(match &self (item 1 $f) $f)
        !(match &self (item 2 $f) $f)
        !(match &self (item 3 $f) $f)
        !(take (search (match &self (item 3 $f) $f)) 1)
    """, ["[base]", "[(Lam Nat (idx 0))]", "[(node (Pi Nat Nat))]",
          "[(node (Sigma Nat (Id Nat (idx 0) (idx 0))))]",
          "[(Page ((node (Sigma Nat (Id Nat (idx 0) (idx 0))))) complete)]"])
    # Stored Relay notation inside an argument of a data relation + top-level fn/Pi/ABTBind
    rows = [f"(edge {i} {i + 1})" for i in range(30)]
    p1 = rows + [
        "(item 1 (fn x Nat x))",
        "(item 2 (ABTBind Lam (Binders x) x))",
        "(item 3 (Pi x Nat Nat))",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (item 1 $f) $f)) 10)",
        "!(take (search (match &self (item 2 $f) $f)) 10)",
        "!(take (search (match &self (item 3 $f) $f)) 10)",
        "!(take (search (match &self (item 1 999) bad)) 10)",
    ]
    check_exact(binary, "relay_notation_in_args", "\n".join(p1), [
        "[(Page (1) complete)]",
        "[(Page ((Lam Nat (idx 0))) complete)]",
        "[(Page ((Lam (idx 0))) complete)]",
        "[(Page ((Pi Nat Nat)) complete)]",
        "[(Page () complete)]",
    ])

    # Top-level notation atoms in space -> taints all safely; bound index cannot
    # escape a nullary variable, while closed bodies and contextual patterns match.
    p2 = rows + [
        "(fn x Nat zero)",
        "(fn x Nat x)",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (Lam Nat $b) $b)) 10)",
        "!(take (search (match &self (Lam Nat (ctx $b (idx 0))) $b)) 10)",
        "!(take (search (match &self (edge 5 $v) $v)) 10)",
    ]
    check_exact(binary, "relay_top_level_notation", "\n".join(p2), [
        "[(Page (1) complete)]",
        "[(Page (zero) complete)]",
        "[(Page ((Contextual 1 (lam (idx 0))) (Contextual 1 (lam zero))) complete)]",
        "[(Page (6) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Space with residual contextual equation in caller bindings (eq_len > 0)
    p3 = rows + [
        "(tag (f a) ok)",
        "!(unify (fn x (ctx $p x)) (fn y (f y)) (match &self (tag (ctx $p a) $v) $v) bad)",
    ]
    check_exact(binary, "caller_contextual_bindings", "\n".join(p3), ["[ok]"])


def test_linked_modules_and_unions(binary):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "mod_plain.metta").write_text(
            "\n".join([f"(road {i} m{i})" for i in range(25)] + ["(road 1 m-dup)"]) + "\n"
        )
        (folder / "mod_ctx.metta").write_text(
            "\n".join([f"(road {i} c{i})" for i in range(25)] + [
                "(ctx (Contextual 0 (road 1 mod-ctx-hit)))"
            ]) + "\n"
        )
        # Own facts are scanned before linked module facts; search yields LIFO
        # (reverse scan order), so module facts appear before own facts.
        p1 = [
            '!(import! &self "mod_plain.metta")',
            *(f"(road {i} own{i})" for i in range(25)),
            "(road 1 own-second)",
            "!(take (search (match &self (road 0 $v) $v)) 10)",
            "!(take (search (match &self (road 1 $v) $v)) 10)",
            "!(add-atom &self (road 1 own-third))",
            "!(take (search (match &self (road 1 $v) $v)) 10)",
            # Importing a second module with ctx MUST invalidate &self's cert!
            '!(import! &self "mod_ctx.metta")',
            "!(take (search (match &self (road 1 $v) $v)) 10)",
        ]
        check_exact(binary, "linked_module_order_and_invalidation", "\n".join(p1), [
            "[()]",
            "[(Page (m0 own0) complete)]",
            "[(Page (m-dup m1 own-second own1) complete)]",
            "[()]",
            "[(Page (m-dup m1 own-third own-second own1) complete)]",
            "[()]",
            "[(Page (mod-ctx-hit c1 m-dup m1 own-third own-second own1) complete)]",
        ], cwd=folder, env_extra={"CETTA_SPACE_DENSE": "off"})

        # Union spaces (| &s1 &s2): one plain, one contextual, plus mutation!
        p2 = [
            "!(bind! &s1 (new-space))",
            "!(bind! &s2 (new-space))",
            *(f"!(add-atom &s1 (edge {i} a{i}))" for i in range(25)),
            *(f"!(add-atom &s2 (edge {i} b{i}))" for i in range(25)),
            "!(add-atom &s2 (ctx (Contextual 0 (edge 3 ctx-b))))",
            "!(take (search (match (| &s1 &s2) (edge 0 $v) $v)) 10)",
            "!(take (search (match (| &s1 &s2) (edge 3 $v) $v)) 10)",
            "!(add-atom &s1 (edge 3 a3-late))",
            "!(take (search (match (| &s1 &s2) (edge 3 $v) $v)) 10)",
        ]
        out, err, rc = run_raw(binary, "\n".join(p2), env_extra={"CETTA_SPACE_DENSE": "off"})
        require("union_spaces", rc == 0 and err == "", f"rc={rc} err={err!r}")
        tail = out.splitlines()[-4:]
        require("union_spaces_tail", tail == [
            "[(Page (b0 a0) complete)]",
            "[(Page (ctx-b b3 a3) complete)]",
            "[()]",
            "[(Page (ctx-b b3 a3-late a3) complete)]",
        ], f"got {tail}")


def test_threshold_growth_and_revalidation(binary):
    # Start below MATCH_TRIE_THRESHOLD (16), grow above 16, query, then revalidate!
    p1 = [
        *(f"(road {i} {i + 1})" for i in range(10)),
        "!(take (search (match &self (road 2 $v) $v)) 10)",
        *(f"!(add-atom &self (road {i} {i + 1}))" for i in range(10, 40)),
        "!(take (search (match &self (road 2 $v) $v)) 10)",
        "!(take (search (match &self (road 25 $v) $v)) 10)",
        # Retained read + disjoint append -> revalidated; conflicting append -> invalidated!
        "!(bind! &w (search (amb (match &self (road 3 $v) $v) (match &self (road 4 $v) $v))))",
        "!(work:schedule &w dfs)",
        "!(take &w 1)",
        "!(add-atom &self (road 99 100))",
        "!(work:revalidate &w)",
        "!(take &w 1)",
        # Now a conflicting append on an active retained read
        "!(bind! &w2 (search (amb (match &self (road 5 $v) $v) (match &self (road 6 $v) $v))))",
        "!(work:schedule &w2 dfs)",
        "!(take &w2 1)",
        "!(add-atom &self (road 5 555))",
        "!(work:revalidate &w2)",
    ]
    out, err, rc = run_raw(binary, "\n".join(p1))
    require("threshold_and_revalidation", rc == 0 and err == "", f"rc={rc} err={err!r}")
    lines = out.splitlines()
    # Check the last 11 outputs corresponding to the queries after the 30 add-atoms
    tail = lines[-13:]
    expected_tail = [
        "[(Page (3) complete)]",
        "[(Page (26) complete)]",
        "[()]",
        "[dfs]",
        "[(Page (4) more)]",
        "[()]",
        "[revalidated]",
        "[(Page (5) complete)]",
        "[()]",
        "[dfs]",
        "[(Page (6) more)]",
        "[()]",
        "[invalidated]",
    ]
    require("threshold_and_revalidation_tail", tail == expected_tail,
            f"\n  got:      {tail}\n  expected: {expected_tail}")


def test_captures_and_disjunctions(binary):
    # Top-level disjunction (| ...) on cold and warm spaces + captured variables
    rows = [f"(edge {i} {i + 1})" for i in range(30)]
    p1 = rows + [
        "!(take (search (match &self (| (edge 1 $v) (edge 5 $v) (edge 10 $v)) $v)) 10)",
        "!(take (search (match &self (| (edge 2 $v) (edge 20 $v)) $v)) 10)",
    ]
    check_exact(binary, "disjunction_first_pattern", "\n".join(p1), [
        "[(Page (11 6 2) complete)]",
        "[(Page (21 3) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Captured variable in a stored atom on a warm space, including shared
    # identity across legs and cross-query capture commitment
    p2 = [
        *(f"(edge {i} {i + 1})" for i in range(30)),
        "!(add-atom &self (capture ($x) (edge $x 77)))",
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(count (reify (match &self (edge 5 77) hit)))",
        "!(count (reify (match &self (edge 5 88) hit)))",
        "!(count (reify (match &self (, (edge 5 77) (edge 6 77)) clash)))",
        "!(count (reify (match &self (, (edge 5 77) (edge 5 77)) same)))",
    ]
    check_exact(binary, "captured_var_warm_space", "\n".join(p2), [
        "[()]",
        "[(Page (77 1) complete)]",
        "[1]",
        "[0]",
        "[0]",
        "[1]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Taint-table overflow (> 32 distinct contextual heads) must degrade to
    # taint_all conservatively and preserve exact answers for every head.
    p3 = [f"(edge {i} {i + 1})" for i in range(35)]
    p3 += [f"(h{i} (ctx (Contextual 0 1)) v{i})" for i in range(36)]
    p3 += [
        "!(take (search (match &self (edge 0 $v) $v)) 10)",
        "!(take (search (match &self (h0 1 $v) $v)) 10)",
        "!(take (search (match &self (h35 1 $v) $v)) 10)",
        "!(take (search (match &self (edge 10 $v) $v)) 10)",
    ]
    check_exact(binary, "taint_cap_overflow", "\n".join(p3), [
        "[(Page (1) complete)]",
        "[(Page (v0) complete)]",
        "[(Page (v35) complete)]",
        "[(Page (11) complete)]",
    ], env_extra={"CETTA_SPACE_DENSE": "off"})

    # Cache slot collision (> 64 distinct spaces): one plain, one contextual
    # colliding across many spaces must never cross-contaminate certs.
    p4 = []
    for s in range(70):
        p4.append(f"!(bind! &sp{s} (new-space))")
        for i in range(18):
            p4.append(f"!(add-atom &sp{s} (edge {i} {s}))")
        if s % 2 == 1:
            p4.append(f"!(add-atom &sp{s} (ctx (Contextual 0 (edge 1 ctx-{s}))))")
    p4 += [
        "!(take (search (match &sp0 (edge 1 $v) $v)) 10)",
        "!(take (search (match &sp64 (edge 1 $v) $v)) 10)",
        "!(take (search (match &sp1 (edge 1 $v) $v)) 10)",
        "!(take (search (match &sp65 (edge 1 $v) $v)) 10)",
        "!(take (search (match &sp0 (edge 1 $v) $v)) 10)",
        "!(take (search (match &sp65 (edge 1 $v) $v)) 10)",
    ]
    out, err, rc = run_raw(binary, "\n".join(p4), env_extra={"CETTA_SPACE_DENSE": "off"})
    require("cache_slot_collision_rc", rc == 0 and err == "", f"rc={rc} err={err!r}")
    tail = out.splitlines()[-6:]
    require("cache_slot_collision_tail", tail == [
        "[(Page (0) complete)]",
        "[(Page (64) complete)]",
        "[(Page (ctx-1 1) complete)]",
        "[(Page (ctx-65 65) complete)]",
        "[(Page (0) complete)]",
        "[(Page (ctx-65 65) complete)]",
    ], f"got {tail}")


FRESH_VAR_RE = re.compile(r"\$[A-Za-z0-9_:-]+#\d+")


def canon_fresh_vars(text):
    """Alpha-canonicalize fresh epoch variable spellings per output line while
    preserving equality vs distinctness of repeated variables within each line."""
    out_lines = []
    for line in text.splitlines():
        seen = {}
        def repl(match):
            tok = match.group(0)
            if tok not in seen:
                seen[tok] = f"$V{len(seen)}"
            return seen[tok]
        out_lines.append(FRESH_VAR_RE.sub(repl, line))
    return "\n".join(out_lines)


def test_differential_against_contextual_oracle(binary, seeds):
    """Compare indexed execution against the exact same program with a harmless
    top-level contextual sentinel that forces the unindexed contextual scan."""
    for seed in range(seeds):
        rng = random.Random(20261226 + seed)
        atoms = []
        n_rows = rng.randint(22, 65)
        heads = ["edge", "road", "tag"]
        vals = [0, 1, 2, 3, 4, "a", "b", "True", "False", '"s1"', '"s2"']
        for _ in range(n_rows):
            h = rng.choice(heads)
            kind = rng.randrange(12)
            if kind == 0:
                atoms.append(f"({h} $v {rng.choice(vals)})")
            elif kind == 1:
                atoms.append(f"({h} {rng.choice(vals)} $v)")
            elif kind == 2:
                atoms.append(f"({h} $v $v)")
            elif kind == 3:
                atoms.append(f"({h} (box {rng.choice(vals)}) {rng.choice(vals)})")
            else:
                atoms.append(f"({h} {rng.choice(vals)} {rng.choice(vals)})")
        if seed % 4 == 0:
            atoms.append("(= (unrelated-ctx $c $x) (ctx $c $x))")
        if seed % 5 == 0:
            atoms.append("(tag (ctx (Contextual 0 1)) from-tag-ctx)")

        # Build a sequence of queries interleaved with appends & removals!
        ops = []
        for q in range(8):
            h = rng.choice(heads)
            shape = rng.randrange(6)
            v1 = rng.choice(vals)
            v2 = rng.choice(vals)
            if shape == 0:
                ops.append(f"!(take (search (match &self ({h} {v1} $y) $y)) 50)")
            elif shape == 1:
                ops.append(f"!(take (search (match &self ({h} $x {v2}) $x)) 50)")
            elif shape == 2:
                ops.append(f"!(take (search (match &self ({h} {v1} {v2}) ok)) 50)")
            elif shape == 3:
                ops.append(f"!(count (reify (match &self ({h} $x $x) $x)))")
            elif shape == 4:
                h2 = rng.choice(heads)
                ops.append(f"!(take (search (match &self (, ({h} {v1} $m) ({h2} $m $y)) (P $m $y))) 50)")
            else:
                ops.append(f"!(take (search (match &self (| ({h} {v1} $y) ({h} {v2} $y)) $y)) 50)")
            if q == 2:
                ops.append(f"!(add-atom &self ({h} {v1} added-plain))")
            elif q == 4:
                # Remove one ground atom if present
                ops.append(f"!(remove-atom &self ({h} {v1} added-plain))")
            elif q == 5 and seed % 3 == 0:
                ops.append(f"!(add-atom &self (ctx (Contextual 0 ({h} {v1} late-ctx))))")

        prog_indexed = "\n".join(atoms + ops)
        # Adding a non-matching top-level ctx sentinel forces taint_all=true
        # (ordinary unindexed contextual scan) without changing any query answer!
        prog_oracle = "\n".join(atoms + ["(ctx (Contextual 0 (sentinel_unused 0)))"] + ops)

        env_extra = {"CETTA_SPACE_DENSE": "off"} if seed % 2 == 0 else None
        out_i, err_i, rc_i = run_raw(binary, prog_indexed, env_extra=env_extra)
        out_o, err_o, rc_o = run_raw(binary, prog_oracle, env_extra=env_extra)
        require(f"diff_seed_{seed}_rc", rc_i == 0 and rc_o == 0 and err_i == "" and err_o == "",
                f"indexed=({rc_i}, {err_i!r}) oracle=({rc_o}, {err_o!r})")
        ci, co = canon_fresh_vars(out_i), canon_fresh_vars(out_o)
        require(f"diff_seed_{seed}_out", ci == co,
                f"mismatch on seed {seed} (dense={env_extra is None}):\n  indexed={ci[:400]!r}\n  oracle ={co[:400]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--seeds", type=int, default=40)
    opts = parser.parse_args()
    binary = opts.binary.resolve(strict=True)
    test_selective_and_types(binary)
    test_repeated_vars_and_open_stored(binary)
    test_contextual_and_dynamic_taint(binary)
    test_binders_and_notation(binary)
    test_linked_modules_and_unions(binary)
    test_threshold_growth_and_revalidation(binary)
    test_captures_and_disjunctions(binary)
    test_differential_against_contextual_oracle(binary, opts.seeds)
    print(f"PASS: first-pattern index suite ({opts.seeds} differential seeds + 7 targeted groups)")


if __name__ == "__main__":
    main()
