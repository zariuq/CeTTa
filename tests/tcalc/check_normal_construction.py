#!/usr/bin/env python3
"""Verify generic construction-time normalization (a) cancellation + (b) carriers
in the tcalc core, independent of any guest language.

Covers:
  - (a) Directed cancellation (normal-cancel (OUTER (INNER $x)) $x)
  - (a2) Disjoint cancellations and mutual inverses (Laws.Apart)
  - (b) Carriers: bag, set, vec with/without flatten, with/without unit, and open
        carriers on multiset and set stores
  - (a)+(b) combined, binder substitution re-sorting, deep nesting (stack-safe)
  - Guard normalization (<, <=, + sums), multi-firing step modes (rule_idx spellings),
    and full binder display-spelling preservation through carriers and beta-cancels
  - Differential agreement: fast (shortcuts=taken) == checked == reference (none)
    across observe=outcomes, observe=run (canonical & rotating), observe=final,
    including display spellings of binders inside carriers and cancellations
  - Invalid presentations (including inconsistent overlaps, binary-digits,
    builtin collections in patterns, malformed normal-cancel)
  - Construction laws alone confer no conversion proof
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


STANDALONE = False


def run_tcalc(binary: Path, program: str, *, profile: str | None = None,
              expect_ok: bool = True, work: Path | None = None,
              cetta_check: str | None = None) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    if cetta_check is not None:
        env["CETTA_CHECK"] = cetta_check
    else:
        env.pop("CETTA_CHECK", None)

    def build_cmd(path: Path) -> list[str]:
        if STANDALONE:
            return [str(binary), profile, str(path)] if profile else [str(binary), str(path)]
        cmd = [str(binary), "--lang", "tcalc"]
        if profile:
            cmd.extend(["--profile", profile])
        cmd.append(str(path))
        return cmd

    if work is None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "prog.tcalc"
            p.write_text(program, encoding="utf-8")
            res = subprocess.run(build_cmd(p), capture_output=True, text=True, env=env)
    else:
        p = work / "prog.tcalc"
        p.write_text(program, encoding="utf-8")
        res = subprocess.run(build_cmd(p), capture_output=True, text=True, env=env)
    if expect_ok and res.returncode != 0:
        raise AssertionError(
            f"Expected success (rc=0), got rc={res.returncode}\n"
            f"PROFILE: {profile} CETTA_CHECK: {cetta_check}\nPROGRAM:\n{program}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    if not expect_ok and res.returncode == 0:
        raise AssertionError(
            f"Expected invalid data (rc!=0), but succeeded!\n"
            f"PROFILE: {profile} CETTA_CHECK: {cetta_check}\nPROGRAM:\n{program}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def extract_lines(stdout: str, prefix: str) -> list[str]:
    return [ln.strip() for ln in stdout.splitlines() if ln.strip().startswith(prefix)]


def check_differential(binary: Path, label: str, program: str, work: Path) -> None:
    """Assert fast (taken) == checked == reference (none) across outcomes,
    run (canonical & rotating), and final."""
    modes = [
        ("observe=outcomes", "(outcome"),
        ("observe=run,schedule=canonical", "(state"),
        ("observe=run,schedule=rotating", "(state"),
        ("observe=final,schedule=canonical", "(state"),
        ("observe=final,schedule=rotating", "(state"),
    ]
    for mode, prefix in modes:
        taken = run_tcalc(binary, program, profile=mode, work=work, cetta_check=None)
        checked = run_tcalc(binary, program, profile=mode, work=work, cetta_check="tcalc.shortcuts=checked")
        ref = run_tcalc(binary, program, profile=mode, work=work, cetta_check="tcalc.shortcuts=reference")
        assert "(shortcuts disagreed)" not in checked.stdout and "(shortcuts disagreed)" not in checked.stderr, (
            f"{label} ({mode}): shortcut disagreement!\n{checked.stdout}\n{checked.stderr}"
        )
        t_lines = extract_lines(taken.stdout, prefix)
        c_lines = extract_lines(checked.stdout, prefix)
        r_lines = extract_lines(ref.stdout, prefix)
        assert t_lines == c_lines == r_lines, (
            f"{label} ({mode}): differential mismatch!\n"
            f"  taken:   {t_lines}\n  checked: {c_lines}\n  ref:     {r_lines}"
        )


def test_single_cancellation(binary: Path, work: Path) -> None:
    # Static + dynamic cancellation + non-cancelling reverse + ground make template + checks
    prog = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(transform Step (take (In $x)) (make (Out (F $x)) (Ground (F (G (K))))))
(transform CheckEq (take (Probe $x)) (check (= (F $x) (A))) (make (EqOk)))
(transform CheckNeq (take (Neq $x)) (check (/= (F $x) (A))) (make (NeqFired)))
(In (G (A)))
(Rev (G (F (A))))
(Probe (G (A)))
(Neq (G (A)))
(Static (F (G (B))))
"""
    res = run_tcalc(binary, prog, work=work)
    outs = extract_lines(res.stdout, "(outcome")
    assert len(outs) == 1, res.stdout
    out = outs[0]
    assert "(Out (A))" in out, out
    assert "(Ground (K))" in out, out
    assert "(Rev (G (F (A))))" in out, out  # reverse does NOT cancel
    assert "(EqOk)" in out, out
    assert "(NeqFired)" not in out, out     # (/= (F (G (A))) (A)) must fail!
    assert "(Static (B))" in out, out
    check_differential(binary, "single_cancellation", prog, work)

    # Fix 1: < and <= guards on dynamic (F $x), ground (F (G 3)), and sum (+ (F $x) 1)
    prog_guards = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(transform LessDyn (take (D1 $x)) (check (< (F $x) 5)) (make (OkDyn)))
(transform LeqGround (take (D2 $x)) (check (<= (F (G 3)) (F $x))) (make (OkGround)))
(transform LessSum (take (D3 $x)) (check (< (+ (F $x) 1) 10)) (make (OkSum)))
(transform LeqSumRight (take (D4 $x)) (check (<= 4 (+ (F $x) 1))) (make (OkSumRight)))
(transform FailLess (take (D5 $x)) (check (< (+ (F $x) 1) 4)) (make (BadFired)))
(D1 (G 4))
(D2 (G 3))
(D3 (G 8))
(D4 (G 3))
(D5 (G 3))
"""
    res_g = run_tcalc(binary, prog_guards, work=work)
    gouts = extract_lines(res_g.stdout, "(outcome")
    assert len(gouts) == 1, res_g.stdout
    gout = gouts[0]
    assert "(OkDyn)" in gout and "(OkGround)" in gout and "(OkSum)" in gout and "(OkSumRight)" in gout, gout
    assert "(BadFired)" not in gout and "(D5 (G 3))" in gout, gout
    check_differential(binary, "guards_less_leq_sum", prog_guards, work)

    # Binder inside cancelled subterm (static + dynamic via @apply)
    prog_bind = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(transform Fire (take (Box (a. (@apply $b a))) (Arg $v)) (make (Res (@apply $b (F $v)))))
(Box (a. (Wrap a)))
(Arg (G (u. (Body u))))
"""
    res_b = run_tcalc(binary, prog_bind, work=work)
    assert extract_lines(res_b.stdout, "(outcome") == [
        "(outcome (Res (Wrap (u. (Body u)))))"
    ], res_b.stdout
    check_differential(binary, "cancel_with_binder", prog_bind, work)
    mixed = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (Wrap (bag $x $y))) (read (Tag (set $x))) (make (Pair $x $y)))
(Wrap (bag (F (G a)) b)) (Tag (set (F (G b))))
"""
    pair = run_tcalc(binary, mixed, work=work)
    assert extract_lines(pair.stdout, "(outcome") == ["(outcome (Pair b a) (Tag (set b)))"], pair.stdout
    check_differential(binary, "cancellation_and_members", mixed, work)
    heads = """(step one)
(normal-cancel (F (G $x)) $x)
(transform Read (take (Subject ($h $x))) (make (Found $h $x)))
(Subject (F (G (H a)))) (Subject (F b))
"""
    seen = run_tcalc(binary, heads, work=work)
    assert extract_lines(seen.stdout, "(outcome") == ["(outcome (Found F b) (Found H a))"], seen.stdout
    check_differential(binary, "canonical_head", heads, work)
    print("[PASS] (a) single cancellation (static, dynamic, reverse-inert, ground make, =/!=/</<=+ checks, binders)")


def test_disjoint_cancellations(binary: Path, work: Path) -> None:
    inverse = """(step one)
(normal-cancel (F (G $x)) $x)
(normal-cancel (G (F $x)) $x)
(Out (F (G (F a))) (G (F (G b))) (G (F c)) (F (G d)))"""
    result = run_tcalc(binary, inverse, work=work)
    assert extract_lines(result.stdout, "(outcome") == ["(outcome (Out (F a) (G b) c d))"], result.stdout
    prog = """(step one)
(space multiset)
(normal-cancel (F1 (G1 $x)) $x)
(normal-cancel (F2 (G2 $x)) $x)
(transform Go (take (A $x) (B $y)) (make (R1 (F1 $x)) (R2 (F2 $y))))
(A (G1 (K)))
(B (G2 (M)))
"""
    res = run_tcalc(binary, prog, work=work)
    assert extract_lines(res.stdout, "(outcome") == ["(outcome (R1 (K)) (R2 (M)))"], res.stdout
    check_differential(binary, "disjoint_cancellations", prog, work)
    print("[PASS] (a2) disjoint multiple cancellations (strict Laws.Apart)")


def test_carriers(binary: Path, work: Path) -> None:
    # 1. Closed bag with flatten + unit
    prog_bag = """(step one)
(space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform Match (take (Left $x) (Right $x)) (make (Matched $x)))
(Left (Bag (Z) (B) (Bag (A) (Z))))
(Right (Bag (A) (B)))
(Empty (Bag (Z) (Z)))
(Single (Bag (Z) (C)))
"""
    res = run_tcalc(binary, prog_bag, work=work)
    outs = extract_lines(res.stdout, "(outcome")
    assert outs == ["(outcome (Empty (Z)) (Matched (Bag (A) (B))) (Single (C)))"], outs
    check_differential(binary, "closed_bag_flatten_unit", prog_bag, work)

    # 2. Bag WITHOUT flatten (sorts and drops unit, does NOT splice nested Bag or unwrap singleton)
    prog_noflat = """(step one)
(space multiset)
(normal-carrier Bag bag (unit (Z)))
(transform Match (take (L $x) (R $x)) (make (Ok $x)))
(L (Bag (B) (Z) (A)))
(R (Bag (A) (B)))
(Nested (Bag (Bag (A))))
(Single (Bag (Z) (C)))
"""
    res_nf = run_tcalc(binary, prog_noflat, work=work)
    outs_nf = extract_lines(res_nf.stdout, "(outcome")
    assert outs_nf == [
        "(outcome (Nested (Bag (Bag (A)))) (Ok (Bag (A) (B))) (Single (Bag (C))))"
    ], outs_nf

    # 3. Bag WITHOUT unit
    prog_nounit = """(step one)
(space multiset)
(normal-carrier Bag bag flatten)
(Empty (Bag))
(Pair (Bag (B) (A)))
"""
    res_nu = run_tcalc(binary, prog_nounit, work=work)
    assert extract_lines(res_nu.stdout, "(outcome") == ["(outcome (Empty (Bag)) (Pair (Bag (A) (B))))"], res_nu.stdout

    # 4. Set carrier: idempotence + singleton unwrap after dedup
    prog_set = """(step one)
(space multiset)
(normal-carrier Set set flatten (unit (Z)))
(transform Match (take (L $x) (R $x)) (make (Hit $x)))
(L (Set (B) (A) (B) (Z) (Set (A))))
(R (Set (A) (B)))
(Collapsed (Set (C) (C) (Z)))
"""
    res_set = run_tcalc(binary, prog_set, work=work)
    assert extract_lines(res_set.stdout, "(outcome") == [
        "(outcome (Collapsed (C)) (Hit (Set (A) (B))))"
    ], res_set.stdout
    check_differential(binary, "closed_set", prog_set, work)

    # 5. Vec carrier: order-preserving flatten + unit
    prog_vec = """(step one)
(space multiset)
(normal-carrier Vec vec flatten (unit (Z)))
(transform Match (take (L $x) (R $x)) (make (Hit)))
(L (Vec (B) (Z) (Vec (A) (C))))
(R (Vec (A) (B) (C)))
(Ordered (Vec (B) (Z) (Vec (A) (C))))
"""
    res_vec = run_tcalc(binary, prog_vec, work=work)
    outs_vec = extract_lines(res_vec.stdout, "(outcome")
    assert len(outs_vec) == 1 and "(Hit)" not in outs_vec[0], outs_vec
    assert "(Ordered (Vec (B) (A) (C)))" in outs_vec[0], outs_vec

    # 6. Open bag carrier on multiset store
    prog_open_bag = """(step one)
(space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform Split (take (Go $x)) (make (Bag (Z) $x (Done))))
(transform Drop (take (DropMe)) (make (Z)))
(Bag (Z) (Go (Bag (A) (B))) (DropMe))
"""
    res_ob = run_tcalc(binary, prog_open_bag, work=work)
    assert extract_lines(res_ob.stdout, "(outcome") == ["(outcome (A) (B) (Done))"], res_ob.stdout
    check_differential(binary, "open_bag_multiset", prog_open_bag, work)

    # 7. Open set carrier on set store
    prog_open_set = """(step one)
(space set)
(normal-carrier Set set flatten (unit (Z)) open)
(transform Split (take (Go $x)) (make (Set $x $x (Done) (Z))))
(Set (Go (A)) (Go (A)) (Z))
"""
    res_os = run_tcalc(binary, prog_open_set, work=work)
    assert extract_lines(res_os.stdout, "(outcome") == ["(outcome (A) (Done))"], res_os.stdout
    check_differential(binary, "open_set_store", prog_open_set, work)
    print("[PASS] (b) carriers (bag/set/vec, flatten/no-flatten, unit/no-unit, open multiset + open set)")


def test_combined_binders_and_depth(binary: Path, work: Path) -> None:
    # (a)+(b) combined + binder substitution re-sorting inside Bag + nondet race
    prog_comb = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform Comm (take (Recv $c (x. (@apply $b x))) (Send $c $v)) (make (@apply $b $v)))
(Bag
  (Z)
  (Recv (F (Bag (Z) (G (Ch)))) (x. (Bag (Tag (y. (Use y))) (Item (F x)))))
  (Send (Ch) (G (A)))
  (Recv (Ch) (z. (Alt (w. (Body w z))))))
"""
    res = run_tcalc(binary, prog_comb, work=work)
    outs = extract_lines(res.stdout, "(outcome")
    assert len(outs) == 2, outs
    assert any("(Item (A))" in o and "(Tag (y. (Use y)))" in o for o in outs), outs
    assert any("(Alt (w. (Body w (G (A)))))" in o for o in outs), outs
    check_differential(binary, "combined_binders_race", prog_comb, work)

    # Binder substitution causing re-sort inside Bag (quoted channel comparison)
    prog_resort = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform Beta (take (App (x. (@apply $b x)) $v)) (make (@apply $b $v)))
(transform Sync (take (Wait $c) (Ping $c)) (make (Synced)))
(App (x. (Wait (F (Bag (Z) (C) x)))) (A))
(Ping (F (Bag (A) (C))))
"""
    res_rs = run_tcalc(binary, prog_resort, work=work)
    assert extract_lines(res_rs.stdout, "(outcome") == ["(outcome (Synced))"], res_rs.stdout
    check_differential(binary, "binder_subst_resort", prog_resort, work)

    # Fix 3: Multi-firing step modes preserve distinct rule norm_products spellings (no stale fire_rule!)
    prog_multi = """(space multiset)
(normal-cancel (F (G $x)) $x)
(transform R1 (take (In1)) (make (Out1 (F (G (x1. x1))))))
(transform R2 (take (In2)) (make (Out2 (F (G (x2. x2))))))
(In1)
(In2)
"""
    for step_mode in ("one", "bag", "synchronous", "round", "every", "maximal"):
        res_m = run_tcalc(binary, prog_multi, profile=f"step={step_mode}", work=work)
        mouts = extract_lines(res_m.stdout, "(outcome")
        assert mouts == ["(outcome (Out1 (x1. x1)) (Out2 (x2. x2)))"], (step_mode, mouts)

    # Fix 4 Repro 1: Pure Rho-style parallel receivers inside a receiver keep distinct spellings a0,a1,b0,b1
    prog_rho_sp = """(step one)
(space multiset)
(normal-cancel (Q (D $x)) $x)
(normal-carrier Par bag flatten (unit (Z)) open)
(transform Comm (take (In $n (x0. (x1. (@apply $p x0 x1)))) (Out $n $q)) (make (@apply $p (Q $q) $q)))
(In (Q (Z)) (x0. (x1. (Par (In x0 (a0. (a1. (Z)))) (In x0 (b0. (b1. (Z))))))))
(Out (Q (Z)) (Z))
"""
    res_rsp = run_tcalc(binary, prog_rho_sp, work=work)
    routs = extract_lines(res_rsp.stdout, "(outcome")
    assert len(routs) == 1, routs
    assert "(a0. (a1. (Z)))" in routs[0] and "(b0. (b1. (Z)))" in routs[0], routs
    assert "(v." not in routs[0], routs
    check_differential(binary, "rho_parallel_recv_spellings", prog_rho_sp, work)

    # Fix 4 Repro 2: Carrier + open + beta-cancel preserves 4 distinct binder names u,v,w,z and c,b,u
    prog_sp2 = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform Beta (take (App (x. (@apply $p x)) $v)) (make (@apply $p $v)))
(transform MakeBag (take (Go $x)) (make (Bag (Z) (F $x) (Keep (w. w)) (Keep (z. z)))))
(App (x. (Bag (Z) (F x) (Keep (v. v)))) (G (Keep (u. u))))
(Go (G (Keep (c. c))))
(App (x. (Keep (F x))) (G (b. b)))
"""
    res_sp2 = run_tcalc(binary, prog_sp2, work=work)
    s2outs = extract_lines(res_sp2.stdout, "(outcome")
    assert len(s2outs) == 1, s2outs
    for expected_lam in ("(u. u)", "(v. v)", "(w. w)", "(z. z)", "(c. c)", "(b. b)"):
        assert expected_lam in s2outs[0], (expected_lam, s2outs[0])
    check_differential(binary, "carrier_open_betacancel_spellings", prog_sp2, work)

    # Round-2 Defect 1 regressions: HO pattern variables (@apply $p ...) inside normal-carrier
    # SP7_RHO_REPL_MAKE_PPAR: replicating receiver producing Par with (@apply $p ...) and sibling
    prog_sp7 = """(step one)
(space multiset)
(normal-cancel (Q (D $x)) $x)
(normal-carrier Par bag flatten (unit (Z)) open)
(transform Repl (take (In $n (x0. (x1. (@apply $p x0 x1)))) (Out $n $q))
  (make (Par (In (Done) (y0. (y1. (@apply $p y0 y1)))) (@apply $p (Q $q) $q))))
(In (Q (Z)) (x0. (x1. (In x0 (a1. (a2. (Out a1 (Z))))))))
(Out (Q (Z)) (Z))
"""
    res_sp7 = run_tcalc(binary, prog_sp7, work=work)
    sp7_outs = extract_lines(res_sp7.stdout, "(outcome")
    assert len(sp7_outs) == 1, sp7_outs
    for tok in ("(a1. (a2.", "(y0. (y1."):
        assert tok in sp7_outs[0], (tok, sp7_outs[0])
    assert "(v." not in sp7_outs[0], sp7_outs
    check_differential(binary, "SP7_RHO_REPL_MAKE_PPAR", prog_sp7, work)

    # FIX4A: (@apply $p $a) inside carrier preserving body binder a1
    prog_fix4a = """(step one)
(space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (Go (x. (@apply $p x)) $v)) (make (Bag (Z) (@apply $p $v) (Other))))
(Go (x. (Wrap x (a1. a1))) (Val))
"""
    res_4a = run_tcalc(binary, prog_fix4a, work=work)
    o4a = extract_lines(res_4a.stdout, "(outcome")
    assert len(o4a) == 1 and "(a1. a1)" in o4a[0] and "(v." not in o4a[0], o4a
    check_differential(binary, "FIX4A", prog_fix4a, work)

    # FIX4B: (@apply $p $a) inside carrier alongside binder-bearing sibling preserving y and a1
    prog_fix4b = """(step one)
(space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (Go (x. (@apply $p x)) $v)) (make (Bag (Keep (y. y)) (@apply $p $v))))
(Go (x. (Keep (a1. (Pair x a1)))) (Val))
"""
    res_4b = run_tcalc(binary, prog_fix4b, work=work)
    o4b = extract_lines(res_4b.stdout, "(outcome")
    assert len(o4b) == 1 and "(y. y)" in o4b[0] and "(a1. (Pair (Val) a1))" in o4b[0] and "(v." not in o4b[0], o4b
    check_differential(binary, "FIX4B", prog_fix4b, work)

    # FIX4I: two HO pattern variables inside carrier preserving p1 and p2
    prog_fix4i = """(step one)
(space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (Dual (x. (@apply $f x)) (y. (@apply $g y)) $v))
  (make (Bag (@apply $f $v) (@apply $g $v))))
(Dual (x. (Tag1 (p1. (Pair x p1)))) (y. (Tag2 (p2. (Pair y p2)))) (K))
"""
    res_4i = run_tcalc(binary, prog_fix4i, work=work)
    o4i = extract_lines(res_4i.stdout, "(outcome")
    assert len(o4i) == 1 and "(p1. (Pair (K) p1))" in o4i[0] and "(p2. (Pair (K) p2))" in o4i[0] and "(v." not in o4i[0], o4i
    check_differential(binary, "FIX4I", prog_fix4i, work)

    # SP2: 2-arg (@apply $p $a $b) inside carrier preserving v1 and sibling w1
    prog_sp2_ho = """(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (Pair2 (x. (y. (@apply $p x y))) $a $b))
  (make (Bag (Z) (@apply $p (F $a) $b) (Sib (w1. w1)))))
(Pair2 (x. (y. (Body x y (v1. (Triple x y v1))))) (G (A)) (B))
"""
    res_sp2_ho = run_tcalc(binary, prog_sp2_ho, work=work)
    osp2 = extract_lines(res_sp2_ho.stdout, "(outcome")
    assert len(osp2) == 1 and "(v1. (Triple (A) (B) v1))" in osp2[0] and "(w1. w1)" in osp2[0] and "(v." not in osp2[0], osp2
    check_differential(binary, "SP2_2ARG_APPLY_IN_CARRIER", prog_sp2_ho, work)

    # Deep nesting (1500 nested F(G(...)) and Bag(Z, ...)) -> stack-safe iterative normalizer
    depth = 1500
    deep = "(Leaf)"
    for i in range(depth):
        deep = f"(F (G {deep}))" if i % 2 == 0 else f"(Bag (Z) {deep})"
    prog_deep = f"""(step one)
(space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (Z)) open)
(Box {deep})
"""
    res_d = run_tcalc(binary, prog_deep, work=work)
    assert extract_lines(res_d.stdout, "(outcome") == ["(outcome (Box (Leaf)))"], res_d.stdout
    print("[PASS] (a)+(b) combined, binder re-sorting, multi-firing & spelling preservation, differential, and deep 1500-nesting")


def test_invalid_presentations(binary: Path, work: Path) -> None:
    invalid: list[tuple[str, str, str | None]] = [
        # 1. Pattern contains cancellation outer (take, read, absent, count)
        ("1a_cancel_outer_in_take", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (F $x)) (make $x))
""", None),
        ("1b_cancel_outer_in_read", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (A)) (read (Tag (F $x))) (make (B)))
""", None),
        ("1c_cancel_outer_in_absent", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (A)) (absent (F $x)) (make (B)))
""", None),
        ("1d_cancel_outer_in_count", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (A)) (count 1 (Tag (F $x))) (make (B)))
""", None),
        # 2. Pattern contains carrier head or builtin collection (take, read, absent, count)
        ("2a_carrier_in_take", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (Bag $x $y)) (make $x))
""", None),
        ("2b_carrier_in_read", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (A)) (read (Tag (Bag $x $y))) (make (B)))
""", None),
        ("2c_carrier_in_absent", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (A)) (absent (Bag $x)) (make (B)))
""", None),
        ("2d_carrier_in_count", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)))
(transform R (take (A)) (count 0 (Tag (Bag $x))) (make (B)))
""", None),
        ("2e_builtin_bag_in_take", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (Wrap (bag $x))) (make $x))
""", None),
        ("2f_builtin_set_in_read", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (A)) (read (Wrap (set $x))) (make (B)))
""", None),
        # 3. Dynamic variable head in pattern
        ("3_dynamic_var_head", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take ($f $x)) (make (A)))
""", None),
        # 4. Top-level pattern matches open carrier unit
        ("4a_open_unit_in_take", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (Z)) (make))
""", None),
        ("4b_open_unit_in_absent", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(transform R (take (A)) (absent (Z)) (make (B)))
""", None),
        # 5. Duplicate law on same constructor
        ("5a_dup_cancel", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(normal-cancel (F (H $x)) $x)
""", None),
        ("5b_dup_carrier", """(step one) (space multiset)
(normal-carrier Bag bag flatten)
(normal-carrier Bag set flatten)
""", None),
        ("5c_dup_cancel_carrier", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier F bag flatten)
""", None),
        # 6. Non-terminating / non-smaller / malformed normal-cancel declarations
        ("6a_non_smaller_same", """(step one) (space multiset)
(normal-cancel (F $x) (F $x))
""", None),
        ("6b_non_smaller_growing", """(step one) (space multiset)
(normal-cancel (F $x) (G (F $x)))
""", None),
        ("6c_non_smaller_rename", """(step one) (space multiset)
(normal-cancel (F $x) (G $x))
""", None),
        ("6d_same_outer_inner", """(step one) (space multiset)
(normal-cancel (F (F $x)) $x)
""", None),
        ("6e_malformed_one_arg_cancel", """(step one) (space multiset)
(normal-cancel (F (G $x)))
""", None),
        # 7. An overlap is coherent exactly when both reductions leave the same head.
        ("7a_non_confluent_chain", """(step one) (space multiset)
(normal-cancel (A (B $x)) $x)
(normal-cancel (B (C $x)) $x)
""", None),
        ("7b_inconsistent_partner", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(normal-cancel (G (F $x)) $x)
(normal-cancel (H (F $x)) $x)
""", None),
        # 8. Carrier head equals cancel inner
        ("8_carrier_is_cancel_inner", """(step one) (space multiset)
(normal-cancel (A (B $x)) $x)
(normal-carrier B bag flatten)
""", None),
        # 9. Unit contains law head / cancel inner / non-ground
        ("9a_unit_contains_law_head", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (F (K))))
""", None),
        ("9b_unit_is_cancel_inner", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(normal-carrier Bag bag flatten (unit (G (K))))
""", None),
        ("9c_unit_non_ground", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z $u)))
""", None),
        # 10. Open carrier validity + store compatibility
        ("10a_open_without_flatten", """(step one) (space multiset)
(normal-carrier Bag bag (unit (Z)) open)
""", None),
        ("10b_open_with_vec", """(step one) (space multiset)
(normal-carrier Vec vec flatten (unit (Z)) open)
""", None),
        ("10c_open_bag_on_set_store", """(step one) (space set)
(normal-carrier Bag bag flatten (unit (Z)) open)
""", None),
        ("10d_open_set_on_multiset_store", """(step one) (space multiset)
(normal-carrier Set set flatten (unit (Z)) open)
""", None),
        ("10e_two_open_carriers", """(step one) (space multiset)
(normal-carrier Bag1 bag flatten open)
(normal-carrier Bag2 bag flatten open)
""", None),
        ("10f_profile_store_override_mismatch", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(A)
""", "space=set"),
        # 11. Non-ground initial atom / tell / unbound make local
        ("11a_nonground_initial", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(Atom $u)
""", None),
        ("11b_rule_with_tell", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (A $x)) (tell (= $x (K))) (make (B)))
""", None),
        ("11c_unbound_local_in_make", """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(transform R (take (A)) (make (B $fresh)))
""", None),
        # 12. Halt atom equal to / normalizing to open unit or headed by open carrier
        ("12a_halt_is_open_unit", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(halt (Z))
""", None),
        ("12b_halt_normalizes_to_open_unit", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(halt (Bag (Z) (Z)))
""", None),
        ("12c_halt_is_open_carrier", """(step one) (space multiset)
(normal-carrier Bag bag flatten (unit (Z)) open)
(halt (Bag (A) (B)))
""", None),
        # 13. binary-digits cannot be combined with normalization laws (Fix 2)
        ("13_binary_digits_conflict", """(step one) (space multiset)
(binary-digits Zero Even Odd)
(normal-cancel (Even (Odd $x)) $x)
(Even (Odd Zero))
""", None),
    ]
    for label, prog, prof in invalid:
        res = run_tcalc(binary, prog, profile=prof, expect_ok=False, work=work)
        msg = (res.stderr + res.stdout).strip()
        assert msg, f"{label}: expected an invalid-data diagnostic"
        print(f"  [PASS invalid data] {label}: {msg.splitlines()[0]}")
    print(f"[PASS] {len(invalid)} invalid normalization requests")
    # There is no conversion witness in a constructor cancellation. The
    # proof question is unanswered, even when the value itself simplifies.
    question = """(step one) (space multiset)
(normal-cancel (F (G $x)) $x)
(canonical (F (G (A))) S)
"""
    reply = run_tcalc(binary, question, work=work)
    assert not reply.stderr and reply.stdout.strip() == "(canonical unfinished (work 0))", reply
    print("[PASS] constructor cancellation without a proof remains undecided")


def test_invalid_queries(binary: Path, work: Path) -> None:
    if STANDALONE:
        return
    prog_src = (
        '(step one) (space multiset) '
        '(normal-cancel (F (G $x)) $x) '
        '(normal-carrier Bag bag flatten (unit (Z)) open) '
        '(Bag (Z) (Out (F (G (A)))))'
    )
    # Valid query succeeds and finds normalized (Out (A))
    ok_script = f'!(import! &self tcalc)\n!(tcalc:query "{prog_src}" "" (Out $y))\n'
    res_ok = subprocess.run([str(binary), "--lang", "he", "-e", ok_script], capture_output=True, text=True)
    assert res_ok.returncode == 0 and "(Out (A))" in res_ok.stdout, (res_ok.stdout, res_ok.stderr)

    # Invalid query patterns under normalization laws must be refused with Error
    for label, pat in (
        ("query_cancel_head", "(F $x)"),
        ("query_carrier_head", "(Bag $x)"),
        ("query_open_unit", "(Z)"),
        ("query_builtin_coll", "(Wrap (bag $x))"),
        ("query_var_head", "($f $x)"),
    ):
        bad_script = f'!(import! &self tcalc)\n!(tcalc:query "{prog_src}" "" {pat})\n'
        res_bad = subprocess.run([str(binary), "--lang", "he", "-e", bad_script], capture_output=True, text=True)
        combined = res_bad.stdout + res_bad.stderr
        assert "Error" in combined or "error:" in combined, (label, res_bad.returncode, combined)
    print("[PASS] tcalc:query accepts valid normalized queries and refuses all 5 forbidden query patterns")


def main() -> int:
    global STANDALONE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta or standalone tcalc_main executable")
    parser.add_argument("work", nargs="?", type=Path, default=None, help="optional working directory")
    parser.add_argument("--standalone", action="store_true", help="invoke standalone tcalc_main [PROFILE] FILE")
    args = parser.parse_args()
    STANDALONE = args.standalone
    binary = args.cetta.resolve(strict=True)
    if args.work is not None:
        args.work.mkdir(parents=True, exist_ok=True)
        work = args.work.resolve()
        test_single_cancellation(binary, work)
        test_disjoint_cancellations(binary, work)
        test_carriers(binary, work)
        test_combined_binders_and_depth(binary, work)
        test_invalid_presentations(binary, work)
        test_invalid_queries(binary, work)
    else:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            test_single_cancellation(binary, work)
            test_disjoint_cancellations(binary, work)
            test_carriers(binary, work)
            test_combined_binders_and_depth(binary, work)
            test_invalid_presentations(binary, work)
            test_invalid_queries(binary, work)
    print("ALL NORMAL CONSTRUCTION TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
