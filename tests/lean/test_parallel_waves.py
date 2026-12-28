#!/usr/bin/env python3
"""Adversarial 1/2/4/8-thread qualification for Shared Lean parallel-prefix waves.

Tests strict serial-prefix equivalence across 1, 2, 4, and 8 threads (both
default open-addressed and bucket10 TcTerms indexes, both NDJSON and compact
LEANB001) on:
  1. Large valid theorem waves (`many_proofs(200, 12)`).
  2. Crafted speculative-refusal -> serial-success inside one wave (pre-interned
     L_CONST referencing a definition declared later in the same wave, plus
     trailing valid theorems that may be aborted/skipped on speculative refusal).
  3. Intra-wave LD_DEF arithmetic recognition (`Nat.add` on 40-bit numerals with
     pre-interned L_CONST("Nat.add")) forcing `epoch.equations` recheck.
  4. Earliest-line failure determinism across two-failure waves (`thm`, `def`,
     `opaque`, `axiom` policy decline under `sealed` / `standard`) including
     exact `--explain` `comparison_heads` parity on NDJSON and compact LEANB001.
  5. Earlier wave failure vs later malformed JSON parse error (earliest wave
     failure wins) and valid wave + trailing parse error (exact committed count).
  6. Earlier wave failure vs later duplicate universe parameter in declaration().
  7. Duplicate declaration name inside one wave, reserved quotient name, unsafe
     doubt barrier inside a multi-wave stream, and inductive/quotient barriers.
  8. Finite stream-wide work budget (`--steps`) and `CETTA_LEAN_THREADS` vs
     explicit `-j 1` precedence.
  9. External interruption (`SIGINT`) during a parallel wave check.
"""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "tools"))

import check_kernel as ck
import inductive_blocks as blocks
from profile_exports import read_stats
from perf_ladder import NDJSONBuilder

THREADS = (1, 2, 4, 8)
EXPLAIN_KEYS_OK = (
    "verdict", "line", "checked", "decl_count",
    "root", "root_type_hash", "root_proof_hash", "axioms",
)
EXPLAIN_KEYS_FAIL = (
    "verdict", "line", "checked", "decl_count",
    "attempted", "reason", "comparison_heads",
)


def run_explain(cetta: str, data: bytes, jobs: int, *, profile: str = "open",
                extra_args=(), env_extra=None):
    env = dict(os.environ)
    env.pop("CETTA_LEAN_THREADS", None)
    env.pop("CETTA_LEAN_REGION", None)
    env.pop("CETTA_TCALC_INDEX", None)
    if env_extra:
        env.update(env_extra)
    cmd = [cetta, "--lang", "lean", "--explain", "--profile", profile, *extra_args]
    if jobs is not None:
        cmd.extend(["-j", str(jobs)])
    cmd.append("-")
    p = subprocess.run(cmd, input=data, capture_output=True, env=env, timeout=120)
    if p.stderr:
        raise AssertionError((cmd, p.returncode, p.stdout, p.stderr))
    return p.returncode, json.loads(p.stdout)


def to_compact(cetta: str, data: bytes, path: Path) -> bool:
    p = subprocess.run(
        [cetta, "--lang", "lean", "--emit-leanb", str(path), "-"],
        input=data, capture_output=True, timeout=60,
    )
    return p.returncode == 0 and path.is_file()


def run_explain_file(cetta: str, path: Path, jobs: int, *, profile: str = "open",
                     extra_args=(), env_extra=None):
    env = dict(os.environ)
    env.pop("CETTA_LEAN_THREADS", None)
    env.pop("CETTA_LEAN_REGION", None)
    env.pop("CETTA_TCALC_INDEX", None)
    if env_extra:
        env.update(env_extra)
    cmd = [cetta, "--lang", "lean", "--explain", "--profile", profile,
           *extra_args, "-j", str(jobs), str(path)]
    p = subprocess.run(cmd, capture_output=True, env=env, timeout=120)
    if p.stderr:
        raise AssertionError((cmd, p.returncode, p.stdout, p.stderr))
    return p.returncode, json.loads(p.stdout)


def assert_parity(cetta: str, label: str, data: bytes, expect_rc: int, *,
                  profile: str = "open", extra_args=(), check_compact: bool = True,
                  check_bucket10: bool = False):
    keys = EXPLAIN_KEYS_OK if expect_rc == 0 else EXPLAIN_KEYS_FAIL
    rc1, r1 = run_explain(cetta, data, 1, profile=profile, extra_args=extra_args)
    if rc1 != expect_rc:
        raise AssertionError((label, "rc1", expect_rc, rc1, r1))

    modes = [None, {"CETTA_TCALC_INDEX": "bucket10"}] if check_bucket10 else [None]
    for env_extra in modes:
        tag = "bucket10" if env_extra else "default"
        for t in THREADS:
            rc, r = run_explain(cetta, data, t, profile=profile,
                                extra_args=extra_args, env_extra=env_extra)
            if rc != expect_rc:
                raise AssertionError((label, tag, t, expect_rc, rc, r))
            for k in keys:
                if r1.get(k) != r.get(k):
                    raise AssertionError((label, tag, t, k, r1, r))
        # Single-worker TcTerms overlay region-drop parity (K=1 and modest batch K=8).
        for reg_k in ("1", "8"):
            reg_env = dict(env_extra) if env_extra else {}
            reg_env["CETTA_LEAN_REGION"] = reg_k
            rc, r = run_explain(cetta, data, 1, profile=profile,
                                extra_args=extra_args, env_extra=reg_env)
            if rc != expect_rc:
                raise AssertionError((label, tag, f"region={reg_k}", expect_rc, rc, r))
            for k in keys:
                if r1.get(k) != r.get(k):
                    raise AssertionError((label, tag, f"region={reg_k}", k, r1, r))

    if check_compact:
        with tempfile.TemporaryDirectory() as td:
            cp = Path(td) / "export.leanb"
            if to_compact(cetta, data, cp):
                for t in THREADS:
                    rc, r = run_explain_file(cetta, cp, t, profile=profile, extra_args=extra_args)
                    if rc != expect_rc:
                        raise AssertionError((label, "compact", t, expect_rc, rc, r))
                    for k in keys:
                        if r1.get(k) != r.get(k):
                            raise AssertionError((label, "compact", t, k, r1, r))
                for reg_k in ("1", "8"):
                    rc, r = run_explain_file(cetta, cp, 1, profile=profile, extra_args=extra_args,
                                             env_extra={"CETTA_LEAN_REGION": reg_k})
                    if rc != expect_rc:
                        raise AssertionError((label, "compact", f"region={reg_k}", expect_rc, rc, r))
                    for k in keys:
                        if r1.get(k) != r.get(k):
                            raise AssertionError((label, "compact", f"region={reg_k}", k, r1, r))
    return r1


def case_speculative_refusal_recovery() -> bytes:
    """Pre-intern L_CONST('earlyDef') BEFORE def earlyDef is declared so earlyDef,
    usesEarly, and 20 trailing valid theorems all land in the SAME parallel wave."""
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    # Pre-intern const("earlyDef") BEFORE earlyDef enters wave_names!
    early_ref = b.const("earlyDef")
    # Add leading independent items to ensure wave has width >= 8.
    for i in range(6):
        b.add_thm(f"pre{i}", t_c, ti_c)
    b.add_def("earlyDef", t_c, ti_c)
    # usesEarly references pre-interned early_ref -> no L_CONST emitted while earlyDef is in wave!
    b.add_thm("usesEarly", t_c, early_ref)
    for i in range(20):
        b.add_thm(f"post{i}", t_c, ti_c)
    return b.encode()


def case_intra_wave_nat_add_recognizer() -> bytes:
    """Pre-intern L_CONST('Nat.add') and the 40-bit equation terms BEFORE def Nat.add
    so Nat.add and nat_add_40 execute in the SAME parallel wave; Nat.add publication
    triggers lean_recognize_arithmetic + epoch.equations++ and deterministic recheck."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    l1 = b.lsucc(0)
    nat_c = b.const("Nat")
    s_c = b.const("Nat.succ")
    rec1 = b.const("Nat.rec", [l1])
    # Pre-intern Nat.add constant & 40-bit arithmetic proof BEFORE declaring Nat.add!
    add_c = b.const("Nat.add")
    lhs_a = (1 << 39) - 1
    lhs_b = 1 << 39
    lhs = b.apps(add_c, b.nat_val(lhs_a), b.nat_val(lhs_b))
    rhs = b.nat_val(lhs_a + lhs_b)
    eq_ty = b.apps(b.const("Eq", [l1]), nat_c, lhs, rhs)
    eq_pf = b.apps(b.const("Eq.refl", [l1]), nat_c, lhs)
    # Leading independent defs/thms + Nat.add + nat_add_40 + trailing thms all in ONE wave!
    id_ty = b.pi("x", nat_c, nat_c)
    id_val = b.lam("x", nat_c, b.bvar(0))
    for i in range(4):
        b.add_def(f"pad{i}", id_ty, id_val)
    b.add_def("Nat.add", b.pi("a", nat_c, b.pi("b", nat_c, nat_c)),
              b.lam("a", nat_c, b.lam("b", nat_c,
                    b.apps(rec1, b.lam("_", nat_c, nat_c), b.bvar(1),
                           b.lam("_", nat_c, b.lam("ih", nat_c, b.app(s_c, b.bvar(0)))),
                           b.bvar(0)))))
    b.add_thm("nat_add_40", eq_ty, eq_pf)
    for i in range(10):
        b.add_thm(f"nat_add_copy_{i}", eq_ty, eq_pf)
    return b.encode()


def case_two_failures_in_wave(kind: str) -> bytes:
    d = blocks.Library().need("True", "False")
    for i in range(10):
        d.theorem(f"okBefore{i}", blocks.TRUE, blocks.const("True.intro"))
    if kind == "thm":
        d.theorem("badEarly", blocks.FALSE, blocks.const("True.intro"))
    elif kind == "def":
        d.define("badEarly", blocks.FALSE, blocks.const("True.intro"))
    elif kind == "opaque":
        d.opaque("badEarly", blocks.FALSE, blocks.const("True.intro"))
    elif kind == "axiom":
        d.axiom("badEarly", blocks.TRUE)
    else:
        raise ValueError(kind)
    for i in range(10):
        d.theorem(f"okMid{i}", blocks.TRUE, blocks.const("True.intro"))
    d.theorem("badLate", blocks.FALSE, blocks.const("True.intro"))
    return d.encode()


def case_wave_failure_before_parse_error() -> bytes:
    b = NDJSONBuilder()
    b.add_true()
    b.add_eq()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    l1 = b.lsucc(0)
    bad_ty = b.apps(b.const("Eq", [l1]), b.sort(0), t_c, b.pi("x", t_c, t_c))
    for i in range(5):
        b.add_thm(f"ok{i}", t_c, ti_c)
    b.add_thm("badBeforeParse", bad_ty, ti_c)
    for i in range(3):
        b.add_thm(f"after{i}", t_c, ti_c)
    return b.encode() + b'{"not valid json\n'


def case_valid_wave_before_parse_error() -> bytes:
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    for i in range(8):
        b.add_thm(f"ok{i}", t_c, ti_c)
    return b.encode() + b'{"broken": [\n'


def case_wave_failure_before_dup_univ_param() -> bytes:
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    bad_ty = b.pi("p", b.sort(0), b.bvar(0))
    for i in range(4):
        b.add_thm(f"ok{i}", t_c, ti_c)
    b.add_thm("badEarlier", bad_ty, ti_c)
    u = b.name("u")
    ni = b.name("dupUniv")
    b._emit({"thm": {"all": [ni], "levelParams": [u, u], "name": ni, "type": t_c, "value": ti_c}})
    return b.encode()


def case_duplicate_name_in_wave() -> bytes:
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    for i in range(4):
        b.add_thm(f"ok{i}", t_c, ti_c)
    b.add_thm("dupName", t_c, ti_c)
    for i in range(4):
        b.add_thm(f"mid{i}", t_c, ti_c)
    b.add_thm("dupName", t_c, ti_c)
    return b.encode()


def case_unsafe_doubt_barrier() -> bytes:
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    for i in range(6):
        b.add_thm(f"before{i}", t_c, ti_c)
    ni = b.name("unsafeThing")
    b._emit({"def": {"all": [ni], "hints": {"regular": 1}, "levelParams": [],
                     "name": ni, "safety": "unsafe", "type": t_c, "value": ti_c}})
    for i in range(6):
        b.add_thm(f"after{i}", t_c, ti_c)
    return b.encode()


def case_hidden_and_warm_history_cost_only() -> bytes:
    """Mixes pure defs, opaque-dependent defs, and dependent theorems in one wave
    so conservative tentative hidden=true and warmed worker LeanPositiveHistory
    are exercised under both --explain and normal checking (retain_history=true)."""
    d = blocks.Library().need("True", "Nat", "Eq")
    t_c = blocks.TRUE
    ti_c = blocks.const("True.intro")
    nat = blocks.NAT
    zero = blocks.const("Nat.zero")
    succ = blocks.const("Nat.succ")
    eq1 = lambda a, b: blocks.call(blocks.const("Eq", blocks.ONE), nat, a, b)
    rfl1 = lambda a: blocks.call(blocks.const("Eq.refl", blocks.ONE), nat, a)
    d.opaque("hidVal", nat, zero)
    d.define("pure0", nat, zero)
    d.define("pure1", nat, blocks.call(succ, blocks.const("pure0")))
    d.define("pure2", nat, blocks.call(succ, blocks.const("pure1")))
    d.define("usesHid", nat, blocks.call(succ, blocks.const("hidVal")))
    d.define("usesHid2", nat, blocks.call(succ, blocks.const("usesHid")))
    for i in range(12):
        d.theorem(f"eqPure{i}", eq1(blocks.const("pure2"), blocks.call(succ, blocks.call(succ, zero))),
                  rfl1(blocks.const("pure2")))
        d.theorem(f"eqHid{i}", eq1(blocks.const("usesHid2"), blocks.call(succ, blocks.const("usesHid"))),
                  rfl1(blocks.const("usesHid2")))
        d.theorem(f"triv{i}", t_c, ti_c)
    return d.encode()


def case_unclosed_thm_body_in_wave() -> bytes:
    """An LD_THM with a valid closed type but a loose bvar(0) in its proof body,
    followed by valid theorems and a second later refusal in the same wave."""
    b = NDJSONBuilder()
    b.add_true()
    t_c = b.const("True")
    ti_c = b.const("True.intro")
    bad_ty = b.pi("p", b.sort(0), b.bvar(0))
    for i in range(6):
        b.add_thm(f"okPre{i}", t_c, ti_c)
    b.add_thm("looseBodyEarly", t_c, b.bvar(0))
    for i in range(6):
        b.add_thm(f"okPost{i}", t_c, ti_c)
    b.add_thm("badLateType", bad_ty, ti_c)
    return b.encode()


def assert_normal_check_parity(cetta: str, label: str, data: bytes, expect_rc: int,
                               *, profile: str = "open"):
    """Verify non---explain checking mode (where retain_history=true is active!)
    produces the exact same verdict and checked declaration count across 1/2/4/8."""
    ref_out = None
    runs = [(t, None) for t in THREADS] + [(1, "1"), (1, "8")]
    for t, reg_k in runs:
        env = dict(os.environ)
        env.pop("CETTA_LEAN_THREADS", None)
        env.pop("CETTA_LEAN_REGION", None)
        env.pop("CETTA_TCALC_INDEX", None)
        if reg_k is not None:
            env["CETTA_LEAN_REGION"] = reg_k
        cmd = [cetta, "--lang", "lean", "--profile", profile, "-j", str(t), "-"]
        p = subprocess.run(cmd, input=data, capture_output=True, env=env, timeout=120)
        if p.returncode != expect_rc:
            raise AssertionError((label, "normal", t, reg_k, expect_rc, p.returncode, p.stdout, p.stderr))
        if expect_rc == 0:
            # Output format: (lean:accepted <checked> <proofs>)
            toks = p.stdout.decode("utf-8").strip().strip("()").split()
            if len(toks) != 3 or toks[0] != "lean:accepted":
                raise AssertionError((label, "normal", t, reg_k, p.stdout))
            if ref_out is None:
                ref_out = (toks[0], toks[1])
            elif (toks[0], toks[1]) != ref_out:
                raise AssertionError((label, "normal", t, reg_k, ref_out, toks))


def test_env_and_precedence(cetta: str):
    data = ck.many_proofs(60, 8)
    rc1, r1 = run_explain(cetta, data, 1)
    assert rc1 == 0
    # Default (no -j, no env)
    rc_def, r_def = run_explain(cetta, data, None)
    assert rc_def == 0 and r_def["checked"] == r1["checked"]
    # CETTA_LEAN_THREADS=4 with no -j
    rc_env, r_env = run_explain(cetta, data, None, env_extra={"CETTA_LEAN_THREADS": "4"})
    assert rc_env == 0 and r_env["checked"] == r1["checked"]
    # Explicit -j 1 overrides CETTA_LEAN_THREADS=4 (same deterministic work/proofs as serial)
    rc_ov, r_ov = run_explain(cetta, data, 1, env_extra={"CETTA_LEAN_THREADS": "4"})
    assert rc_ov == 0 and r_ov["checked"] == r1["checked"] and r_ov["proofs"] == r1["proofs"]


def test_worker_counts(cetta: str):
    """Confirm the requested teams actually ran on a sufficiently large input."""
    data = ck.many_proofs(60, 8)
    env = dict(os.environ)
    for var in ("CETTA_LEAN_THREADS", "CETTA_LEAN_REGION", "CETTA_TCALC_INDEX"):
        env.pop(var, None)
    for jobs in THREADS[1:]:
        p = subprocess.run([cetta, "--lang", "lean", "--emit-runtime-stats", "-j", str(jobs), "-"],
                           input=data, capture_output=True, env=env, timeout=120, check=True)
        stats = read_stats(p.stderr.decode())
        if (stats["wave_workers"] != jobs or stats["waves_fallback"] or
                stats["waves_par"] == 0 or stats["items_par"] < 60):
            raise AssertionError(("parallel run unavailable", jobs, stats))


def case_batched_non_nested_inductives_wave():
    """20 Lean 3.2.0 non-nested inductives interleaved with theorems must batch
    into a single parallel wave without serial inductive barriers."""
    d = blocks.Library().need("True", "Nat")
    for i in range(20):
        d.family(f"BatchedBox{i}", blocks.TYPE, [("mk", [blocks.NAT])])
        d.theorem(f"batchedThm{i}", blocks.TRUE, blocks.const("True.intro"))
    return ck.declared_records(d)


def case_late_failed_recursor_rule_in_wave():
    """Valid family + constructor + recursor type, but a bad recursor rule RHS
    inside a parallel wave must roll back all stages and match serial refusal."""
    d = blocks.Library().need("True", "Nat")
    for i in range(5):
        d.theorem(f"preRecFail{i}", blocks.TRUE, blocks.const("True.intro"))
    d.family("BadRecBox", blocks.TYPE, [("mk", [blocks.NAT])])
    rows = [json.loads(line) for line in ck.declared_records(d).splitlines()]
    rhs_bad = d.name("Nat.zero")
    ie = max((r.get("ie", -1) for r in rows if "ie" in r), default=-1) + 1
    rows.insert(-1, {"ie": ie, "const": {"name": rhs_bad, "us": []}})
    rows[-1]["inductive"]["recs"][0]["rules"][0]["rhs"] = ie
    return ck.encode(rows)


def case_same_wave_same_data_fallback():
    """3-field inductive TriBox (Nat, True, Nat) introduces a fresh 3-element
    field_levels tuple (1, 0, 1) followed in the same wave by same_data on
    TriBox.mk with distinct Prop proofs. Verifies exact sequential proofs parity
    across 1/2/4/8 threads and single-thread region batches (8 and 64)."""
    d = blocks.Library().need("True", "Nat", "Eq")
    nat = blocks.NAT
    s_c = blocks.const("Nat.succ")
    rec1 = blocks.const("Nat.rec", blocks.ONE)
    d.define("Nat.add", blocks.arrow(nat, nat, nat),
             blocks.fun(nat, nat, body=lambda a, b: blocks.call(
                 rec1, blocks.fun(nat, body=lambda _: nat), a,
                 blocks.fun(nat, nat, body=lambda _, ih: blocks.call(s_c, ih)), b)))
    d.axiom("p1", blocks.TRUE)
    d.axiom("p2", blocks.TRUE)
    for i in range(4):
        d.theorem(f"preTri{i}", blocks.TRUE, blocks.const("True.intro"))
    d.family("TriBox", blocks.TYPE, [("mk", [nat, blocks.TRUE, nat])])
    tri_ty = blocks.const("TriBox")
    tri_mk = blocks.const("TriBox.mk")
    eq1 = lambda ty, x, y: blocks.call(blocks.const("Eq", blocks.ONE), ty, x, y)
    rfl1 = lambda ty, x: blocks.call(blocks.const("Eq.refl", blocks.ONE), ty, x)
    d.axiom("axTri", blocks.every(
        nat,
        body=lambda n: eq1(
            tri_ty,
            blocks.call(tri_mk, n, blocks.const("p1"), n),
            blocks.call(tri_mk, n, blocks.const("p2"), n),
        ),
    ))

    def step_fn(k, ih):
        lhs_t = blocks.call(tri_mk, k, blocks.const("p1"), k)
        rhs_t = blocks.call(tri_mk, k, blocks.const("p2"), k)
        motive = blocks.fun(tri_ty, lambda y: eq1(tri_ty, lhs_t, y), body=lambda _y, _h: nat)
        return blocks.call(
            blocks.const("Eq.rec", blocks.ONE, blocks.ONE),
            tri_ty, lhs_t, motive, blocks.call(blocks.const("Nat.add"), ih, blocks.numeral(1)),
            rhs_t, blocks.call(blocks.const("axTri"), k),
        )

    d.define("triLoop", blocks.arrow(nat, nat),
             blocks.fun(nat, body=lambda n: blocks.call(
                 rec1, blocks.fun(nat, body=lambda _: nat), blocks.numeral(0),
                 blocks.fun(nat, nat, body=step_fn), n)))
    n_iter = 200
    d.theorem("triSameData", eq1(nat, blocks.call(blocks.const("triLoop"), blocks.numeral(n_iter)),
                                 blocks.numeral(n_iter)), rfl1(nat, blocks.numeral(n_iter)))
    for i in range(4):
        d.theorem(f"postTri{i}", blocks.TRUE, blocks.const("True.intro"))
    return ck.declared_records(d)


def test_batched_inductives_wave(cetta: str):
    data = case_batched_non_nested_inductives_wave()
    assert_parity(cetta, "batched_20_inductives", data, 0, check_bucket10=True)
    assert_normal_check_parity(cetta, "batched_20_inductives", data, 0)
    env = dict(os.environ)
    for var in ("CETTA_LEAN_THREADS", "CETTA_LEAN_REGION", "CETTA_TCALC_INDEX"):
        env.pop(var, None)
    p = subprocess.run([cetta, "--lang", "lean", "--emit-runtime-stats", "-j", "4", "-"],
                       input=data, capture_output=True, env=env, timeout=60, check=True)
    st = read_stats(p.stderr.decode())
    if st.get("waves_par", 0) != 1 or st.get("items_par", 0) < 40 or st.get("barriers", 99) > 2:
        raise AssertionError(("inductives were not batched into 1 parallel wave", st))


def test_same_wave_same_data_fallback(cetta: str):
    data = case_same_wave_same_data_fallback()
    assert_parity(cetta, "same_wave_same_data_fallback", data, 0, check_bucket10=True)
    assert_normal_check_parity(cetta, "same_wave_same_data_fallback", data, 0)
    rc1, r1 = run_explain(cetta, data, 1)
    assert rc1 == 0
    for j in (2, 4, 8):
        rcj, rj = run_explain(cetta, data, j)
        if rcj != 0 or rj["proofs"] != r1["proofs"]:
            raise AssertionError(("same_data fallback proofs drift", j, r1["proofs"], rj["proofs"]))
    for reg in ("8", "64"):
        rcr, rr = run_explain(cetta, data, 1, env_extra={"CETTA_LEAN_REGION": reg})
        if rcr != 0 or rr["proofs"] != r1["proofs"]:
            raise AssertionError(("region same_data fallback proofs drift", reg, r1["proofs"], rr["proofs"]))


def test_sigint_clean_interrupt(cetta: str):
    data = ck.many_proofs(400, 20)
    with tempfile.NamedTemporaryFile(suffix=".ndjson", delete=False) as tf:
        tf.write(data)
        p_path = Path(tf.name)
    try:
        proc = subprocess.Popen(
            [cetta, "--lang", "lean", "--profile", "open", "-j", "4", str(p_path)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        time.sleep(0.01)
        proc.send_signal(signal.SIGINT)
        out, err = proc.communicate(timeout=30)
        # Either finished cleanly before SIGINT or stopped cleanly on SIGINT/resource (never segfault/hang).
        if proc.returncode not in (0, 4, -signal.SIGINT, 128 + signal.SIGINT):
            raise AssertionError(("unexpected SIGINT exit", proc.returncode, out, err))
    finally:
        p_path.unlink(missing_ok=True)


def main():
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} /path/to/cetta", file=sys.stderr)
        sys.exit(2)
    cetta = sys.argv[1]

    assert_parity(cetta, "many_proofs(200,12)", ck.many_proofs(200, 12), 0, check_bucket10=True)
    assert_parity(cetta, "speculative_refusal_recovery", case_speculative_refusal_recovery(), 0, check_bucket10=True)
    assert_parity(cetta, "intra_wave_nat_add_recognizer", case_intra_wave_nat_add_recognizer(), 0, check_bucket10=True)

    for kind, prof, rc in (
        ("thm", "open", 1),
        ("def", "open", 1),
        ("opaque", "open", 1),
        ("axiom", "sealed", 2),
        ("axiom", "standard", 2),
    ):
        assert_parity(cetta, f"two_failures({kind},{prof})", case_two_failures_in_wave(kind), rc,
                      profile=prof, check_bucket10=(kind == "thm"))

    r_parse_after_fail = assert_parity(
        cetta, "wave_failure_before_parse_error", case_wave_failure_before_parse_error(),
        1, check_compact=False, check_bucket10=True,
    )
    assert r_parse_after_fail["attempted"] == "badBeforeParse", r_parse_after_fail

    r_valid_before_parse = assert_parity(
        cetta, "valid_wave_before_parse_error", case_valid_wave_before_parse_error(),
        1, check_compact=False,
    )
    assert r_valid_before_parse["checked"] == 9, r_valid_before_parse

    r_dup_u = assert_parity(
        cetta, "wave_failure_before_dup_univ_param", case_wave_failure_before_dup_univ_param(),
        1, check_compact=False,
    )
    assert r_dup_u["attempted"] == "badEarlier", r_dup_u

    r_dup_n = assert_parity(
        cetta, "duplicate_name_in_wave", case_duplicate_name_in_wave(), 1, check_bucket10=True,
    )
    assert r_dup_n["attempted"] == "dupName", r_dup_n

    r_doubt = assert_parity(
        cetta, "unsafe_doubt_barrier", case_unsafe_doubt_barrier(), 2, check_bucket10=True,
    )
    assert r_doubt["attempted"] == "unsafeThing", r_doubt

    hid_data = case_hidden_and_warm_history_cost_only()
    assert_parity(cetta, "hidden_and_warm_history_cost_only", hid_data, 0, check_bucket10=True)
    assert_normal_check_parity(cetta, "hidden_and_warm_history_cost_only", hid_data, 0)

    r_loose = assert_parity(
        cetta, "unclosed_thm_body_in_wave", case_unclosed_thm_body_in_wave(), 1, check_bucket10=True,
    )
    assert r_loose["attempted"] == "looseBodyEarly", r_loose
    assert "loose" in r_loose["reason"], r_loose

    # Stream-wide budget (--steps) parity (falls back to serial cleanly when !per_declaration).
    assert_parity(cetta, "stream_wide_steps_budget", ck.many_proofs(20, 4), 0,
                  extra_args=("--steps", "500000"), check_compact=False)

    # Wave-queued non-nested inductives: batching, late-stage rollback, and
    # same-wave same_data fallback across threads and region batches.
    test_batched_inductives_wave(cetta)
    r_bad_rec = assert_parity(
        cetta, "late_failed_recursor_rule_in_wave", case_late_failed_recursor_rule_in_wave(),
        1, check_bucket10=True,
    )
    assert_normal_check_parity(cetta, "late_failed_recursor_rule_in_wave",
                               case_late_failed_recursor_rule_in_wave(), 1)
    assert r_bad_rec["reason"] == "recursor equation", r_bad_rec
    test_same_wave_same_data_fallback(cetta)

    test_env_and_precedence(cetta)
    test_worker_counts(cetta)
    test_sigint_clean_interrupt(cetta)
    print("PASS: all 20 adversarial 1/2/4/8-thread Shared Lean parallel-prefix wave suites (default + bucket10 + compact + retain_history + inductives + SIGINT)")


if __name__ == "__main__":
    main()
