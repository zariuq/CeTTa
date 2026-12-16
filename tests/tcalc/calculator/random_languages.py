#!/usr/bin/env python3
"""Random GSLT language generator, planted-fault calibration, and differential fuzzer.

Generates rich random GSLT languages across the full feature matrix:
  - 2..4 base sorts plus optional parameterized sort former BoxP(X)
  - 4..10 constructors: constants, ordinary (1/2-ary), 1- and 2-binders,
    polymorphic MkP[X]/UnP[X]/ChkC[X], and 1..3 collection constructors
    (HashBag, HashSet, Vec — bare, unmarked, wrapped, flatten, unit),
    including Base() -> Ext() theory extensions
  - 0..3 equations (constant aliases, commutativity, binder exchange,
    conditional equations, collection equations)
  - 2..6 rewrites with every premise kind (step, path, fresh, forAll, judgment)
    and explicit congruences
  - Judgments and Inferences (relational and functional modes with
    `fresh ... with ...`)

Every language is checked against the independent reference calculator plus all
9 calculator-free laws (including big-term stress: 13/57-element collections and
depth-50 nesting) and short-proof fairness (MISSED@200k). Any disagreement is
automatically delta-shrunk.

Usage:
  python3 tests/tcalc/calculator/random_languages.py --mode fuzz --count 400 --seed 2030 --jobs 4
  python3 tests/tcalc/calculator/random_languages.py --mode calibrate --count 100 --seed 20261216 --jobs 4
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
import re
import shutil
import sys
import tempfile
import time

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.compare import DiffReport, compare_language, set_cetta
from calculator.printer import print_module, term_to_tcalc
from calculator.calculator import infer_sort, norm_term
from calculator.language import (
    BV,
    BinderParam,
    CollKind,
    CollParam,
    CollSort,
    CollTerm,
    Con,
    CongSpec,
    CtorSpec,
    EqSpec,
    ForAllPrem,
    FreshPrem,
    FreshWithPrem,
    InferSpec,
    JudgDecl,
    JudgPrem,
    Lam,
    LangSpec,
    PBV,
    PCollLit,
    PCon,
    PHoasApp,
    PLam,
    PSubst,
    PVar,
    PathPrem,
    PlainParam,
    RwSpec,
    Sort,
    SortApp,
    SortVar,
    StepPrem,
    Term,
)


# =============================================================================
# 1. RANDOM LANGUAGE GENERATOR
# =============================================================================

def gen_random_lang_p2(
    rng: random.Random,
    idx: int,
    *,
    allow_multi_coll: bool = True,
    allow_bag_set_judg: bool = True,
) -> tuple[LangSpec, list[tuple[Sort, Term]], list[tuple[str, tuple[Term, ...]]]]:
    n_sorts = rng.randint(2, 3)  # keep ctor budget rich for structural ctors!
    if rng.random() < 0.25:
        n_sorts = 4
    sorts = tuple(f"S{i}" for i in range(n_sorts))
    s0, s1 = sorts[0], sorts[1]

    # Constants: 2-3 on S0, 2 on S1, 1 on S2/S3 (at most 6 constants -> plenty of room up to 10 ctors!)
    ctors: list[CtorSpec] = []
    consts: dict[str, list[str]] = {s: [] for s in sorts}
    for si, s in enumerate(sorts):
        k = rng.randint(2, 3) if si == 0 else (2 if si == 1 else 1)
        for j in range(k):
            cn = f"K{si}_{j}"
            ctors.append(CtorSpec(cn, (), s, owner_stage=0))
            consts[s].append(cn)

    # Always include U0 (unary) and P0 (binary) on S0 so rules always have clean targets!
    u_src = rng.choice([s0, s1])
    c_u0 = CtorSpec("U0", (PlainParam("x", u_src),), s0, owner_stage=0)
    b_s1 = rng.choice([s0, s1])
    c_p0 = CtorSpec("P0", (PlainParam("x", s0), PlainParam("y", b_s1)), s0, owner_stage=0)
    ctors.extend([c_u0, c_p0])

    # Choose feature profile for this language (ensuring broad uniform coverage of ALL combinations!)
    has_poly = rng.random() < 0.30
    has_judg = rng.random() < 0.45
    has_fresh_with = has_judg and (rng.random() < 0.45)
    binder_kind = rng.choice(["lam1", "lam2", "lam1_nu", "none"])
    coll_kind: CollKind = rng.choice(["bag", "set", "vec"])
    has_coll = rng.random() < 0.85
    has_extension = False

    param_sorts: list[tuple[str, int]] = []
    judgments: list[JudgDecl] = []
    inferences: list[InferSpec] = []
    equations: list[EqSpec] = []
    rewrites: list[RwSpec] = []
    congs: list[CongSpec] = []

    lam1_ctor: CtorSpec | None = None
    lam2_ctor: CtorSpec | None = None
    coll_ctors: list[CtorSpec] = []

    # Optional SortParam polymorphic constructors (MkP[X], UnP[X])
    if has_poly and len(ctors) <= 8:
        param_sorts.append(("BoxP", 1))
        ctors.append(CtorSpec("MkP", (PlainParam("x", SortVar("X")),), SortApp("BoxP", (SortVar("X"),)), type_params=("X",)))
        ctors.append(CtorSpec("UnP", (PlainParam("b", SortApp("BoxP", (SortVar("X"),))),), SortVar("X"), type_params=("X",)))
    else:
        has_poly = False

    # Optional 1-binder or 2-binder
    if has_fresh_with and len(ctors) <= 9:
        # Binder suitable for HOAS `fresh x:S0 with ... in { ... }`!
        lam1_ctor = CtorSpec("HLam", (PlainParam("t", s1), BinderParam("body", (s0,), s0)), s0)
        ctors.append(lam1_ctor)
    elif binder_kind in ("lam1", "lam1_nu") and len(ctors) <= 9:
        b_arg = s0 if binder_kind == "lam1" else s1
        lam1_ctor = CtorSpec("L1", (BinderParam("b", (b_arg,), s0),), s0)
        ctors.append(lam1_ctor)
        if binder_kind == "lam1" and len(ctors) <= 9:
            ctors.append(CtorSpec("Ap1", (PlainParam("f", s0), PlainParam("a", s0)), s0))
    elif binder_kind == "lam2" and len(ctors) <= 8:
        lam2_ctor = CtorSpec("L2", (BinderParam("f", (s0, s0), s0),), s0)
        ctors.extend([lam2_ctor, CtorSpec("Ap2", (PlainParam("g", s0), PlainParam("x", s0), PlainParam("y", s0)), s0)])

    # Optional 1..3 collection constructors (HashBag, HashSet, Vec — including multi-collection & extensions!)
    if has_coll and len(ctors) <= 9:
        multi_n = rng.choice([1, 1, 1, 2, 3]) if allow_multi_coll else 1
        multi_n = min(multi_n, max(1, 10 - len(ctors)))
        style0 = rng.choice(["wrapped", "default", "bare", "bare_flat", "bare_flat_unit", "default_flat_unit"])
        same_sort = ("flat" in style0) or (rng.random() < 0.70)
        elem_s = s0 if same_sort else s1
        bmode0 = "wrapped" if style0 == "wrapped" else ("bare" if "bare" in style0 else "default")
        bflat0 = ("flat" in style0) and same_sort
        bunit0 = consts[s0][0] if ("unit" in style0 and same_sort) else None
        c0 = CtorSpec("C0", (CollParam("xs", coll_kind, elem_s),), s0, coll_mode=bmode0, flatten=bflat0, unit=bunit0, owner_stage=0)
        ctors.append(c0); coll_ctors.append(c0)

        if multi_n >= 2 and len(ctors) <= 9:
            # Mix marked/unmarked/wrapped & optionally place 2nd/3rd collection ctor in Ext()!
            use_ext = rng.random() < 0.40
            if use_ext:
                has_extension = True
            for mi in range(1, multi_n):
                if len(ctors) >= 10:
                    break
                mmode = rng.choice(["bare", "default", "wrapped"])
                mstage = 1 if (use_ext and mi == multi_n - 1) else 0
                mres = rng.choice([s0, s1])
                # Avoid forcing an unmarked flatten/unit C0 into wrapped algebra (intentionally refused by compiler)
                if mmode in ("bare", "default") and mres == s0 and bmode0 == "default" and (bflat0 or bunit0 is not None):
                    mmode = "wrapped"
                cm = CtorSpec(f"C{mi}", (CollParam("xs", coll_kind, elem_s),), mres, coll_mode=mmode, owner_stage=mstage)
                ctors.append(cm); coll_ctors.append(cm)

    cmap = {c.name: c for c in ctors}
    unit_names = {c.unit for c in coll_ctors if c.unit is not None}
    s0_ks = consts[s0]
    s0_non_unit = [k for k in s0_ks if k not in unit_names]
    src_k = s0_ks[-1]
    dst_k = s0_ks[0] if src_k != s0_ks[0] else s0_ks[-1]

    # --- Equations (0..2, size-preserving) ---
    n_eqs = rng.randint(0, 2)
    eq_used_const = False
    if n_eqs >= 1 and len(s0_non_unit) >= 2 and rng.random() < 0.65:
        equations.append(EqSpec("EqConst", (), (), PCon(s0_non_unit[0], ()), PCon(s0_non_unit[1], ())))
        eq_used_const = True
    if len(equations) < n_eqs and b_s1 == s0 and rng.random() < 0.55:
        equations.append(EqSpec("EqComm", (("x", s0), ("y", s0)), (),
                                PCon("P0", (PVar("x"), PVar("y"))), PCon("P0", (PVar("y"), PVar("x")))))
    if len(equations) < n_eqs and lam1_ctor is not None and lam1_ctor.name == "L1" and rng.random() < 0.50:
        equations.append(EqSpec("EqExch", (("P", s0),), (),
                                PCon("L1", (PLam("x0", PCon("L1", (PLam("x1", PVar("P")),))),)),
                                PCon("L1", (PLam("x1", PCon("L1", (PLam("x0", PVar("P")),))),))))

    # --- Judgments & Inferences ---
    judg_queries: list[tuple[str, tuple[Term, ...]]] = []
    if has_judg:
        if has_fresh_with and "HLam" in cmap:
            # Functional typing judgment with `fresh x:S0 with hty(x, a) in { hty(?body[x], b) }`!
            judgments.append(JudgDecl("hty", (s0,), (s1,)))
            inferences.append(InferSpec("HTyK0", (), (), "hty", (PCon(s0_ks[0], ()), PCon(consts[s1][0], ()))))
            inferences.append(InferSpec(
                "HTyLam",
                (("body", (s0, s0)), ("a", s1), ("b", s1)),
                (FreshWithPrem("x", s0, (JudgPrem("hty", (PVar("x"), PVar("a"))),), (JudgPrem("hty", (PHoasApp("body", "x"), PVar("b"))),)),),
                "hty",
                (PCon("HLam", (PVar("a"), PLam("x", PHoasApp("body", "x")))), PVar("b")),
            ))
            judg_queries.append(("hty", (Con(s0_ks[0], ()), Con(consts[s1][0], ()))))
            judg_queries.append(("hty", (Con("HLam", (Con(consts[s1][0], ()), Lam(BV(0)))), Con(consts[s1][0], ()))))
            judg_queries.append(("hty", (Con("HLam", (Con(consts[s1][1], ()), Lam(BV(0)))), Con(consts[s1][1], ()))))
            judg_queries.append(("hty", (Con("HLam", (Con(consts[s1][0], ()), Lam(BV(0)))), Con(consts[s1][1], ()))))  # neg!
            rewrites.append(RwSpec("RwByHTy", (("x", s0), ("t", s1)), (JudgPrem("hty", (PVar("x"), PVar("t"))),),
                                   PCon("P0", (PVar("x"), PCon(consts[b_s1][0], ()))), PCon(dst_k, ())))
        else:
            # Simple inductive relation `ok(S0)` (and optionally collection-judgment if allow_bag_set_judg)
            judgments.append(JudgDecl("ok", (s0,)))
            inferences.append(InferSpec("OkBase", (), (), "ok", (PCon(s0_ks[0], ()),)))
            if u_src == s0:
                inferences.append(InferSpec("OkU", (("x", s0),), (JudgPrem("ok", (PVar("x"),)),), "ok", (PCon("U0", (PVar("x"),)),)))
            judg_queries.append(("ok", (Con(s0_ks[0], ()),)))
            judg_queries.append(("ok", (Con(s0_ks[-1], ()),)))
            if u_src == s0:
                judg_queries.append(("ok", (Con("U0", (Con(s0_ks[0], ()),)),)))
                judg_queries.append(("ok", (Con("U0", (Con(s0_ks[-1], ()),)),)))
            if coll_ctors and coll_ctors[0].coll_elem_sort == s0 and (allow_bag_set_judg or coll_kind == "vec"):
                c0 = coll_ctors[0]
                if coll_kind in ("bag", "set") and rng.random() < 0.30 and len(s0_non_unit) >= 2:
                    # Standalone judgment directly on a HashBag/HashSet carrier (tests Bug #3 fix!)
                    k_a, k_b = s0_non_unit[0], s0_non_unit[1]
                    judgments.append(JudgDecl("okC", (s0,)))
                    inferences.append(InferSpec("OkC0", (), (), "okC", (PCon(c0.name, (PCollLit(coll_kind, (PCon(k_a, ()), PCon(k_b, ()))),)),)))
                    judg_queries.append(("okC", (Con(c0.name, (CollTerm(coll_kind, s0, (Con(k_b, ()), Con(k_a, ()))),)),)))
                    if coll_kind == "set":
                        judg_queries.append(("okC", (Con(c0.name, (CollTerm("set", s0, (Con(k_b, ()), Con(k_a, ()), Con(k_a, ()))),)),)))
                # Exercise forAll(xs, x, ok(x)) in a rewrite!
                if c0.coll_mode == "wrapped":
                    rewrites.append(RwSpec(
                        "RwForAll", (("xs", CollSort(coll_kind, s0)),),
                        (ForAllPrem("xs", "x", JudgPrem("ok", (PVar("x"),))),),
                        PCon(c0.name, (PCollLit(coll_kind, (), "xs"),)), PCon(dst_k, ()),
                    ))
                else:
                    rewrites.append(RwSpec(
                        "RwForAll", (("xs", CollSort(coll_kind, s0)),),
                        (ForAllPrem("xs", "x", JudgPrem("ok", (PVar("x"),))),),
                        PCon("U0", (PCon(c0.name, (PCollLit(coll_kind, (), "xs"),)),)) if u_src == s0 else PCon("P0", (PCon(c0.name, (PCollLit(coll_kind, (), "xs"),)), PCon(consts[b_s1][0], ()))),
                        PCon(dst_k, ()),
                    ))
            else:
                rewrites.append(RwSpec("RwByOk", (("x", s0),), (JudgPrem("ok", (PVar("x"),)),),
                                       PCon("P0", (PVar("x"), PCon(consts[b_s1][0], ()))), PCon(dst_k, ())))

    # Optional conditional equation (~20% of languages, hunts fairness/MISSED & conditional-eq bugs!)
    if len(equations) < 2 and u_src == s0 and rng.random() < 0.20:
        if any(j.pred == "ok" for j in judgments) and rng.random() < 0.60:
            equations.append(EqSpec(
                "EqCondJudg", (("x", s0),), (JudgPrem("ok", (PVar("x"),)),),
                PCon("U0", (PVar("x"),)), PCon(dst_k, ()),
            ))
        elif src_k != dst_k:
            equations.append(EqSpec(
                "EqCondStep", (("x", s0),), (StepPrem(PVar("x"), PCon(dst_k, ())),),
                PCon("U0", (PVar("x"),)), PCon(dst_k, ()),
            ))

    # --- Core Rewrites (2..6) ---
    if src_k != dst_k:
        rewrites.append(RwSpec("RwConst", (), (), PCon(src_k, ()), PCon(dst_k, ())))
    if len(consts[s1]) >= 2 and u_src == s1:
        rewrites.append(RwSpec("RwConstS1", (), (), PCon(consts[s1][-1], ()), PCon(consts[s1][0], ())))

    # Premised rewrite (step / path / fresh / plain proj)
    prem_kind = rng.choice(["step", "path", "fresh", "proj"])
    if prem_kind == "step" and src_k != dst_k:
        p_lhs = PCon(s0_non_unit[0], ()) if eq_used_const else PCon(src_k, ())
        rewrites.append(RwSpec("RwCondStep", (("x", u_src),), (StepPrem(p_lhs, PCon(dst_k, ())),),
                               PCon("U0", (PVar("x"),)), PCon(dst_k, ())))
    elif prem_kind == "path" and len(s0_ks) >= 2 and not any(r.name.startswith("RwBy") for r in rewrites):
        rewrites.append(RwSpec("RwCondPath", (("x", s0),), (PathPrem(PVar("x"), PCon(s0_ks[0], ())),),
                               PCon("P0", (PVar("x"), PCon(consts[b_s1][0], ()))), PCon(s0_ks[-1], ())))
    elif prem_kind == "fresh" and lam1_ctor is not None and lam1_ctor.name == "L1" and b_s1 == s0 and lam1_ctor.params[0].binder_sorts[0] == s0:
        rewrites.append(RwSpec("RwFresh", (("x", s0), ("y", s0)), (FreshPrem("x", PVar("y")),),
                               PCon("P0", (PVar("x"), PVar("y"))), PCon(s0_ks[0], ())))
    elif not any(r.name.startswith("RwBy") for r in rewrites):
        rewrites.append(RwSpec("RwProj", (("x", s0), ("y", b_s1)), (),
                               PCon("P0", (PVar("x"), PVar("y"))), PVar("x")))

    # Polymorphic BetaP[X]
    if has_poly:
        rewrites.append(RwSpec("RwPolyBeta", (("x", SortVar("X")),), (),
                               PCon("UnP", (PCon("MkP", (PVar("x"),)),)), PVar("x"), type_params=("X",)))

    # 1-binder or 2-binder Beta
    if "Ap1" in cmap:
        rewrites.append(RwSpec("RwBeta1", (("a", s0),), (),
                               PCon("Ap1", (PCon("L1", (PLam(None, PVar("body")),)), PVar("a"))),
                               PSubst(PVar("body"), PVar("a"))))
    elif "Ap2" in cmap:
        rewrites.append(RwSpec("RwBeta2", (("a", s0), ("b", s0)), (),
                               PCon("Ap2", (PCon("L2", (PVar("f"),)), PVar("a"), PVar("b"))),
                               PSubst(PSubst(PVar("f"), PVar("a"), True), PVar("b"), True)))

    # Collection rewrite (at stage 0 so extension tests static Law 3!)
    if coll_ctors:
        c0 = coll_ctors[0]
        ces = c0.coll_elem_sort
        assert ces is not None and isinstance(ces, str)
        eks = [k for k in consts[ces] if k != c0.unit] or consts[ces]
        e_in, e_out = eks[-1], consts[ces][0]
        if c0.coll_mode == "wrapped" and len(coll_ctors) == 1:
            rewrites.append(RwSpec("RwWrapColl", (("r", CollSort(coll_kind, ces)),), (),
                                   PCon(c0.name, (PCollLit(coll_kind, (PCon(e_in, ()),), "r"),)),
                                   PCon(c0.name, (PCollLit(coll_kind, (PCon(e_out, ()),), "r"),)), decl_stage=0))
        else:
            if (
                coll_kind == "set"
                and (c0.flatten or c0.unit is not None)
                and eq_used_const
                and len(s0_non_unit) >= 2
                and ces == s0
                and rng.random() < 0.50
            ):
                # Flattened/unit HashSet + equation between elements + 2-element set-LHS rule
                k_a, k_b = s0_non_unit[0], s0_non_unit[1]
                end_k = s0_ks[-1] if s0_ks[-1] not in (k_a, k_b) else s0_ks[0]
                rewrites.append(RwSpec("RwSetEqPair", (), (),
                                       PCon(c0.name, (PCollLit("set", (PCon(k_a, ()), PCon(k_b, ()))),)),
                                       PCon(end_k, ()), decl_stage=0))
            elif rng.random() < 0.70 or len(coll_ctors) >= 2:
                rewrites.append(RwSpec("RwBareColl", (("r", CollSort(coll_kind, ces)),), (),
                                       PCollLit(coll_kind, (PCon(e_in, ()),), "r"),
                                       PCollLit(coll_kind, (PCon(e_out, ()),), "r"), decl_stage=0))
            else:
                rewrites.append(RwSpec("RwBareNamed", (("r", CollSort(coll_kind, ces)),), (),
                                       PCollLit(coll_kind, (PCon(e_in, ()), PCon(e_in, ())), "r"),
                                       PCon(s0_ks[0], ()), decl_stage=0))

    # Congruences (1..3 explicit frames)
    if rng.random() < 0.70:
        congs.append(CongSpec("CgU0", "U0", 0))
    if lam1_ctor is not None and lam1_ctor.name == "L1" and rng.random() < 0.80:
        congs.append(CongSpec("CgL1", "L1", 0))
    if coll_ctors and rng.random() < 0.65:
        c0 = coll_ctors[0]
        # Avoid infinite set-flatten + non-decreasing rule loops by only adding bare cong when safe
        if not (coll_kind == "set" and c0.flatten):
            congs.append(CongSpec("CgC0", c0.name, 0, bare_coll_syntax=(c0.coll_mode != "wrapped"), decl_stage=0))

    lang = LangSpec(
        name=f"RandP2_{idx}",
        sorts=sorts,
        ctors=tuple(ctors),
        param_sorts=tuple(param_sorts),
        judgments=tuple(judgments),
        inferences=tuple(inferences),
        equations=tuple(equations),
        rewrites=tuple(rewrites),
        congruences=tuple(congs),
        has_extension=has_extension,
    )

    # --- Targeted well-typed test terms exercising EVERY rule, equation, judgment, congruence & collection owner! ---
    terms: list[tuple[Sort, Term]] = []
    terms.append((s0, Con(src_k, ())))
    if any(r.name == "RwConstS1" for r in rewrites):
        terms.append((s1, Con(consts[s1][-1], ())))
    terms.append((s0, Con("U0", (Con(consts[u_src][-1], ()),))))
    p_a, p_b = Con(s0_ks[-1], ()), Con(consts[b_s1][0], ())
    terms.append((s0, Con("P0", (p_a, p_b))))
    if any(r.name == "RwProj" for r in rewrites):
        # Distinct non-K0_0 first arg (U0(...)) + second arg K_last so RwProj isn't masked by RwForAll/EqConst!
        terms.append((s0, Con("P0", (Con("U0", (Con(consts[u_src][-1], ()),)), Con(consts[b_s1][-1], ())))))
    if any(r.name == "RwByOk" for r in rewrites):
        terms.append((s0, Con("P0", (Con(s0_ks[0], ()), p_b))))
    if any(e.name == "EqComm" for e in equations):
        terms.append((s0, Con("P0", (p_b, p_a))))
    if any(e.name == "EqConst" for e in equations) and len(s0_non_unit) >= 2:
        terms.append((s0, Con(s0_non_unit[0], ())))
        terms.append((s0, Con(s0_non_unit[1], ())))

    if has_poly:
        terms.append((s0, Con("UnP", (Con("MkP", (Con(src_k, ()),), type_args=(s0,)),), type_args=(s0,))))
        terms.append((s1, Con("UnP", (Con("MkP", (Con(consts[s1][-1], ()),), type_args=(s1,)),), type_args=(s1,))))

    if "Ap1" in cmap:
        body = Con("P0", (BV(0), Con(consts[b_s1][0], ())))
        terms.append((s0, Con("Ap1", (Con("L1", (Lam(body),)), Con(src_k, ())))))
    if "Ap2" in cmap:
        body2 = Con("P0", (BV(1), BV(0))) if b_s1 == s0 else BV(1)
        terms.append((s0, Con("Ap2", (Con("L2", (Lam(Lam(body2)),)), Con(s0_ks[0], ()), Con("U0", (Con(consts[u_src][0], ()),))))))
    if lam1_ctor is not None and lam1_ctor.name == "L1":
        l1_bs = lam1_ctor.params[0].binder_sorts[0]
        # Always include a direct redex under L1 so CgL1 is exercised even when L1 binds S0!
        terms.append((s0, Con("L1", (Lam(Con(src_k, ())),))))
        if l1_bs == s0 and b_s1 == s0:
            terms.append((s0, Con("L1", (Lam(Con("P0", (BV(0), Con(s0_ks[0], ())))),))))
            terms.append((s0, Con("L1", (Lam(Con("P0", (BV(0), BV(0)))),))))
        if any(e.name == "EqExch" for e in equations):
            if l1_bs == s0 and b_s1 == s0:
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (BV(1), BV(0)))),))),))))
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (BV(0), BV(1)))),))),))))
            elif l1_bs == s0:
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (BV(1), Con(consts[b_s1][0], ())))),))),))))
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (BV(0), Con(consts[b_s1][0], ())))),))),))))
            elif l1_bs == b_s1:
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (Con(s0_ks[0], ()), BV(1)))),))),))))
                terms.append((s0, Con("L1", (Lam(Con("L1", (Lam(Con("P0", (Con(s0_ks[0], ()), BV(0)))),))),))))
    if "HLam" in cmap:
        terms.append((s0, Con("P0", (Con("HLam", (Con(consts[s1][0], ()), Lam(BV(0)))), Con(consts[b_s1][0], ())))))

    for ci, cc in enumerate(coll_ctors):
        ces = cc.coll_elem_sort
        assert ces is not None and isinstance(ces, str)
        eks = consts[ces]
        hi, lo = eks[-1], eks[0]
        if coll_kind == "vec":
            t_c = Con(cc.name, (CollTerm("vec", ces, (Con(hi, ()), Con(lo, ()))),))
            terms.append((cc.result_sort, t_c))
            if ci == 0 and hi != lo:
                terms.append((cc.result_sort, Con(cc.name, (CollTerm("vec", ces, (Con(lo, ()), Con(hi, ()))),))))
        else:
            items_t = (Con(hi, ()), Con(lo, ())) if (coll_kind == "set" or len(coll_ctors) >= 2) else (Con(hi, ()), Con(hi, ()), Con(lo, ()))
            terms.append((cc.result_sort, Con(cc.name, (CollTerm(coll_kind, ces, items_t),))))
        if ci == 0 and any(r.name == "RwForAll" for r in rewrites):
            good_bag = Con(cc.name, (CollTerm(coll_kind, ces, (Con(lo, ()),)),))
            bad_bag = Con(cc.name, (CollTerm(coll_kind, ces, (Con(lo, ()), Con(hi, ()))),))
            if cc.coll_mode == "wrapped":
                terms.extend([(s0, good_bag), (s0, bad_bag)])
            elif u_src == s0:
                terms.extend([(s0, Con("U0", (good_bag,))), (s0, Con("U0", (bad_bag,)))])
            else:
                terms.extend([(s0, Con("P0", (good_bag, p_b))), (s0, Con("P0", (bad_bag, p_b)))])

    seen_t: set[tuple[Sort, Term]] = set()
    uniq_t: list[tuple[Sort, Term]] = []
    for s, tm in terms:
        nt = norm_term(lang, tm)
        if infer_sort(lang, nt) == s and (s, nt) not in seen_t:
            seen_t.add((s, nt))
            uniq_t.append((s, nt))
    return lang, uniq_t[:12], judg_queries


# =============================================================================
# 2. DELTA-SHRINKER FOR GENUINE NEW_WRONG BUGS
# =============================================================================

def shrink_finding(
    lang: LangSpec, terms: list[tuple[Sort, Term]], jqs: list[tuple[str, tuple[Term, ...]]], work: Path, stem: str, kind: str = "wrongs"
) -> tuple[LangSpec, list[tuple[Sort, Term]], list[tuple[str, tuple[Term, ...]]], DiffReport]:
    def hits(rep: DiffReport) -> bool:
        return bool(rep.wrongs if kind == "wrongs" else rep.missed)

    cur_l, cur_t, cur_j = lang, list(terms), list(jqs)
    cur_r = compare_language(cur_l, cur_t, work, f"{stem}_0", judg_queries=cur_j, check_modal=False, check_monotonicity=(kind == "wrongs"))
    if not hits(cur_r):
        cur_r = compare_language(cur_l, cur_t, work, f"{stem}_0m", judg_queries=cur_j, check_modal=True, check_monotonicity=(kind == "wrongs"))
        return cur_l, cur_t, cur_j, cur_r

    step = 0
    changed = True
    while changed:
        changed = False
        if len(cur_t) > 1:
            for i in range(len(cur_t)):
                ct = cur_t[:i] + cur_t[i + 1 :]
                step += 1
                r = compare_language(cur_l, ct, work, f"{stem}_s{step}", judg_queries=cur_j, check_modal=False, check_monotonicity=(kind == "wrongs"))
                if hits(r):
                    cur_t, cur_r, changed = ct, r, True; break
            if changed: continue
        for field_name in ("equations", "congruences", "rewrites", "inferences"):
            items = getattr(cur_l, field_name)
            for i in range(len(items)):
                kw = {f: getattr(cur_l, f) for f in ("name", "sorts", "ctors", "param_sorts", "judgments", "inferences", "equations", "rewrites", "congruences", "has_extension")}
                kw[field_name] = items[:i] + items[i + 1 :]
                cand_l = LangSpec(**kw)
                step += 1
                r = compare_language(cand_l, cur_t, work, f"{stem}_s{step}", judg_queries=cur_j, check_modal=False, check_monotonicity=(kind == "wrongs"))
                if hits(r):
                    cur_l, cur_r, changed = cand_l, r, True; break
            if changed: break
    return cur_l, cur_t, cur_j, cur_r


# =============================================================================
# 3. 100-FAULT CALIBRATION (FAULTS INJECTED ONLY INTO CETTA'S .module TEXT!)
# =============================================================================

def generate_text_faults_p2(lang: LangSpec, mod_text: str) -> list[tuple[str, str]]:
    faults: list[tuple[str, str]] = []
    lines = mod_text.splitlines()
    for rw in lang.rewrites:
        pat = f'"{rw.name}"'
        for i, line in enumerate(lines):
            if pat in line and "~>" in line:
                faults.append((f"drop_rw_{rw.name}", "\n".join(lines[:i] + lines[i + 1 :]) + "\n"))
                break
    for eq in lang.equations:
        pat = f'"{eq.name}"'
        for i, line in enumerate(lines):
            if pat in line and "=" in line:
                faults.append((f"drop_eq_{eq.name}", "\n".join(lines[:i] + lines[i + 1 :]) + "\n"))
                break
    for cg in lang.congruences:
        pat = f"{cg.name} : if S ~> T"
        for i, line in enumerate(lines):
            if pat in line:
                faults.append((f"drop_cg_{cg.name}", "\n".join(lines[:i] + lines[i + 1 :]) + "\n"))
                break
    for inf in lang.inferences:
        pat = f"      {inf.name} ."
        for i, line in enumerate(lines):
            if line.startswith(pat):
                faults.append((f"drop_inf_{inf.name}", "\n".join(lines[:i] + lines[i + 1 :]) + "\n"))
                break
    for i, line in enumerate(lines):
        if "~>" in line and ", ...r}" in line:
            lh, rh = line.split("~>", 1)
            if ", ...r}" in rh:
                faults.append(("drop_coll_rest", "\n".join(lines[:i] + [lh + "~>" + rh.replace(", ...r}", "}", 1)] + lines[i + 1 :]) + "\n"))
                break
        if "~>" in line and ", ...r]" in line:
            lh, rh = line.split("~>", 1)
            if ", ...r]" in rh:
                faults.append(("drop_vec_rest", "\n".join(lines[:i] + [lh + "~>" + rh.replace(", ...r]", "]", 1)] + lines[i + 1 :]) + "\n"))
                break
    for i, line in enumerate(lines):
        if "[a/#0]body" in line:
            faults.append(("break_beta1", "\n".join(lines[:i] + [line.replace("[a/#0]body", "a")] + lines[i + 1 :]) + "\n"))
            break
        if "(subst (subst f a) b)" in line:
            faults.append(("swap_beta2", "\n".join(lines[:i] + [line.replace("(subst (subst f a) b)", "(subst (subst f b) a)")] + lines[i + 1 :]) + "\n"))
            break
        if "| forAll(" in line:
            faults.append(("drop_forAll", "\n".join(lines[:i] + [re.sub(r"\| forAll\([^|]+?\|-", "|-", line)] + lines[i + 1 :]) + "\n"))
            break
        if "| x # y |-" in line:
            faults.append(("drop_fresh", "\n".join(lines[:i] + [line.replace("| x # y |-", "|-")] + lines[i + 1 :]) + "\n"))
            break
    return faults


def run_calibration(n_faults: int = 100, seed: int = 20261216, jobs: int = 6, work_root: Path | None = None) -> int:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_calib_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"calib_s{seed}_n{n_faults}"
        work.mkdir(parents=True, exist_ok=True)
        rng = random.Random(seed)
        t0 = time.perf_counter()

        fault_jobs = []
        idx = 0
        while len(fault_jobs) < n_faults and idx < 400:
            lang, terms, jqs = gen_random_lang_p2(rng, idx, allow_multi_coll=False, allow_bag_set_judg=False)
            idx += 1
            cands = generate_text_faults_p2(lang, print_module(lang))
            if not cands:
                continue
            rng.shuffle(cands)
            for fn, ftxt in cands[:4]:
                if len(fault_jobs) >= n_faults:
                    break
                fault_jobs.append((len(fault_jobs), lang, terms, jqs, fn, ftxt))

        def eval_f(item):
            fid, lang, terms, jqs, fn, ftxt = item
            sw = work / f"f{fid:03d}"
            sw.mkdir(parents=True, exist_ok=True)
            rep = compare_language(lang, terms, sw, f"m{fid}", judg_queries=jqs, cetta_mod_text=ftxt, check_modal=False, budget=25000)
            killed = bool(rep.wrongs or rep.literal_owners_diffs or rep.bug3_judg_diffs)
            shutil.rmtree(sw, ignore_errors=True)
            return fid, lang.name, fn, killed

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(eval_f, fault_jobs))

        killed = sum(1 for r in results if r[3])
        by_cat: dict[str, list[bool]] = {}
        for _, _, fn, k in results:
            parts = fn.split("_")
            cat = "_".join(parts[:2]) if len(parts) >= 2 else fn
            by_cat.setdefault(cat, []).append(k)
        print(f"=== PLANTED-FAULT CALIBRATION ({len(results)} faults, {time.perf_counter()-t0:.1f}s) ===")
        print(f"  TOTAL FAULTS DETECTED: {killed}/{len(results)} ({100.0 * killed / len(results):.1f}%)")
        for cat, fl in sorted(by_cat.items()):
            print(f"    {cat:18s}: {sum(fl):2d}/{len(fl):2d} ({100.0 * sum(fl) / len(fl):.0f}%)")
        surv = [(r[0], r[1], r[2]) for r in results if not r[3]]
        if surv:
            print(f"  Sample survived ({len(surv)}):")
            for fid, ln, fn in surv[:10]:
                print(f"    f{fid:03d} {ln}: {fn}")
        return 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


# =============================================================================
# 4. RANDOM LANGUAGES DIFFERENTIAL FUZZER
# =============================================================================

def run_fuzz_languages(
    n_langs: int = 300,
    seed: int = 2026,
    jobs: int = 6,
    modal_every: int = 5,
    work_root: Path | None = None,
    quiet: bool = False,
) -> tuple[int, dict[str, int]]:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_langs_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"fuzz_langs_s{seed}_n{n_langs}"
        work.mkdir(parents=True, exist_ok=True)
        shrunk_dir = base_work / "shrunk_wrong"
        shrunk_missed_dir = base_work / "shrunk_missed"
        rng = random.Random(seed)
        t0 = time.perf_counter()

        specs = [gen_random_lang_p2(rng, i, allow_multi_coll=True, allow_bag_set_judg=True) for i in range(n_langs)]

        def eval_one(item):
            i, (lang, terms, jqs) = item
            sw = work / f"L{i:04d}"
            sw.mkdir(parents=True, exist_ok=True)
            do_mod = (modal_every > 0 and (i % modal_every == 0))
            rep = compare_language(lang, terms, sw, f"L{i:04d}", judg_queries=jqs, check_modal=do_mod, budget=30000)
            if not rep.wrongs and not rep.missed:
                shutil.rmtree(sw, ignore_errors=True)
            return i, lang, terms, jqs, rep

        results = []
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for k, res in enumerate(pool.map(eval_one, enumerate(specs)), 1):
                results.append(res)
                if not quiet and (k % 50 == 0 or k == n_langs):
                    w_so_far = sum(1 for r in results if r[4].wrongs)
                    m_so_far = sum(1 for r in results if r[4].missed)
                    lo_so_far = sum(1 for r in results if r[4].literal_owners_diffs)
                    print(f"  [progress {k}/{n_langs} ({time.perf_counter()-t0:.1f}s): wrong={w_so_far}, missed={m_so_far}, lit_owners={lo_so_far}]")

        tot_chk = sum(r[4].checks for r in results)
        tot_unk = sum(r[4].unknowns for r in results)
        lo_langs = [r for r in results if r[4].literal_owners_diffs]
        b3_langs = [r for r in results if r[4].bug3_judg_diffs]
        missed_langs = [r for r in results if r[4].missed]
        new_bad = [r for r in results if r[4].wrongs]
        clean = sum(1 for r in results if not (r[4].wrongs or r[4].missed or r[4].literal_owners_diffs or r[4].bug3_judg_diffs))
        dt = time.perf_counter() - t0

        if not quiet:
            print(f"=== RANDOM LANGUAGES FUZZ ({n_langs} langs, seed={seed}, {dt:.1f}s) ===")
            print(f"  Total checks             : {tot_chk} (unknowns={tot_unk})")
            print(f"  Clean (no diffs/missed)  : {clean}/{n_langs}")
            print(f"  Literal-owner diffs      : {len(lo_langs)} langs ({sum(len(r[4].literal_owners_diffs) for r in lo_langs)} diffs)")
            print(f"  Collection-judg diffs    : {len(b3_langs)} langs ({sum(len(r[4].bug3_judg_diffs) for r in b3_langs)} diffs)")
            print(f"  MISSED (<=3 uses @200k)  : {len(missed_langs)} langs ({sum(len(r[4].missed) for r in missed_langs)} queries)")
            print(f"  WRONG                    : {len(new_bad)} langs ({sum(len(r[4].wrongs) for r in new_bad)} diffs)")

        if new_bad:
            shrunk_dir.mkdir(parents=True, exist_ok=True)
        for i, lang, terms, jqs, rep in new_bad[:12]:
            print(f"\n  [DISAGREEMENT] {lang.name}: {len(rep.wrongs)} wrong(s) -> shrinking...")
            print(f"    First wrong: {rep.wrongs[0]}")
            sh_w = work / f"shrink_w_{i:04d}"
            sh_w.mkdir(parents=True, exist_ok=True)
            sh_l, sh_t, sh_j, sh_r = shrink_finding(lang, terms, jqs, sh_w, f"shw{i:04d}", kind="wrongs")
            out_p = shrunk_dir / f"s{seed}_L{i:04d}_{sh_l.name}.module"
            out_p.write_text(print_module(sh_l))
            print(f"    Shrunk -> {out_p.name} (eqs={len(sh_l.equations)}, rws={len(sh_l.rewrites)}, cgs={len(sh_l.congruences)}, infs={len(sh_l.inferences)}, terms={len(sh_t)})")
            for w in sh_r.wrongs[:3]:
                print(f"    [SHRUNK WRONG] {w}")

        if missed_langs:
            shrunk_missed_dir.mkdir(parents=True, exist_ok=True)
        for i, lang, terms, jqs, rep in missed_langs[:8]:
            print(f"\n  [MISSED@200k] {lang.name}: {len(rep.missed)} missed -> shrinking...")
            print(f"    First missed: {rep.missed[0]}")
            sh_w = work / f"shrink_m_{i:04d}"
            sh_w.mkdir(parents=True, exist_ok=True)
            sh_l, sh_t, sh_j, sh_r = shrink_finding(lang, terms, jqs, sh_w, f"shm{i:04d}", kind="missed")
            out_p = shrunk_missed_dir / f"s{seed}_L{i:04d}_{sh_l.name}.module"
            out_p.write_text(print_module(sh_l))
            print(f"    Shrunk -> {out_p.name} (eqs={len(sh_l.equations)}, rws={len(sh_l.rewrites)}, cgs={len(sh_l.congruences)}, infs={len(sh_l.inferences)}, terms={len(sh_t)})")
            for m in sh_r.missed[:3]:
                print(f"    [SHRUNK MISSED] {m}")

        shutil.rmtree(work, ignore_errors=True)
        bad = len(new_bad) + len(missed_langs) + len(lo_langs) + len(b3_langs)
        stats = {
            "langs": n_langs, "clean": clean, "checks": tot_chk, "unknowns": tot_unk,
            "wrong": sum(len(r[4].wrongs) for r in new_bad),
            "missed": sum(len(r[4].missed) for r in missed_langs),
            "lit_owners": sum(len(r[4].literal_owners_diffs) for r in lo_langs),
            "judg": sum(len(r[4].bug3_judg_diffs) for r in b3_langs),
        }
        return (1 if bad else 0), stats
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser(description="Random GSLT language differential fuzzer and fault calibrator.")
    ap.add_argument("--mode", choices=["fuzz", "calibrate"], default="fuzz")
    ap.add_argument("--count", type=int, default=300)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--modal-every", type=int, default=5, help="Run modal checks every N languages (0 = off)")
    ap.add_argument("--cetta", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("--work", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    args = ap.parse_args()
    if args.cetta is not None:
        set_cetta(args.cetta)
    if args.mode == "calibrate":
        return run_calibration(n_faults=args.count, seed=args.seed, jobs=args.jobs, work_root=args.work)
    rc, _ = run_fuzz_languages(
        n_langs=args.count, seed=args.seed, jobs=args.jobs, modal_every=args.modal_every, work_root=args.work
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
