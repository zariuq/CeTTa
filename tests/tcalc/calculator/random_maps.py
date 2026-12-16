#!/usr/bin/env python3
"""Independent random theory-map generator and ground-term semantic judge.

Generates random source languages S, target languages T, and interpretation maps
F : S -> T across 14 families (including adversarial traps):
  1. rename                   (bijective renaming of sorts, constructors, judgments)
  2. collapse_const           (send two constants to one; sound and unsound variants)
  3. ctor_to_term             (replace a constructor by a built term; sound and unsound)
  4. split_step               (split A ~> B into A ~> Mid ~> B: invalid steps, valid paths)
  5. drop_or_add_rule         (drop live rule/eq/cg/inf = invalid; add rule = valid)
  6. stronger_or_weaker_cond  (strengthen premise = invalid; weaken premise = valid)
  7. swap_binders             (swap binder slots or 2-binder order; sound and unsound)
  8. send_type_and_name       (rename sort/BoxP + explicit sort-ctor op: agree vs conflict)
  9. chain_rule_into_cond     (rule 1 result feeds rule 2 condition: sound, equational, trap)
 10. combo_multi              (simultaneous rename + split/collapse/weaken/drop)
 11. trap_set_fresh_collapse  (non-injective HashSet collapse and freshness strengthening)
 12. trap_nonlinear_lhs       (non-linear LHS strengthening vs collapsing sound case)
 13. trap_binder_wrap         (binder constructor wrapping and fresh...with strengthening)
 14. trap_forall_coll_kind    (forAll split-step paths traps and HashBag->Vec congruence)

Judges every map independently with RefCalc(S) and RefCalc(T) over all ground
terms of S up to AST size <= 4, checking:
  - FALSE APPROVAL   : CeTTa approved, but RefCalc found a missing image
  - HELD BACK        : Sound by construction with 0 missing images, yet not approved
  - CARRIED MISMATCH : Modal transport disagrees with direct target observation
  - GROWTH BROKEN    : Approved map loses approval after adding d to S and F(d) to T

Usage:
  python3 tests/tcalc/calculator/random_maps.py --mode fuzz --count 280 --seed 2030 --jobs 4
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.compare import LIB_EVENT_MAPS, LIB_MODAL, get_cetta, set_cetta
from calculator.printer import print_pair_module, print_pat, sort_to_tcalc, term_to_tcalc
from calculator.calculator import BoundVal, InternalMode, RefCalc, infer_sort, instantiate_pat, norm_term, term_size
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
    Pat,
    PathPrem,
    PlainParam,
    Premise,
    RwSpec,
    Sort,
    SortApp,
    SortVar,
    StepPrem,
    Term,
    sort_subst,
)


# =============================================================================
# 1. PURE-PYTHON THEORY MAP REPRESENTATION & HOMOMORPHIC APPLICATION
# =============================================================================

@dataclass(frozen=True)
class MapSpec:
    sort_map: dict[str, str] = field(default_factory=dict)          # S_sort -> T_sort (plain & param sort heads)
    ctor_ops: dict[str, tuple[tuple[str, ...], Pat]] = field(default_factory=dict)  # S_ctor -> (param_names, target_pat)
    judg_map: dict[str, str] = field(default_factory=dict)          # S_pred -> T_pred
    sort_ctor_ops: dict[str, str] = field(default_factory=dict)     # explicit sort-ctor op strings, e.g. "S0" -> '"T0"()'
    has_sort_conflict: bool = False                                 # True when sort_ctor_ops intentionally conflicts with sort_map
    rewrite_map: dict[str, str] = field(default_factory=dict)       # optional explicit source-rule -> target-rule selection


def map_sort(m: MapSpec, s: Sort) -> Sort:
    if isinstance(s, str):
        return m.sort_map.get(s, s)
    if isinstance(s, SortVar):
        return s
    if isinstance(s, SortApp):
        return SortApp(m.sort_map.get(s.head, s.head), tuple(map_sort(m, a) for a in s.args))
    if isinstance(s, CollSort):
        return CollSort(s.kind, map_sort(m, s.elem))
    raise TypeError(s)


def map_term(lang_s: LangSpec, lang_t: LangSpec, m: MapSpec, t: Term) -> Term:
    """Apply homomorphic map F : Term(S) -> Term(T) purely in Python."""
    if isinstance(t, BV):
        return t
    if isinstance(t, Lam):
        return Lam(map_term(lang_s, lang_t, m, t.body))
    if isinstance(t, CollTerm):
        mapped_es = map_sort(m, t.elem_sort)
        mapped_items = tuple(map_term(lang_s, lang_t, m, it) for it in t.items)
        return norm_term(lang_t, CollTerm(t.kind, mapped_es, mapped_items))
    if isinstance(t, Con):
        mapped_args = tuple(map_term(lang_s, lang_t, m, a) for a in t.args)
        mapped_targs = tuple(map_sort(m, ta) for ta in t.type_args)
        if t.name in m.ctor_ops:
            pnames, tpat = m.ctor_ops[t.name]
            assert len(pnames) == len(mapped_args), f"arity mismatch for {t.name}: {pnames} vs {mapped_args}"
            # Instantiate target pattern with mapped args (preserving binders via BoundVal((), arg))
            # BoundVal imported at module top level
            env = {pn: BoundVal((), arg) for pn, arg in zip(pnames, mapped_args)}
            c_s = lang_s.ctor_map().get(t.name)
            tmap = dict(zip(c_s.type_params, mapped_targs)) if (c_s and c_s.type_params) else {}
            res = instantiate_pat(lang_t, tpat, env, tmap)
            assert res is not None, f"failed to instantiate map image for {t.name}({mapped_args}): {tpat}"
            return norm_term(lang_t, res)
        ct_t = lang_t.ctor_map().get(t.name)
        if ct_t is not None and ct_t.is_coll_ctor and len(mapped_args) == 1 and isinstance(mapped_args[0], CollTerm):
            if ct_t.coll_kind != mapped_args[0].kind and ct_t.coll_kind is not None:
                mapped_args = (CollTerm(ct_t.coll_kind, mapped_args[0].elem_sort, mapped_args[0].items),)
        return norm_term(lang_t, Con(t.name, mapped_args, type_args=mapped_targs))
    return t


def map_pat(m: MapSpec, p: Pat, lang_s: LangSpec) -> Pat:
    """Syntactic pattern lifting for growth declarations (assumes identity on fresh ctors)."""
    if isinstance(p, (PVar, PBV, PHoasApp)):
        return p
    if isinstance(p, PLam):
        return PLam(p.binder_name, map_pat(m, p.body, lang_s))
    if isinstance(p, PSubst):
        return PSubst(map_pat(m, p.body, lang_s), map_pat(m, p.arg, lang_s), p.use_subst_keyword)
    if isinstance(p, PCollLit):
        return PCollLit(p.kind, tuple(map_pat(m, e, lang_s) for e in p.elems), p.rest_var)
    if isinstance(p, PCon):
        margs = tuple(map_pat(m, a, lang_s) for a in p.args)
        if p.name in m.ctor_ops:
            pnames, tpat = m.ctor_ops[p.name]
            # Substitute pattern variables into tpat
            return _subst_pat(tpat, dict(zip(pnames, margs)))
        return PCon(p.name, margs)
    raise TypeError(p)


def _subst_pat(p: Pat, env: dict[str, Pat]) -> Pat:
    if isinstance(p, PVar):
        return env.get(p.name, p)
    if isinstance(p, (PBV, PHoasApp)):
        return p
    if isinstance(p, PLam):
        return PLam(p.binder_name, _subst_pat(p.body, env))
    if isinstance(p, PSubst):
        return PSubst(_subst_pat(p.body, env), _subst_pat(p.arg, env), p.use_subst_keyword)
    if isinstance(p, PCollLit):
        return PCollLit(p.kind, tuple(_subst_pat(e, env) for e in p.elems), p.rest_var)
    if isinstance(p, PCon):
        return PCon(p.name, tuple(_subst_pat(a, env) for a in p.args))
    raise TypeError(p)


def print_interpret_sexpr(m: MapSpec) -> str:
    s_parts = [f'({json.dumps(k)} {json.dumps(v)})' for k, v in m.sort_map.items()]
    op_parts = []
    for cname, (_, pat) in m.ctor_ops.items():
        op_parts.append(f'({json.dumps(cname)} {json.dumps(print_pat(pat))})')
    for sname, img_str in m.sort_ctor_ops.items():
        op_parts.append(f'({json.dumps(sname)} {json.dumps(img_str)})')
    j_parts = [f'({json.dumps(k)} {json.dumps(v)})' for k, v in m.judg_map.items()]
    s_s = "(sorts" + (" " + " ".join(s_parts) if s_parts else "") + ")"
    o_s = "(operators" + (" " + " ".join(op_parts) if op_parts else "") + ")"
    j_s = "(judgments" + (" " + " ".join(j_parts) if j_parts else "") + ")"
    if m.rewrite_map:
        r_parts = [f'({json.dumps(k)} {json.dumps(v)})' for k, v in m.rewrite_map.items()]
        r_s = "(rewrites " + " ".join(r_parts) + ")"
        return f"(interpret {s_s} {o_s} {j_s} {r_s})"
    return f"(interpret {s_s} {o_s} {j_s})"


# =============================================================================
# 2. EXHAUSTIVE GROUND-TERM ENUMERATOR (ALL TERMS OF S UP TO SIZE <= max_size)
# =============================================================================

def enumerate_ground_terms(lang: LangSpec, max_size: int = 4, per_sort_cap: int = 28) -> dict[Sort, list[Term]]:
    """Enumerate all well-typed ground terms of `lang` up to AST size <= max_size, smallest first."""
    by_sort: dict[Sort, list[Term]] = {}
    seen: dict[Sort, set[Term]] = {}

    def add(s: Sort, t: Term):
        nt = norm_term(lang, t)
        if term_size(nt) > max_size:
            return
        if infer_sort(lang, nt) != s:
            return
        st = seen.setdefault(s, set())
        if nt in st or len(st) >= per_sort_cap:
            return
        st.add(nt)
        by_sort.setdefault(s, []).append(nt)

    ground_sorts = list(lang.sorts)
    # Size 1: constants
    for c in lang.ctors:
        if not c.params and not c.type_params:
            add(c.result_sort, Con(c.name, ()))

    # Iteratively grow terms up to max_size
    for _round in range(max_size - 1):
        snap = {s: list(ts) for s, ts in by_sort.items()}
        for c in lang.ctors:
            if not c.params:
                continue
            # Polymorphic ctors: instantiate X across ground_sorts
            tmaps = [{}]
            if c.type_params:
                tmaps = [{c.type_params[0]: gs} for gs in ground_sorts]
            for tmap in tmaps:
                res_s = sort_subst(c.result_sort, tmap)
                targs = tuple(tmap[tp] for tp in c.type_params)
                if c.is_coll_ctor:
                    ces = sort_subst(c.coll_elem_sort, tmap)  # type: ignore[arg-type]
                    elems = snap.get(ces, [])[:4]
                    if not elems:
                        continue
                    # 1- and 2-element collections (enough to trigger all collection rules!)
                    for e1 in elems[:3]:
                        add(res_s, Con(c.name, (CollTerm(c.coll_kind, ces, (e1,)),)))  # type: ignore[arg-type]
                    for i, e1 in enumerate(elems[:3]):
                        for e2 in elems[:3]:
                            if len(by_sort.get(res_s, [])) >= per_sort_cap:
                                break
                            add(res_s, Con(c.name, (CollTerm(c.coll_kind, ces, (e1, e2)),)))  # type: ignore[arg-type]
                    continue

                # Build candidate argument lists per parameter
                arg_cands: list[list[Term]] = []
                possible = True
                for p in c.params:
                    if isinstance(p, PlainParam):
                        ps = sort_subst(p.sort, tmap)
                        cands = snap.get(ps, [])[:4]
                        if not cands:
                            possible = False; break
                        arg_cands.append(cands)
                    elif isinstance(p, BinderParam):
                        bs = tuple(sort_subst(x, tmap) for x in p.binder_sorts)
                        bod_s = sort_subst(p.body_sort, tmap)
                        b_cands: list[Term] = []
                        if len(bs) == 1:
                            if bs[0] == bod_s:
                                b_cands.append(Lam(BV(0)))
                            for bt in snap.get(bod_s, [])[:2]:
                                b_cands.append(Lam(bt))
                            # Open P0(^0, k) body if P0 exists!
                            p0 = lang.ctor_map().get("P0")
                            if p0 is not None and len(p0.params) == 2 and isinstance(p0.params[0], PlainParam) and isinstance(p0.params[1], PlainParam):
                                if p0.params[0].sort == bs[0] and p0.result_sort == bod_s:
                                    y_cands = snap.get(p0.params[1].sort, [])[:1]
                                    if y_cands:
                                        b_cands.append(Lam(Con("P0", (BV(0), y_cands[0]))))
                        elif len(bs) == 2:
                            if bs[0] == bod_s:
                                b_cands.append(Lam(Lam(BV(1))))
                            if bs[1] == bod_s:
                                b_cands.append(Lam(Lam(BV(0))))
                            p0 = lang.ctor_map().get("P0")
                            if p0 is not None and len(p0.params) == 2 and isinstance(p0.params[0], PlainParam) and isinstance(p0.params[1], PlainParam):
                                if p0.params[0].sort == bs[0] and p0.params[1].sort == bs[1] and p0.result_sort == bod_s:
                                    b_cands.append(Lam(Lam(Con("P0", (BV(1), BV(0))))))
                        if not b_cands:
                            possible = False; break
                        arg_cands.append(b_cands[:3])
                    else:
                        possible = False; break
                if not possible:
                    continue
                # Cartesian product of small args
                combos: list[list[Term]] = [[]]
                for ac in arg_cands:
                    combos = [pref + [x] for pref in combos for x in ac][:16]
                for comb in combos:
                    if len(by_sort.get(res_s, [])) >= per_sort_cap:
                        break
                    add(res_s, Con(c.name, tuple(comb), type_args=targs))

    # Sort each sort's terms by size then stable key
    for s in by_sort:
        by_sort[s].sort(key=lambda t: (term_size(t), repr(t)))
    return by_sort


# =============================================================================
# 3. INDEPENDENT MAP JUDGE (RefCalc(S) vs RefCalc(T) ON ALL GROUND TERMS!)
# =============================================================================

@dataclass
class JudgeResult:
    missing_images: list[str] = field(default_factory=list)
    checked_steps: int = 0
    checked_eqs: int = 0
    checked_judgs: int = 0
    unknowns: int = 0


def judge_map(
    lang_s: LangSpec,
    lang_t: LangSpec,
    m: MapSpec,
    mode: str,  # "steps" or "paths"
    internal: InternalMode = "presentation",
    max_size: int = 4,
) -> JudgeResult:
    res = JudgeResult()
    if m.has_sort_conflict:
        res.missing_images.append("sort-ctor image disagrees with sort_map")
        return res

    rc_s = RefCalc(lang_s)
    rc_t = RefCalc(lang_t)
    terms_by_sort = enumerate_ground_terms(lang_s, max_size=max_size)

    # 1. Check every step & equation of S on every enumerated ground term!
    for s, tlist in terms_by_sort.items():
        ts = map_sort(m, s)
        for t in tlist:
            ft = map_term(lang_s, lang_t, m, t)
            # Steps of S
            succs_s, _ = rc_s.successors(s, t, internal=internal)
            for nxt in succs_s.values():
                res.checked_steps += 1
                fnxt = map_term(lang_s, lang_t, m, nxt)
                ans = (
                    rc_t.step_check(ts, ft, fnxt, internal=internal)
                    if mode == "steps"
                    else rc_t.reach_check(ts, ft, fnxt, internal=internal)
                )
                if ans == "no":
                    op = "~>" if mode == "steps" else "~>" + "*"
                    res.missing_images.append(
                        f"MISSING {mode.upper()} IMAGE: S has {term_to_tcalc(lang_s, t)} ~> {term_to_tcalc(lang_s, nxt)}, "
                        f"but T lacks {term_to_tcalc(lang_t, ft)} {op} {term_to_tcalc(lang_t, fnxt)}"
                    )
                    if len(res.missing_images) >= 5:
                        return res
                elif ans == "unknown":
                    res.unknowns += 1

            # Equations of S
            if lang_s.equations:
                ec_s, _ = rc_s.eq_class(s, t)
                for eq_t in ec_s:
                    if eq_t == t:
                        continue
                    res.checked_eqs += 1
                    feq_t = map_term(lang_s, lang_t, m, eq_t)
                    ans_e = rc_t.are_equal(ts, ft, feq_t)
                    if ans_e == "no":
                        res.missing_images.append(
                            f"MISSING EQ IMAGE: S has {term_to_tcalc(lang_s, t)} = {term_to_tcalc(lang_s, eq_t)}, "
                            f"but T lacks {term_to_tcalc(lang_t, ft)} = {term_to_tcalc(lang_t, feq_t)}"
                        )
                        if len(res.missing_images) >= 5:
                            return res
                    elif ans_e == "unknown":
                        res.unknowns += 1

    # 2. Check every judgment of S on ground tuples up to size 3!
    for jd in lang_s.judgments:
        tpred = m.judg_map.get(jd.pred, jd.pred)
        if tpred not in lang_t.judg_map():
            # If any tuple is derivable in S, its image is missing in T!
            pass
        arg_lists = [terms_by_sort.get(si, [])[:8] for si in jd.in_sorts]
        if not arg_lists or any(not al for al in arg_lists):
            continue
        in_tuples: list[tuple[Term, ...]] = [()]
        for al in arg_lists:
            in_tuples = [pref + (x,) for pref in in_tuples for x in al][:30]
        for in_tup in in_tuples:
            outs_s, _ = rc_s.eval_judgment(jd.pred, in_tup, internal=internal)
            for out_tup in outs_s:
                res.checked_judgs += 1
                full_s = in_tup + out_tup
                full_t = tuple(map_term(lang_s, lang_t, m, a) for a in full_s)
                if tpred not in lang_t.judg_map():
                    res.missing_images.append(
                        f"MISSING JUDG PRED: S derives {jd.pred}({[term_to_tcalc(lang_s, a) for a in full_s]}), but {tpred} not in T"
                    )
                    return res
                ans_j = rc_t.query_judgment_ground(tpred, full_t, internal=internal)
                if ans_j == "no":
                    res.missing_images.append(
                        f"MISSING JUDG IMAGE: S derives {jd.pred}({[term_to_tcalc(lang_s, a) for a in full_s]}), "
                        f"but T refuses {tpred}({[term_to_tcalc(lang_t, a) for a in full_t]})"
                    )
                    if len(res.missing_images) >= 5:
                        return res
                elif ans_j == "unknown":
                    res.unknowns += 1

    return res


# =============================================================================
# 4. CETTA MAP CHECKER, CARRIED MODAL ANSWERS & GROWTH DRIVER
# =============================================================================

def parse_tagged(stdout: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "') and s.endswith(")"):
            q2 = s.index('"', 6)
            qid = s[6:q2]
            out[qid] = s[q2 + 2 : -1].strip()
    return out


def is_approved(val: str) -> bool:
    return val.startswith("(TheoryMapWitnesses ") or val.startswith("(checked ")


def refusal_reason(val: str) -> str:
    if not val:
        return "<empty>"
    if val.startswith("(TransportPending "):
        toks = val[1:-1].split()
        return " ".join(toks[:3]) if len(toks) >= 2 else val[:50]
    if val.startswith("(gslt:refused "):
        # Extract quoted reason string
        if '"' in val:
            q1 = val.index('"')
            q2 = val.index('"', q1 + 1)
            return f'refused:{val[q1 + 1 : q2]}'
    return val[:60]


def modal_sign(val: str) -> str:
    if val.startswith("(modal yes "): return "yes"
    if val.startswith("(modal no "): return "no"
    if val.startswith("(modal pending "): return "pending"
    return f"other:{val[:50]}"


def run_cetta_driver(drv_path: Path, timeout: int = 45) -> dict[str, str]:
    try:
        proc = subprocess.run([str(get_cetta()), str(drv_path)], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"__ERR__": "timeout"}
    if proc.returncode != 0 and "(RES " not in proc.stdout:
        return {"__ERR__": (proc.stderr or proc.stdout).strip()[:160]}
    return parse_tagged(proc.stdout)


def make_growth_pair(
    rng: random.Random, lang_s: LangSpec, lang_t: LangSpec, m: MapSpec
) -> tuple[str, LangSpec, LangSpec]:
    """Add one random fresh declaration d to S and its mapped image F(d) to T."""
    s0_s = lang_s.sorts[0]
    s0_t = map_sort(m, s0_s)
    assert isinstance(s0_t, str)
    kind = rng.choice(["const_rw", "unary_cg", "eq_pair", "judg_inf", "using_u0_rw", "using_ok_rw"])
    k0_s = next(c.name for c in lang_s.ctors if not c.params and c.result_sort == s0_s)
    k0_t_term = map_term(lang_s, lang_t, m, Con(k0_s, ()))
    # Convert mapped k0_t_term back to a ground Pat
    def term_to_pat(tm: Term) -> Pat:
        if isinstance(tm, Con):
            return PCon(tm.name, tuple(term_to_pat(a) for a in tm.args))
        raise ValueError(tm)
    k0_t_pat = term_to_pat(k0_t_term)

    if kind == "using_u0_rw" and "U0" in lang_s.ctor_map() and not m.has_sort_conflict:
        # Interacting growth: GNewRw uses EXISTING mapped constructor U0 and K0_0!
        lhs_s = PCon("U0", (PCon("GNewA", ()),))
        rhs_s = PCon(k0_s, ())
        lhs_t = map_pat(m, lhs_s, lang_s)
        rhs_t = map_pat(m, rhs_s, lang_s)
        cs = lang_s.ctors + (CtorSpec("GNewA", (), s0_s),)
        ct = lang_t.ctors + (CtorSpec("GNewA", (), s0_t),)
        rws = lang_s.rewrites + (RwSpec("GNewU0Rw", (), (), lhs_s, rhs_s),)
        rwt = lang_t.rewrites + (RwSpec("GNewU0Rw", (), (), lhs_t, rhs_t),)
        return (
            kind,
            LangSpec(**{**lang_s.__dict__, "ctors": cs, "rewrites": rws}),
            LangSpec(**{**lang_t.__dict__, "ctors": ct, "rewrites": rwt}),
        )
    if kind == "using_ok_rw" and any(j.pred == "ok" for j in lang_s.judgments) and not m.has_sort_conflict:
        tpred = m.judg_map.get("ok", "ok")
        if tpred in lang_t.judg_map():
            cs = lang_s.ctors + (CtorSpec("GNewA", (), s0_s), CtorSpec("GNewB", (), s0_s))
            ct = lang_t.ctors + (CtorSpec("GNewA", (), s0_t), CtorSpec("GNewB", (), s0_t))
            infs = lang_s.inferences + (InferSpec("GNewOkA", (), (), "ok", (PCon("GNewA", ()),)),)
            inft = lang_t.inferences + (InferSpec("GNewOkA", (), (), tpred, (PCon("GNewA", ()),)),)
            rws = lang_s.rewrites + (RwSpec("GNewOkRw", (("x", s0_s),), (JudgPrem("ok", (PVar("x"),)),), PCon("GNewB", ()), PCon(k0_s, ())),)
            rwt = lang_t.rewrites + (RwSpec("GNewOkRw", (("x", s0_t),), (JudgPrem(tpred, (PVar("x"),)),), PCon("GNewB", ()), k0_t_pat),)
            return (
                kind,
                LangSpec(**{**lang_s.__dict__, "ctors": cs, "inferences": infs, "rewrites": rws}),
                LangSpec(**{**lang_t.__dict__, "ctors": ct, "inferences": inft, "rewrites": rwt}),
            )
    if kind in ("using_u0_rw", "using_ok_rw"):
        kind = "const_rw"

    if kind == "const_rw":
        cs = lang_s.ctors + (CtorSpec("GNewA", (), s0_s), CtorSpec("GNewB", (), s0_s))
        ct = lang_t.ctors + (CtorSpec("GNewA", (), s0_t), CtorSpec("GNewB", (), s0_t))
        rws = lang_s.rewrites + (RwSpec("GNewRw", (), (), PCon("GNewA", ()), PCon("GNewB", ())),)
        rwt = lang_t.rewrites + (RwSpec("GNewRw", (), (), PCon("GNewA", ()), PCon("GNewB", ())),)
        return (
            kind,
            LangSpec(**{**lang_s.__dict__, "ctors": cs, "rewrites": rws}),
            LangSpec(**{**lang_t.__dict__, "ctors": ct, "rewrites": rwt}),
        )
    if kind == "unary_cg":
        cs = lang_s.ctors + (CtorSpec("GNewU", (PlainParam("x", s0_s),), s0_s),)
        ct = lang_t.ctors + (CtorSpec("GNewU", (PlainParam("x", s0_t),), s0_t),)
        cgs = lang_s.congruences + (CongSpec("CgGNewU", "GNewU", 0),)
        cgt = lang_t.congruences + (CongSpec("CgGNewU", "GNewU", 0),)
        return (
            kind,
            LangSpec(**{**lang_s.__dict__, "ctors": cs, "congruences": cgs}),
            LangSpec(**{**lang_t.__dict__, "ctors": ct, "congruences": cgt}),
        )
    if kind == "eq_pair":
        cs = lang_s.ctors + (CtorSpec("GEqA", (), s0_s), CtorSpec("GEqB", (), s0_s))
        ct = lang_t.ctors + (CtorSpec("GEqA", (), s0_t), CtorSpec("GEqB", (), s0_t))
        eqs = lang_s.equations + (EqSpec("GNewEq", (), (), PCon("GEqA", ()), PCon("GEqB", ())),)
        eqt = lang_t.equations + (EqSpec("GNewEq", (), (), PCon("GEqA", ()), PCon("GEqB", ())),)
        return (
            kind,
            LangSpec(**{**lang_s.__dict__, "ctors": cs, "equations": eqs}),
            LangSpec(**{**lang_t.__dict__, "ctors": ct, "equations": eqt}),
        )
    # judg_inf
    js = lang_s.judgments + (JudgDecl("gnew", (s0_s,)),)
    jt = lang_t.judgments + (JudgDecl("gnew", (s0_t,)),)
    infs = lang_s.inferences + (InferSpec("GNewInf", (), (), "gnew", (PCon(k0_s, ()),)),)
    inft = lang_t.inferences + (InferSpec("GNewInf", (), (), "gnew", (k0_t_pat,)),)
    return (
        kind,
        LangSpec(**{**lang_s.__dict__, "judgments": js, "inferences": infs}),
        LangSpec(**{**lang_t.__dict__, "judgments": jt, "inferences": inft}),
    )


# =============================================================================
# 5. RANDOM BASE LANGUAGE + ALL 9 RANDOM MAP FAMILIES
# =============================================================================

@dataclass
class MapCase:
    case_id: str
    family: str
    variant: str
    lang_s: LangSpec
    lang_t: LangSpec
    map_spec: MapSpec
    expected_sound_steps: bool
    expected_sound_paths: bool
    internal: InternalMode = "presentation"


def _rename_lang(lang: LangSpec, s_map: dict[str, str], c_rename: dict[str, str], j_map: dict[str, str]) -> LangSpec:
    def ms(s: Sort) -> Sort:
        if isinstance(s, str): return s_map.get(s, s)
        if isinstance(s, SortVar): return s
        if isinstance(s, SortApp): return SortApp(s_map.get(s.head, s.head), tuple(ms(a) for a in s.args))
        if isinstance(s, CollSort): return CollSort(s.kind, ms(s.elem))
        raise TypeError(s)

    def mp(p: Pat) -> Pat:
        if isinstance(p, (PVar, PBV, PHoasApp)): return p
        if isinstance(p, PLam): return PLam(p.binder_name, mp(p.body))
        if isinstance(p, PSubst): return PSubst(mp(p.body), mp(p.arg), p.use_subst_keyword)
        if isinstance(p, PCollLit): return PCollLit(p.kind, tuple(mp(e) for e in p.elems), p.rest_var)
        if isinstance(p, PCon): return PCon(c_rename.get(p.name, p.name), tuple(mp(a) for a in p.args))
        raise TypeError(p)

    def mpr(pr: Premise) -> Premise:
        if isinstance(pr, StepPrem): return StepPrem(mp(pr.lhs), mp(pr.rhs))
        if isinstance(pr, PathPrem): return PathPrem(mp(pr.lhs), mp(pr.rhs))
        if isinstance(pr, FreshPrem): return FreshPrem(pr.var, mp(pr.target))
        if isinstance(pr, ForAllPrem): return ForAllPrem(pr.coll_var, pr.elem_var, mpr(pr.body))
        if isinstance(pr, JudgPrem): return JudgPrem(j_map.get(pr.pred, pr.pred), tuple(mp(a) for a in pr.args))
        if isinstance(pr, FreshWithPrem):
            return FreshWithPrem(pr.var, ms(pr.sort), tuple(mpr(h) for h in pr.hyps), tuple(mpr(b) for b in pr.body))  # type: ignore[arg-type]
        raise TypeError(pr)

    new_sorts = tuple(s_map.get(s, s) for s in lang.sorts)
    new_psorts = tuple((s_map.get(h, h), ar) for h, ar in lang.param_sorts)
    new_ctors = []
    for c in lang.ctors:
        nps = []
        for p in c.params:
            if isinstance(p, PlainParam): nps.append(PlainParam(p.name, ms(p.sort)))
            elif isinstance(p, CollParam): nps.append(CollParam(p.name, p.kind, ms(p.elem_sort)))
            elif isinstance(p, BinderParam): nps.append(BinderParam(p.name, tuple(ms(b) for b in p.binder_sorts), ms(p.body_sort)))
        new_ctors.append(CtorSpec(
            c_rename.get(c.name, c.name), tuple(nps), ms(c.result_sort),
            type_params=c.type_params, coll_mode=c.coll_mode, flatten=c.flatten,
            unit=c_rename.get(c.unit, c.unit) if c.unit else None, owner_stage=c.owner_stage,
        ))
    new_judgs = tuple(JudgDecl(j_map.get(j.pred, j.pred), tuple(ms(x) for x in j.in_sorts), tuple(ms(x) for x in j.out_sorts)) for j in lang.judgments)
    new_infs = tuple(InferSpec(
        inf.name,
        tuple((vn, (ms(vt[0]), ms(vt[1])) if isinstance(vt, tuple) else ms(vt)) for vn, vt in inf.var_sorts),
        tuple(mpr(pr) for pr in inf.premises),
        j_map.get(inf.pred, inf.pred),
        tuple(mp(a) for a in inf.args),
        inf.decl_stage,
    ) for inf in lang.inferences)
    new_eqs = tuple(EqSpec(
        eq.name, tuple((vn, ms(vs)) for vn, vs in eq.var_sorts), tuple(mpr(pr) for pr in eq.premises),
        mp(eq.lhs), mp(eq.rhs), eq.type_params, eq.decl_stage,
    ) for eq in lang.equations)
    new_rws = tuple(RwSpec(
        rw.name,
        tuple((vn, (ms(vs[0]), ms(vs[1])) if isinstance(vs, tuple) else ms(vs)) for vn, vs in rw.var_sorts),
        tuple(mpr(pr) for pr in rw.premises),
        mp(rw.lhs), mp(rw.rhs), rw.type_params, rw.decl_stage,
    ) for rw in lang.rewrites)
    new_cgs = tuple(CongSpec(cg.name, c_rename.get(cg.ctor_name, cg.ctor_name), cg.slot_idx, cg.bare_coll_syntax, cg.decl_stage) for cg in lang.congruences)
    return LangSpec(
        name=lang.name + "_T", sorts=new_sorts, ctors=tuple(new_ctors), param_sorts=new_psorts,
        judgments=new_judgs, inferences=new_infs, equations=new_eqs, rewrites=new_rws, congruences=new_cgs,
    )


def gen_base_lang_for_maps(rng: random.Random, idx: int, *, force_feature: str | None = None) -> LangSpec:
    """Generate a crisp, clean random base language S suitable for functorial map testing."""
    sorts = ("S0", "S1")
    ctors: list[CtorSpec] = [
        CtorSpec("K0_0", (), "S0"),
        CtorSpec("K0_1", (), "S0"),
        CtorSpec("K0_2", (), "S0"),
        CtorSpec("K1_0", (), "S1"),
        CtorSpec("K1_1", (), "S1"),
        CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
        CtorSpec("P0", (PlainParam("x", "S0"), PlainParam("y", "S0")), "S0"),
    ]
    param_sorts: list[tuple[str, int]] = []
    judgments: list[JudgDecl] = []
    inferences: list[InferSpec] = []
    equations: list[EqSpec] = []
    rewrites: list[RwSpec] = []
    congs: list[CongSpec] = []

    use_poly = (force_feature == "poly") or (force_feature is None and rng.random() < 0.25)
    use_judg = (force_feature in ("judg", "cond")) or (force_feature is None and rng.random() < 0.55)
    use_fresh_with = (force_feature is None and use_judg and rng.random() < 0.30)
    use_coll = (force_feature == "coll") or (force_feature is None and rng.random() < 0.35)
    use_l1 = (force_feature == "l1") or (force_feature is None and not use_fresh_with and rng.random() < 0.35)
    use_l2 = (force_feature == "l2")
    use_bi = (force_feature == "bi")

    if use_poly:
        param_sorts.append(("BoxP", 1))
        ctors.append(CtorSpec("MkP", (PlainParam("x", SortVar("X")),), SortApp("BoxP", (SortVar("X"),)), type_params=("X",)))
        ctors.append(CtorSpec("UnP", (PlainParam("b", SortApp("BoxP", (SortVar("X"),))),), SortVar("X"), type_params=("X",)))
        rewrites.append(RwSpec("RwPolyBeta", (("x", SortVar("X")),), (),
                               PCon("UnP", (PCon("MkP", (PVar("x"),)),)), PVar("x"), type_params=("X",)))

    if use_l1:
        ctors.append(CtorSpec("L1", (BinderParam("b", ("S0",), "S0"),), "S0"))
        ctors.append(CtorSpec("Ap1", (PlainParam("f", "S0"), PlainParam("a", "S0")), "S0"))
        rewrites.append(RwSpec("RwBeta1", (("a", "S0"),), (),
                               PCon("Ap1", (PCon("L1", (PLam(None, PVar("body")),)), PVar("a"))),
                               PSubst(PVar("body"), PVar("a"))))
        if rng.random() < 0.5:
            congs.append(CongSpec("CgL1", "L1", 0))

    if use_l2:
        ctors.append(CtorSpec("L2", (BinderParam("f", ("S0", "S0"), "S0"),), "S0"))
        ctors.append(CtorSpec("Ap2", (PlainParam("g", "S0"), PlainParam("x", "S0"), PlainParam("y", "S0")), "S0"))
        rewrites.append(RwSpec("RwBeta2", (("a", "S0"), ("b", "S0")), (),
                               PCon("Ap2", (PCon("L2", (PVar("f"),)), PVar("a"), PVar("b"))),
                               PSubst(PSubst(PVar("f"), PVar("a"), True), PVar("b"), True)))

    if use_bi:
        ctors.append(CtorSpec("Bi", (BinderParam("a", ("S0",), "S0"), BinderParam("b", ("S0",), "S0")), "S0"))
        rewrites.append(RwSpec("UseBi", (), (),
                               PCon("Bi", (PLam(None, PVar("f")), PLam(None, PVar("g")))),
                               PCon("P0", (PSubst(PVar("f"), PCon("K0_0", ())), PSubst(PVar("g"), PCon("K0_1", ()))))))

    if use_coll:
        ck: CollKind = rng.choice(["bag", "set", "vec"])
        c_flat = rng.random() < 0.40
        c_unit = "K0_0" if (c_flat and rng.random() < 0.50) else None
        ctors.append(CtorSpec("C0", (CollParam("xs", ck, "S0"),), "S0", coll_mode="bare", flatten=c_flat, unit=c_unit))
        rewrites.append(RwSpec("RwColl", (("r", CollSort(ck, "S0")),), (),
                               PCollLit(ck, (PCon("K0_2", ()),), "r"),
                               PCollLit(ck, (PCon("K0_0", ()),), "r")))

    if use_fresh_with:
        ctors.append(CtorSpec("HLam", (PlainParam("t", "S1"), BinderParam("body", ("S0",), "S0")), "S0"))
        judgments.append(JudgDecl("hty", ("S0",), ("S1",)))
        inferences.append(InferSpec("HTyK0", (), (), "hty", (PCon("K0_0", ()), PCon("K1_0", ()))))
        inferences.append(InferSpec(
            "HTyLam", (("body", ("S0", "S0")), ("a", "S1"), ("b", "S1")),
            (FreshWithPrem("x", "S0", (JudgPrem("hty", (PVar("x"), PVar("a"))),), (JudgPrem("hty", (PHoasApp("body", "x"), PVar("b"))),)),),
            "hty", (PCon("HLam", (PVar("a"), PLam("x", PHoasApp("body", "x")))), PVar("b")),
        ))
        rewrites.append(RwSpec("RwByHTy", (("x", "S0"), ("t", "S1")), (JudgPrem("hty", (PVar("x"), PVar("t"))),),
                               PCon("U0", (PVar("x"),)), PCon("K0_2", ())))
    elif use_judg:
        judgments.append(JudgDecl("ok", ("S0",)))
        inferences.append(InferSpec("OkBase", (), (), "ok", (PCon("K0_0", ()),)))
        if rng.random() < 0.6:
            inferences.append(InferSpec("OkU", (("x", "S0"),), (JudgPrem("ok", (PVar("x"),)),), "ok", (PCon("U0", (PVar("x"),)),)))

    # Core rewrites & equations
    rewrites.append(RwSpec("RwStep", (), (), PCon("K0_1", ()), PCon("K0_0", ())))
    if rng.random() < 0.6:
        rewrites.append(RwSpec("RwProj", (("x", "S0"), ("y", "S0")), (), PCon("P0", (PVar("x"), PVar("y"))), PVar("x")))
    if use_judg and not use_fresh_with and rng.random() < 0.7:
        rewrites.append(RwSpec("RwByOk", (("x", "S0"),), (JudgPrem("ok", (PVar("x"),)),),
                               PCon("U0", (PVar("x"),)), PCon("K0_2", ())))
    if rng.random() < 0.55:
        congs.append(CongSpec("CgU0", "U0", 0))
    if rng.random() < 0.40 and not use_bi and not use_l2:
        equations.append(EqSpec("EqComm", (("x", "S0"), ("y", "S0")), (),
                                PCon("P0", (PVar("x"), PVar("y"))), PCon("P0", (PVar("y"), PVar("x")))))
    if rng.random() < 0.25 and not use_coll:
        equations.append(EqSpec("EqConst", (), (), PCon("K0_0", ()), PCon("K0_2", ())))

    return LangSpec(
        name=f"MapS_{idx}", sorts=sorts, ctors=tuple(ctors), param_sorts=tuple(param_sorts),
        judgments=tuple(judgments), inferences=tuple(inferences), equations=tuple(equations),
        rewrites=tuple(rewrites), congruences=tuple(congs),
    )


def gen_random_map_case(rng: random.Random, idx: int, family: str | None = None) -> MapCase:
    families = [
        "rename",
        "collapse_const",
        "ctor_to_term",
        "split_step",
        "drop_or_add_rule",
        "stronger_or_weaker_cond",
        "swap_binders",
        "send_type_and_name",
        "chain_rule_into_cond",
        "combo_multi",
        "trap_set_fresh_collapse",
        "trap_nonlinear_lhs",
        "trap_binder_wrap",
        "trap_forall_coll_kind",
    ]
    fam = family or families[idx % len(families)]
    cid = f"M{idx:04d}_{fam}"

    # 1. RENAME (sound bijection on sorts, ctors, judgments)
    if fam == "rename":
        lang_s = gen_base_lang_for_maps(rng, idx)
        s_map = {"S0": "T0", "S1": "T1"}
        if lang_s.param_sorts:
            s_map["BoxP"] = "BoxQ"
        c_ren = {c.name: f"R_{c.name}" for c in lang_s.ctors}
        j_map = {j.pred: f"r_{j.pred}" for j in lang_s.judgments}
        lang_t = _rename_lang(lang_s, s_map, c_ren, j_map)
        ctor_ops = {}
        for c in lang_s.ctors:
            if c.is_coll_ctor:
                # Collection ctors: map via variadic/named pattern or keep same name if bare
                continue
            pns = tuple(p.name for p in c.params)
            ctor_ops[c.name] = (pns, PCon(c_ren[c.name], tuple(PVar(pn) for pn in pns)))
        # Keep collection ctor name identical if present so bare literals stay clean
        if any(c.is_coll_ctor for c in lang_s.ctors):
            c_ren_fix = {k: (k if lang_s.ctor_map()[k].is_coll_ctor else v) for k, v in c_ren.items()}
            lang_t = _rename_lang(lang_s, s_map, c_ren_fix, j_map)
        m = MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map)
        return MapCase(cid, fam, "bijection", lang_s, lang_t, m, True, True)

    # 2. COLLAPSE_CONST (send two constants K0_1, K0_0 -> K0_0!)
    if fam == "collapse_const":
        lang_s = gen_base_lang_for_maps(rng, idx)
        variant = rng.choice(["collapse_path_only", "collapse_sound_with_selfloop", "collapse_unsound_drop_step"])
        # Map K0_1 -> K0_0! Then RwStep: K0_1 ~> K0_0 becomes K0_0 ~> K0_0!
        m = MapSpec(ctor_ops={"K0_1": ((), PCon("K0_0", ()))})
        if variant == "collapse_path_only":
            # T has NO K0_0 ~> K0_0: so K0_1 ~> K0_0 has 0-step path K0_0 ~>* K0_0 (VALID for paths, INVALID for steps!)
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T"})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, True)
        elif variant == "collapse_sound_with_selfloop":
            # T adds K0_0 ~> K0_0 so even single steps have image!
            rwt = lang_s.rewrites + (RwSpec("RwSelf", (), (), PCon("K0_0", ()), PCon("K0_0", ())),)
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rwt})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
        else:
            # Collapse K0_2 -> K0_0 while S has K0_1 ~> K0_0 and T drops RwStep (UNSOUND even for paths!)
            m2 = MapSpec(ctor_ops={"K0_2": ((), PCon("K0_0", ()))})
            rwt = tuple(r for r in lang_s.rewrites if r.name != "RwStep")
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rwt})
            return MapCase(cid, fam, variant, lang_s, lang_t, m2, False, False)

    # 3. CTOR_TO_TERM (replace constructor by a built term!)
    if fam == "ctor_to_term":
        # Clean base without OkU/RwByOk or with matching rules
        lang_s = LangSpec(
            name=f"MapS_{idx}", sorts=("S0", "S1"),
            ctors=(
                CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
                CtorSpec("P0", (PlainParam("x", "S0"), PlainParam("y", "S0")), "S0"),
            ),
            rewrites=(
                RwSpec("RwStep", (), (), PCon("K0_1", ()), PCon("K0_0", ())),
                RwSpec("RwU", (("x", "S0"),), (), PCon("U0", (PVar("x"),)), PVar("x")),
            ),
            congruences=(CongSpec("CgU0", "U0", 0),),
        )
        variant = rng.choice(["double_u_sound_paths", "double_u_unsound_no_cg", "u_to_p0_sound", "p0_swap_unsound"])
        if variant == "double_u_sound_paths":
            # Map U0(x) -> U0(U0(x)): RwU(U0(x) ~> x) becomes U0(U0(x)) ~> U0(x) ~> x (2 steps = VALID paths, INVALID steps!)
            # CgU0(U0(S) ~> U0(T)) becomes U0(U0(S)) ~> U0(U0(T)) (1 step via CgU0 twice!)
            m = MapSpec(ctor_ops={"U0": (("x",), PCon("U0", (PCon("U0", (PVar("x"),)),)))})
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T"})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, True)
        elif variant == "double_u_unsound_no_cg":
            # Same map U0(x) -> U0(U0(x)), but T drops CgU0 -> CgU0 image U0(U0(K0_1)) ~> U0(U0(K0_0)) still holds?
            # Wait: U0(U0(K0_1)) ~>* K0_0 by RwU twice + RwStep, NOT to U0(U0(K0_0))! So INVALID for both steps & paths!
            m = MapSpec(ctor_ops={"U0": (("x",), PCon("U0", (PCon("U0", (PVar("x"),)),)))})
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "congruences": ()})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, False)
        elif variant == "u_to_p0_sound":
            # Map U0(x) -> P0(x, K0_2); T has P0(x, y) ~> x and CgP0_0 -> VALID for BOTH steps & paths!
            m = MapSpec(ctor_ops={"U0": (("x",), PCon("P0", (PVar("x"), PCon("K0_2", ()))))})
            lang_t = LangSpec(
                name=lang_s.name + "_T", sorts=("S0", "S1"), ctors=lang_s.ctors,
                rewrites=(
                    RwSpec("RwStep", (), (), PCon("K0_1", ()), PCon("K0_0", ())),
                    RwSpec("RwP0", (("x", "S0"), ("y", "S0")), (), PCon("P0", (PVar("x"), PVar("y"))), PVar("x")),
                ),
                congruences=(CongSpec("CgP0", "P0", 0),),
            )
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
        else:
            # S has RwProj: P0(x, y) ~> x; map P0(x, y) -> P0(y, x); T keeps P0(x, y) ~> x -> image P0(y, x) ~> x FAILS!
            lang_s2 = LangSpec(
                name=f"MapS_{idx}", sorts=("S0", "S1"), ctors=lang_s.ctors,
                rewrites=(
                    RwSpec("RwStep", (), (), PCon("K0_1", ()), PCon("K0_0", ())),
                    RwSpec("RwProj", (("x", "S0"), ("y", "S0")), (), PCon("P0", (PVar("x"), PVar("y"))), PVar("x")),
                ),
            )
            m = MapSpec(ctor_ops={"P0": (("x", "y"), PCon("P0", (PVar("y"), PVar("x"))))})
            lang_t = LangSpec(**{**lang_s2.__dict__, "name": lang_s2.name + "_T"})
            return MapCase(cid, fam, variant, lang_s2, lang_t, m, False, False)

    # 4. SPLIT_STEP (split K0_1 ~> K0_0 into K0_1 ~> Mid ~> K0_0: INVALID steps, VALID paths!)
    if fam == "split_step":
        lang_s = gen_base_lang_for_maps(rng, idx)
        ct_t = lang_s.ctors + (CtorSpec("Mid", (), "S0"),)
        rws_t = tuple(r for r in lang_s.rewrites if r.name != "RwStep") + (
            RwSpec("RwStep1", (), (), PCon("K0_1", ()), PCon("Mid", ())),
            RwSpec("RwStep2", (), (), PCon("Mid", ()), PCon("K0_0", ())),
        )
        lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "ctors": ct_t, "rewrites": rws_t})
        return MapCase(cid, fam, "split_1_into_2", lang_s, lang_t, MapSpec(), False, True)

    # 5. DROP_OR_ADD_RULE
    if fam == "drop_or_add_rule":
        lang_s = gen_base_lang_for_maps(rng, idx)
        variant = rng.choice(["drop_rw", "drop_eq", "drop_cg", "drop_judg_inf", "add_rule"])
        if variant == "add_rule":
            ct_t = lang_s.ctors + (CtorSpec("ExtraA", (), "S0"), CtorSpec("ExtraB", (), "S0"))
            rws_t = lang_s.rewrites + (RwSpec("RwExtra", (), (), PCon("ExtraA", ()), PCon("ExtraB", ())),)
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "ctors": ct_t, "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), True, True)
        elif variant == "drop_eq" and lang_s.equations:
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "equations": lang_s.equations[1:]})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)
        elif variant == "drop_cg" and lang_s.congruences:
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "congruences": lang_s.congruences[1:]})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)
        elif variant == "drop_judg_inf" and lang_s.inferences:
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "inferences": ()})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)
        else:
            rws_t = tuple(r for r in lang_s.rewrites if r.name != "RwStep")
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rws_t})
            return MapCase(cid, fam, "drop_rw", lang_s, lang_t, MapSpec(), False, False)

    # 6. STRONGER_OR_WEAKER_COND
    if fam == "stronger_or_weaker_cond":
        lang_s = gen_base_lang_for_maps(rng, idx, force_feature="cond")
        variant = rng.choice(["stronger_add_ok", "weaker_drop_ok"])
        if variant == "weaker_drop_ok":
            # Ensure S has RwByOk and T drops the ok(x) premise -> SOUND!
            if not any(r.name == "RwByOk" for r in lang_s.rewrites):
                lang_s = LangSpec(**{**lang_s.__dict__, "rewrites": lang_s.rewrites + (
                    RwSpec("RwByOk", (("x", "S0"),), (JudgPrem("ok", (PVar("x"),)),), PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
                )})
            rws_t = tuple(
                RwSpec(r.name, r.var_sorts, (), r.lhs, r.rhs) if r.name == "RwByOk" else r
                for r in lang_s.rewrites
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), True, True)
        else:
            # S has unconditional U0(x) ~> K0_2; T adds ok(x) premise (fails on x=K0_2!) -> INVALID!
            rws_s = tuple(r for r in lang_s.rewrites if r.name != "RwByOk") + (
                RwSpec("RwU0", (("x", "S0"),), (), PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            )
            rws_t = tuple(r for r in lang_s.rewrites if r.name != "RwByOk") + (
                RwSpec("RwU0", (("x", "S0"),), (JudgPrem("ok", (PVar("x"),)),), PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            )
            lang_s = LangSpec(**{**lang_s.__dict__, "rewrites": rws_s})
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)

    # 7. SWAP_BINDERS (Bi binder-slot swap & L2/Ap2 binder-arg swap!)
    if fam == "swap_binders":
        variant = rng.choice(["bi_swap_sound", "bi_swap_unsound", "l2_swap_sound", "l2_swap_unsound"])
        if variant.startswith("bi_"):
            lang_s = gen_base_lang_for_maps(rng, idx, force_feature="bi")
            if variant == "bi_swap_sound":
                # T swaps Bi's UseBi slots to match Bi(b, a)!
                rws_t = tuple(
                    RwSpec("UseBi", (), (),
                           PCon("Bi", (PLam(None, PVar("g")), PLam(None, PVar("f")))),
                           PCon("P0", (PSubst(PVar("f"), PCon("K0_0", ())), PSubst(PVar("g"), PCon("K0_1", ())))))
                    if r.name == "UseBi" else r for r in lang_s.rewrites
                )
                lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rws_t})
                m = MapSpec(ctor_ops={"Bi": (("a", "b"), PCon("Bi", (PVar("b"), PVar("a"))))})
                return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
            else:
                # T keeps UseBi unswapped while map swaps Bi(a, b) -> Bi(b, a) -> INVALID!
                lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T"})
                m = MapSpec(ctor_ops={"Bi": (("a", "b"), PCon("Bi", (PVar("b"), PVar("a"))))})
                return MapCase(cid, fam, variant, lang_s, lang_t, m, False, False)
        else:
            lang_s = gen_base_lang_for_maps(rng, idx, force_feature="l2")
            rws_t = tuple(
                RwSpec("RwBeta2", (("a", "S0"), ("b", "S0")), (),
                       PCon("Ap2", (PCon("L2", (PVar("f"),)), PVar("a"), PVar("b"))),
                       PSubst(PSubst(PVar("f"), PVar("b"), True), PVar("a"), True))
                if r.name == "RwBeta2" else r for r in lang_s.rewrites
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "rewrites": rws_t})
            if variant == "l2_swap_sound":
                m = MapSpec(ctor_ops={"Ap2": (("g", "x", "y"), PCon("Ap2", (PVar("g"), PVar("y"), PVar("x"))))})
                return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
            else:
                return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)

    # 8. SEND_TYPE_AND_NAME (sort + explicit sort-ctor op: agreeing vs conflicting!)
    if fam == "send_type_and_name":
        lang_s = gen_base_lang_for_maps(rng, idx, force_feature="poly")
        s_map = {"S0": "T0", "S1": "T1", "BoxP": "BoxQ"}
        c_ren = {"K0_0": "Q0_0", "K0_1": "Q0_1", "K0_2": "Q0_2", "MkP": "PackP", "UnP": "OpenP"}
        j_map = {j.pred: f"t_{j.pred}" for j in lang_s.judgments}
        lang_t = _rename_lang(lang_s, s_map, c_ren, j_map)
        ctor_ops = {}
        for cn, rn in c_ren.items():
            c = lang_s.ctor_map()[cn]
            pns = tuple(p.name for p in c.params)
            ctor_ops[cn] = (pns, PCon(rn, tuple(PVar(pn) for pn in pns)))
        variant = rng.choice(["agree_plain_sort", "agree_param_explicit", "bad_param_formal", "conflict_sort_name"])
        if variant == "agree_plain_sort":
            m = MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map,
                        sort_ctor_ops={"S0": '"T0"()'}, has_sort_conflict=False)
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
        elif variant == "agree_param_explicit":
            # Uses the authored formal X of BoxP(X) -> must approve!
            m = MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map,
                        sort_ctor_ops={"S0": '"T0"()', "BoxP": '"BoxQ"(X)'}, has_sort_conflict=False)
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
        elif variant == "bad_param_formal":
            # Uses undeclared formal Y for BoxP(X)! Must be REFUSED!
            m = MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map,
                        sort_ctor_ops={"S0": '"T0"()', "BoxP": '"BoxQ"(Y)'}, has_sort_conflict=True)
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, False)
        else:
            # S0 maps to T0 in sorts, but to "T1"() as a sort constructor! Must be REFUSED!
            m = MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map,
                        sort_ctor_ops={"S0": '"T1"()'}, has_sort_conflict=True)
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, False)

    # 9. CHAIN_RULE_INTO_COND (rule 1 result feeds rule 2's condition!)
    if fam == "chain_rule_into_cond":
        lang_s = LangSpec(
            name=f"MapS_{idx}", sorts=("S0", "S1"),
            ctors=(
                CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
            ),
            rewrites=(
                RwSpec("Step1", (), (), PCon("K0_1", ()), PCon("K0_0", ())),
                RwSpec("Step2", (("x", "S0"),), (StepPrem(PVar("x"), PCon("K0_0", ())),),
                       PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            ),
        )
        variant = rng.choice(["chain_sound", "chain_split_paths_trap", "chain_path_prem_sound", "chain_eq_profile"])
        if variant == "chain_sound":
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T",
                                 "rewrites": lang_s.rewrites + (RwSpec("Extra", (), (), PCon("K0_2", ()), PCon("K0_0", ())),)})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), True, True)
        elif variant == "chain_split_paths_trap":
            # TRAP: split Step1 into K0_1 ~> Mid ~> K0_0, keep 1-step premise x ~> K0_0 in Step2!
            # U0(K0_1) ~> K0_2 in S has NO image in T even as a path! Must be REFUSED for BOTH steps & paths!
            ct_t = lang_s.ctors + (CtorSpec("Mid", (), "S0"),)
            rws_t = (
                RwSpec("Step1a", (), (), PCon("K0_1", ()), PCon("Mid", ())),
                RwSpec("Step1b", (), (), PCon("Mid", ()), PCon("K0_0", ())),
                RwSpec("Step2", (("x", "S0"),), (StepPrem(PVar("x"), PCon("K0_0", ())),),
                       PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "ctors": ct_t, "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)
        elif variant == "chain_path_prem_sound":
            # T splits Step1 AND relaxes Step2's premise to x ~>* K0_0 -> INVALID for steps, VALID for paths!
            ct_t = lang_s.ctors + (CtorSpec("Mid", (), "S0"),)
            rws_t = (
                RwSpec("Step1a", (), (), PCon("K0_1", ()), PCon("Mid", ())),
                RwSpec("Step1b", (), (), PCon("Mid", ()), PCon("K0_0", ())),
                RwSpec("Step2", (("x", "S0"),), (PathPrem(PVar("x"), PCon("K0_0", ())),),
                       PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "ctors": ct_t, "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, True)
        else:
            # chain_eq_profile: T equates K0_1 = Alias and Alias ~> K0_0 (SOUND under internal=equational, INVALID under presentation!)
            ct_t = lang_s.ctors + (CtorSpec("Alias", (), "S0"),)
            eqs_t = (EqSpec("EqAlias", (), (), PCon("K0_1", ()), PCon("Alias", ())),)
            rws_t = (
                RwSpec("Step1", (), (), PCon("Alias", ()), PCon("K0_0", ())),
                RwSpec("Step2", (("x", "S0"),), (StepPrem(PVar("x"), PCon("K0_0", ())),),
                       PCon("U0", (PVar("x"),)), PCon("K0_2", ())),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "ctors": ct_t, "equations": eqs_t, "rewrites": rws_t})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), True, True, internal="equational")

    # 10. COMBO_MULTI (combine rename + split/collapse/weaken/drop/add simultaneously!)
    if fam == "combo_multi":
        lang_s = gen_base_lang_for_maps(rng, idx)
        s_map = {"S0": "V0", "S1": "V1"}
        if lang_s.param_sorts:
            s_map["BoxP"] = "BoxV"
        c_ren = {c.name: (c.name if c.is_coll_ctor else f"M_{c.name}") for c in lang_s.ctors}
        j_map = {j.pred: f"m_{j.pred}" for j in lang_s.judgments}
        lang_t = _rename_lang(lang_s, s_map, c_ren, j_map)
        ctor_ops = {
            c.name: (tuple(p.name for p in c.params), PCon(c_ren[c.name], tuple(PVar(p.name) for p in c.params)))
            for c in lang_s.ctors if not c.is_coll_ctor
        }
        sub = rng.choice(["ren_split_add", "ren_collapse_drop", "ren_weaken_add", "ren_drop_eq_or_rw"])
        if sub == "ren_split_add":
            # Rename + split RwStep into 2 steps + add Extra rule -> INVALID steps, VALID paths!
            ct_t = lang_t.ctors + (CtorSpec("VMid", (), "V0"), CtorSpec("VEx", (), "V0"))
            rws_t = tuple(r for r in lang_t.rewrites if r.name != "RwStep") + (
                RwSpec("RwS1", (), (), PCon("M_K0_1", ()), PCon("VMid", ())),
                RwSpec("RwS2", (), (), PCon("VMid", ()), PCon("M_K0_0", ())),
                RwSpec("RwEx", (), (), PCon("VEx", ()), PCon("M_K0_0", ())),
            )
            lang_t = LangSpec(**{**lang_t.__dict__, "ctors": ct_t, "rewrites": rws_t})
            return MapCase(cid, fam, sub, lang_s, lang_t, MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map), False, True)
        elif sub == "ren_collapse_drop":
            # Rename + collapse K0_1 -> M_K0_0 (0-step path!) + add Extra -> INVALID steps, VALID paths!
            ctor_ops["K0_1"] = ((), PCon("M_K0_0", ()))
            return MapCase(cid, fam, sub, lang_s, lang_t, MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map), False, True)
        elif sub == "ren_weaken_add":
            # Rename + drop premise from RwByOk/RwByHTy + add extra constant/rule -> VALID for BOTH!
            rws_t = tuple(
                RwSpec(r.name, r.var_sorts, (), r.lhs, r.rhs) if r.name in ("RwByOk", "RwByHTy") else r
                for r in lang_t.rewrites
            )
            lang_t = LangSpec(**{**lang_t.__dict__, "rewrites": rws_t})
            return MapCase(cid, fam, sub, lang_s, lang_t, MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map), True, True)
        else:
            # Rename + drop RwStep (or EqComm if present) -> INVALID for BOTH!
            if lang_t.equations:
                lang_t = LangSpec(**{**lang_t.__dict__, "equations": lang_t.equations[1:]})
            else:
                lang_t = LangSpec(**{**lang_t.__dict__, "rewrites": tuple(r for r in lang_t.rewrites if r.name != "RwStep")})
            return MapCase(cid, fam, sub, lang_s, lang_t, MapSpec(sort_map=s_map, ctor_ops=ctor_ops, judg_map=j_map), False, False)

    # 11. TRAP A: HashSet / Freshness collapse under non-injective map (K0_1 -> K0_0)!
    if fam == "trap_set_fresh_collapse":
        variant = rng.choice(["set_two_collapse_unsound", "set_two_collapse_sound", "fresh_strengthen_unsound"])
        if variant == "set_two_collapse_unsound":
            # S has #{K0_0, K0_1} ~> K0_2; map sends K0_1 -> K0_0; T only fires on #{K0_0, K0_1}, NOT #{K0_0}! -> INVALID!
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",),
                ctors=(
                    CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                    CtorSpec("S", (CollParam("xs", "set", "S0"),), "S0", coll_mode="bare"),
                ),
                rewrites=(RwSpec("RwPairSet", (), (), PCollLit("set", (PCon("K0_0", ()), PCon("K0_1", ()))), PCon("K0_2", ())),),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T"})
            m = MapSpec(ctor_ops={"K0_1": ((), PCon("K0_0", ()))})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, False, False)
        elif variant == "set_two_collapse_sound":
            # Same collapse K0_1 -> K0_0, but T has #{K0_0} ~> K0_2 -> SOUND!
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",),
                ctors=(
                    CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                    CtorSpec("S", (CollParam("xs", "set", "S0"),), "S0", coll_mode="bare"),
                ),
                rewrites=(RwSpec("RwPairSet", (), (), PCollLit("set", (PCon("K0_0", ()), PCon("K0_1", ()))), PCon("K0_2", ())),),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T",
                                 "rewrites": (RwSpec("RwOneSet", (), (), PCollLit("set", (PCon("K0_0", ()),)), PCon("K0_2", ())),)})
            m = MapSpec(ctor_ops={"K0_1": ((), PCon("K0_0", ()))})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)
        else:
            # S has unconditional P0(x, y) ~> K0_2 under L1; T adds x # y freshness guard -> INVALID!
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",),
                ctors=(
                    CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                    CtorSpec("P0", (PlainParam("x", "S0"), PlainParam("y", "S0")), "S0"),
                    CtorSpec("L1", (BinderParam("b", ("S0",), "S0"),), "S0"),
                ),
                rewrites=(RwSpec("RwP", (("x", "S0"), ("y", "S0")), (), PCon("P0", (PVar("x"), PVar("y"))), PCon("K0_2", ())),),
                congruences=(CongSpec("CgL1", "L1", 0),),
            )
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T",
                                 "rewrites": (RwSpec("RwP", (("x", "S0"), ("y", "S0")), (FreshPrem("x", PVar("y")),),
                                                     PCon("P0", (PVar("x"), PVar("y"))), PCon("K0_2", ())),)})
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)

    # 12. TRAP B: Non-linear LHS (P0(x, x) vs P0(x, y))!
    if fam == "trap_nonlinear_lhs":
        variant = rng.choice(["nonlinear_strengthen_unsound", "nonlinear_collapse_sound"])
        base_ctors = (
            CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
            CtorSpec("P0", (PlainParam("x", "S0"), PlainParam("y", "S0")), "S0"),
        )
        if variant == "nonlinear_strengthen_unsound":
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",), ctors=base_ctors,
                rewrites=(RwSpec("RwLin", (("x", "S0"), ("y", "S0")), (), PCon("P0", (PVar("x"), PVar("y"))), PCon("K0_2", ())),),
            )
            lang_t = LangSpec(
                name=f"MapS_{idx}_T", sorts=("S0",), ctors=base_ctors,
                rewrites=(RwSpec("RwNonLin", (("x", "S0"),), (), PCon("P0", (PVar("x"), PVar("x"))), PCon("K0_2", ())),),
            )
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)
        else:
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",), ctors=base_ctors,
                rewrites=(RwSpec("RwPair", (), (), PCon("P0", (PCon("K0_0", ()), PCon("K0_1", ()))), PCon("K0_2", ())),),
            )
            lang_t = LangSpec(
                name=f"MapS_{idx}_T", sorts=("S0",), ctors=base_ctors,
                rewrites=(RwSpec("RwNonLin", (("x", "S0"),), (), PCon("P0", (PVar("x"), PVar("x"))), PCon("K0_2", ())),),
            )
            m = MapSpec(ctor_ops={"K0_1": ((), PCon("K0_0", ()))})
            return MapCase(cid, fam, variant, lang_s, lang_t, m, True, True)

    # 13. TRAP C: Binder ctor replaced by compound term (L1 -> U0(L1(b))) with/without CgU0 + fresh/with strengthen!
    if fam == "trap_binder_wrap":
        variant = rng.choice(["l1_wrap_no_cg_unsound", "l1_wrap_with_cg_sound", "fresh_with_strengthen_unsound"])
        if variant.startswith("l1_wrap"):
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",),
                ctors=(
                    CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"),
                    CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
                    CtorSpec("L1", (BinderParam("b", ("S0",), "S0"),), "S0"),
                ),
                rewrites=(RwSpec("RwStep", (), (), PCon("K0_1", ()), PCon("K0_0", ())),),
                congruences=(CongSpec("CgL1", "L1", 0),),
            )
            cgs_t = (CongSpec("CgL1", "L1", 0), CongSpec("CgU0", "U0", 0)) if variant == "l1_wrap_with_cg_sound" else (CongSpec("CgL1", "L1", 0),)
            lang_t = LangSpec(**{**lang_s.__dict__, "name": lang_s.name + "_T", "congruences": cgs_t})
            m = MapSpec(ctor_ops={"L1": (("b",), PCon("U0", (PCon("L1", (PVar("b"),)),)))})
            ok = (variant == "l1_wrap_with_cg_sound")
            return MapCase(cid, fam, variant, lang_s, lang_t, m, ok, ok)
        else:
            # S has HLam + HTyLam (fresh x with hty(x,a) in {hty(?body[x],b)}); T strengthens HTyLam with ok(a) (fails on K1_1!)
            base_ctors = (
                CtorSpec("K0_0", (), "S0"), CtorSpec("K0_2", (), "S0"),
                CtorSpec("K1_0", (), "S1"), CtorSpec("K1_1", (), "S1"),
                CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
                CtorSpec("HLam", (PlainParam("t", "S1"), BinderParam("body", ("S0",), "S0")), "S0"),
            )
            judgs = (JudgDecl("ok1", ("S1",)), JudgDecl("hty", ("S0",), ("S1",)))
            infs_s = (
                InferSpec("Ok1Base", (), (), "ok1", (PCon("K1_0", ()),)),
                InferSpec("HTyK0", (), (), "hty", (PCon("K0_0", ()), PCon("K1_0", ()))),
                InferSpec("HTyLam", (("body", ("S0", "S0")), ("a", "S1"), ("b", "S1")),
                          (FreshWithPrem("x", "S0", (JudgPrem("hty", (PVar("x"), PVar("a"))),), (JudgPrem("hty", (PHoasApp("body", "x"), PVar("b"))),)),),
                          "hty", (PCon("HLam", (PVar("a"), PLam("x", PHoasApp("body", "x")))), PVar("b"))),
            )
            infs_t = (
                InferSpec("Ok1Base", (), (), "ok1", (PCon("K1_0", ()),)),
                InferSpec("HTyK0", (), (), "hty", (PCon("K0_0", ()), PCon("K1_0", ()))),
                InferSpec("HTyLam", (("body", ("S0", "S0")), ("a", "S1"), ("b", "S1")),
                          (JudgPrem("ok1", (PVar("a"),)),
                           FreshWithPrem("x", "S0", (JudgPrem("hty", (PVar("x"), PVar("a"))),), (JudgPrem("hty", (PHoasApp("body", "x"), PVar("b"))),))),
                          "hty", (PCon("HLam", (PVar("a"), PLam("x", PHoasApp("body", "x")))), PVar("b"))),
            )
            rws = (RwSpec("RwByHTy", (("x", "S0"), ("t", "S1")), (JudgPrem("hty", (PVar("x"), PVar("t"))),),
                          PCon("U0", (PVar("x"),)), PCon("K0_2", ())),)
            lang_s = LangSpec(name=f"MapS_{idx}", sorts=("S0", "S1"), ctors=base_ctors, judgments=judgs, inferences=infs_s, rewrites=rws)
            lang_t = LangSpec(name=f"MapS_{idx}_T", sorts=("S0", "S1"), ctors=base_ctors, judgments=judgs, inferences=infs_t, rewrites=rws)
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)

    # 14. TRAP D: forAll(xs, x, x ~> K0_0) split-step paths trap + Bag->Vec congruence trap!
    if fam == "trap_forall_coll_kind":
        variant = rng.choice(["forall_step_split_paths_trap", "forall_path_split_sound", "bag_cong_to_vec_unsound"])
        if variant.startswith("forall_"):
            base_ctors = (
                CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"), CtorSpec("K0_2", (), "S0"),
                CtorSpec("U0", (PlainParam("x", "S0"),), "S0"),
                CtorSpec("C0", (CollParam("xs", "bag", "S0"),), "S0", coll_mode="wrapped"),
            )
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",), ctors=base_ctors,
                rewrites=(
                    RwSpec("Step1", (), (), PCon("K0_1", ()), PCon("K0_0", ())),
                    RwSpec("RwAll", (("xs", CollSort("bag", "S0")),), (ForAllPrem("xs", "x", StepPrem(PVar("x"), PCon("K0_0", ()))),),
                           PCon("U0", (PCon("C0", (PCollLit("bag", (), "xs"),)),)), PCon("K0_2", ())),
                ),
            )
            ct_t = base_ctors + (CtorSpec("Mid", (), "S0"),)
            prem_t = StepPrem(PVar("x"), PCon("K0_0", ())) if variant == "forall_step_split_paths_trap" else PathPrem(PVar("x"), PCon("K0_0", ()))
            lang_t = LangSpec(
                name=f"MapS_{idx}_T", sorts=("S0",), ctors=ct_t,
                rewrites=(
                    RwSpec("Step1a", (), (), PCon("K0_1", ()), PCon("Mid", ())),
                    RwSpec("Step1b", (), (), PCon("Mid", ()), PCon("K0_0", ())),
                    RwSpec("RwAll", (("xs", CollSort("bag", "S0")),), (ForAllPrem("xs", "x", prem_t),),
                           PCon("U0", (PCon("C0", (PCollLit("bag", (), "xs"),)),)), PCon("K0_2", ())),
                ),
            )
            ok_p = (variant == "forall_path_split_sound")
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, ok_p)
        else:
            # Bag CgC0 (any position) vs Vec CgC0 (head position only!) -> INVALID!
            lang_s = LangSpec(
                name=f"MapS_{idx}", sorts=("S0",),
                ctors=(CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"),
                       CtorSpec("C0", (CollParam("xs", "bag", "S0"),), "S0", coll_mode="bare")),
                rewrites=(RwSpec("Step1", (), (), PCon("K0_1", ()), PCon("K0_0", ())),),
                congruences=(CongSpec("CgC0", "C0", 0, bare_coll_syntax=True),),
            )
            lang_t = LangSpec(
                name=f"MapS_{idx}_T", sorts=("S0",),
                ctors=(CtorSpec("K0_0", (), "S0"), CtorSpec("K0_1", (), "S0"),
                       CtorSpec("C0", (CollParam("xs", "vec", "S0"),), "S0", coll_mode="bare")),
                rewrites=(RwSpec("Step1", (), (), PCon("K0_1", ()), PCon("K0_0", ())),),
                congruences=(CongSpec("CgC0", "C0", 0, bare_coll_syntax=True),),
            )
            return MapCase(cid, fam, variant, lang_s, lang_t, MapSpec(), False, False)

    raise ValueError(fam)


# =============================================================================
# 6. SINGLE MAP CASE EVALUATOR (APPROVAL + JUDGE + CARRIED MODAL + GROWTH!)
# =============================================================================

@dataclass
class MapEvalResult:
    case: MapCase
    steps_status: str = ""          # CLEAN_APPROVED / CLEAN_REFUSED / FALSE_APPROVAL / HELD_BACK / ERR
    paths_status: str = ""
    steps_reason: str = ""
    paths_reason: str = ""
    false_approvals: list[str] = field(default_factory=list)
    held_backs: list[tuple[str, str]] = field(default_factory=list)  # (mode, reason)
    carried_checks: int = 0
    carried_mismatches: list[str] = field(default_factory=list)
    growth_checks: int = 0
    growth_broken: list[str] = field(default_factory=list)
    judge_checks: int = 0


def eval_map_case(case: MapCase, work: Path, rng_seed: int) -> MapEvalResult:
    res = MapEvalResult(case)
    rng = random.Random(rng_seed)
    mod_p = work / f"{case.case_id}.module"
    mf = json.dumps(str(mod_p))
    m_sexpr = print_interpret_sexpr(case.map_spec)
    prof = f"internal={case.internal},budget=40000" if case.internal != "presentation" else "budget=40000"

    # Also build grown S_Grown, T_Grown in the SAME module so growth is tested in one clean pass!
    grow_kind, lang_sg, lang_tg = make_growth_pair(rng, case.lang_s, case.lang_t, case.map_spec)
    mod_p.write_text(print_pair_module(case.case_id, [
        ("S", case.lang_s), ("T", case.lang_t), ("SG", lang_sg), ("TG", lang_tg),
    ]))

    # 1. Ask CeTTa for approval in BOTH steps and paths (+ grown copies!)
    drv = work / f"{case.case_id}_check.metta"
    drv.write_text(f'''!(import! &self {json.dumps(str(LIB_MODAL))})
(= (m:f) {m_sexpr})
!(RES "app:steps" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "T") LNil (m:f) {json.dumps(prof)}))
!(RES "app:paths" (gslt:check-transform-map-in paths ({mf} "S") ({mf} "T") LNil (m:f) {json.dumps(prof)}))
!(RES "grow:steps" (gslt:check-transform-map-in steps ({mf} "SG") ({mf} "TG") LNil (m:f) {json.dumps(prof)}))
!(RES "grow:paths" (gslt:check-transform-map-in paths ({mf} "SG") ({mf} "TG") LNil (m:f) {json.dumps(prof)}))
''')
    got = run_cetta_driver(drv, timeout=45)
    if "__ERR__" in got:
        res.steps_status = res.paths_status = f"ERR:{got['__ERR__']}"
        return res

    app_s = is_approved(got.get("app:steps", ""))
    app_p = is_approved(got.get("app:paths", ""))
    grow_s = is_approved(got.get("grow:steps", ""))
    grow_p = is_approved(got.get("grow:paths", ""))

    # 2. Independently judge BOTH steps and paths using RefCalc on all ground terms up to size <= 4!
    for mode, app_flag, exp_sound, grow_flag in (
        ("steps", app_s, case.expected_sound_steps, grow_s),
        ("paths", app_p, case.expected_sound_paths, grow_p),
    ):
        raw_val = got.get(f"app:{mode}", "")
        jr = judge_map(case.lang_s, case.lang_t, case.map_spec, mode=mode, internal=case.internal, max_size=4)
        res.judge_checks += jr.checked_steps + jr.checked_eqs + jr.checked_judgs
        if app_flag:
            if jr.missing_images:
                st = "FALSE_APPROVAL"
                res.false_approvals.append(f"[{case.case_id} {case.variant} {mode}] FALSE APPROVAL: {jr.missing_images[0]}")
            else:
                st = "CLEAN_APPROVED"
            # Check growth survival!
            res.growth_checks += 1
            if not grow_flag:
                g_reason = refusal_reason(got.get(f"grow:{mode}", ""))
                res.growth_broken.append(
                    f"[{case.case_id} {case.variant} {mode}] GROWTH_BROKEN after +{grow_kind}: {g_reason}"
                )
        else:
            reason = refusal_reason(raw_val)
            if exp_sound and not jr.missing_images:
                st = "HELD_BACK"
                res.held_backs.append((f"{case.family}/{case.variant}/{mode}", reason))
            else:
                st = "CLEAN_REFUSED"
        if mode == "steps":
            res.steps_status, res.steps_reason = st, refusal_reason(raw_val)
        else:
            res.paths_status, res.paths_reason = st, refusal_reason(raw_val)

    # 3. Carried modal answers (for steps-approved maps under presentation mode!)
    if app_s and case.internal == "presentation" and not case.map_spec.has_sort_conflict:
        rc_s = RefCalc(case.lang_s)
        terms_s0 = enumerate_ground_terms(case.lang_s, max_size=3, per_sort_cap=12).get("S0", [])
        # Pick up to 2 terms: 1 stepping term + 1 normal/other term
        chosen: list[tuple[Term, Term | None]] = []
        for t in terms_s0:
            succs, _ = rc_s.successors("S0", t, internal="presentation")
            if succs and len(chosen) == 0:
                chosen.append((t, next(iter(succs.values()))))
            elif not succs and len(chosen) < 2:
                chosen.append((t, None))
            if len(chosen) >= 2:
                break
        if chosen:
            ts0 = sort_to_tcalc(map_sort(case.map_spec, "S0"))
            cmds = [f'!(import! &self {json.dumps(str(LIB_MODAL))})', f'(= (m:f) {m_sexpr})']
            tags: list[str] = []
            for ci, (t, tgt) in enumerate(chosen):
                t_s = term_to_tcalc(case.lang_s, t)
                ft_s = term_to_tcalc(case.lang_t, map_term(case.lang_s, case.lang_t, case.map_spec, t))
                if tgt is not None:
                    tgt_s = term_to_tcalc(case.lang_s, tgt)
                    ftgt_s = term_to_tcalc(case.lang_t, map_term(case.lang_s, case.lang_t, case.map_spec, tgt))
                    pairs_f = [
                        (f"c{ci}_dia", f'(dia (is (point "S0" {tgt_s})))', f'(dia (is (point {ts0} {ftgt_s})))'),
                        (f"c{ci}_box", f'(box (is (point "S0" {tgt_s})))', f'(box (is (point {ts0} {ftgt_s})))'),
                    ]
                else:
                    pairs_f = [
                        (f"c{ci}_nf", '(box (not (dia top)))', '(box (not (dia top)))'),
                    ]
                for tag, form_s, form_t in pairs_f:
                    tags.append(tag)
                    cmds.append(
                        f'!(let $ms (gslt:observe-transform-modal declared (at (stage {mf} "S") "S0" {t_s}) {form_s} LNil 20000) '
                        f'(let $tr (gslt:transport-transform-modal (via (to (stage {mf} "T") (m:f))) declared (at (stage {mf} "S") "S0" {t_s}) {form_s} $ms LNil 20000) '
                        f'(let $mt (gslt:observe-transform-modal declared (at (stage {mf} "T") {ts0} {ft_s}) {form_t} LNil 20000) '
                        f'(let $_ (RES "{tag}:tr" $tr) (RES "{tag}:mt" $mt)))))'
                    )
            mdrv = work / f"{case.case_id}_modal.metta"
            mdrv.write_text("\n".join(cmds) + "\n")
            mgot = run_cetta_driver(mdrv, timeout=45)
            for tag in tags:
                tr_s = modal_sign(mgot.get(f"{tag}:tr", ""))
                mt_s = modal_sign(mgot.get(f"{tag}:mt", ""))
                res.carried_checks += 1
                if (tr_s == "yes" and mt_s == "no") or (tr_s == "no" and mt_s == "yes"):
                    res.carried_mismatches.append(
                        f"[{case.case_id} {case.variant} {tag}] CARRIED_MISMATCH: transport={tr_s}, direct_T={mt_s} "
                        f"(raw_tr={mgot.get(f'{tag}:tr', '')[:80]})"
                    )

    return res


# =============================================================================
# 7. SELF-TEST (ALL 9 MAP FAMILIES) & LARGE-SCALE RANDOM MAPS FUZZER
# =============================================================================

def run_selftest(work_root: Path | None = None) -> int:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_maps_st_") if work_root is None else None
    try:
        work = (Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)) / "selftest"
        if work.exists(): shutil.rmtree(work)
        work.mkdir(parents=True, exist_ok=True)
        rng = random.Random(20261216)
        t0 = time.perf_counter()
        families = [
            "rename", "collapse_const", "ctor_to_term", "split_step",
            "drop_or_add_rule", "stronger_or_weaker_cond", "swap_binders",
            "send_type_and_name", "chain_rule_into_cond",
        ]
        cases = [gen_random_map_case(rng, i, family=f) for i, f in enumerate(families * 2)]
        fa = hb = cm = gb = 0
        for i, c in enumerate(cases):
            sw = work / c.case_id; sw.mkdir(parents=True, exist_ok=True)
            r = eval_map_case(c, sw, rng_seed=9000 + i)
            fa += len(r.false_approvals); hb += len(r.held_backs)
            cm += len(r.carried_mismatches); gb += len(r.growth_broken)
            print(
                f"  {c.case_id:28s} ({c.variant:24s}): steps={r.steps_status:14s} paths={r.paths_status:14s} "
                f"judge={r.judge_checks:4d} carry={r.carried_checks} grow={r.growth_checks}"
            )
            for msg in r.false_approvals + r.carried_mismatches + r.growth_broken:
                print(f"    [ALERT] {msg}")
            for tag, reason in r.held_backs:
                print(f"    [HELD_BACK] {tag}: {reason}")
        print(f"MAP SELF-TEST ({time.perf_counter()-t0:.1f}s): cases={len(cases)}, FALSE_APPROVAL={fa}, CARRIED_MISMATCH={cm}, GROWTH_BROKEN={gb}, HELD_BACK={hb}")
        return 1 if (fa or cm or gb or hb) else 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def run_fuzz_maps(
    count: int = 280,
    seed: int = 2030,
    jobs: int = 4,
    work_root: Path | None = None,
    quiet: bool = False,
) -> tuple[int, dict[str, int]]:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_maps_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"fuzz_maps_s{seed}_n{count}"
        if work.exists(): shutil.rmtree(work)
        work.mkdir(parents=True, exist_ok=True)
        shrunk_fa = base_work / "shrunk_false_approvals"
        shrunk_grow = base_work / "shrunk_growth_broken"
        shrunk_carry = base_work / "shrunk_carried_mismatch"

        rng = random.Random(seed)
        t0 = time.perf_counter()
        cases = [gen_random_map_case(rng, i) for i in range(count)]

        def worker(item):
            i, c = item
            sw = work / c.case_id; sw.mkdir(parents=True, exist_ok=True)
            r = eval_map_case(c, sw, rng_seed=seed * 1000 + i)
            if r.false_approvals:
                shrunk_fa.mkdir(parents=True, exist_ok=True)
                shutil.copy2(sw / f"{c.case_id}.module", shrunk_fa / f"s{seed}_{c.case_id}.module")
                (shrunk_fa / f"s{seed}_{c.case_id}.txt").write_text(
                    f"map: {print_interpret_sexpr(c.map_spec)}\ninternal: {c.internal}\nvariant: {c.variant}\n"
                    + "\n".join(r.false_approvals) + "\n"
                )
            if r.growth_broken:
                shrunk_grow.mkdir(parents=True, exist_ok=True)
                shutil.copy2(sw / f"{c.case_id}.module", shrunk_grow / f"s{seed}_{c.case_id}.module")
                (shrunk_grow / f"s{seed}_{c.case_id}.txt").write_text(
                    f"map: {print_interpret_sexpr(c.map_spec)}\ninternal: {c.internal}\nvariant: {c.variant}\n"
                    + "\n".join(r.growth_broken) + "\n"
                )
            if r.carried_mismatches:
                shrunk_carry.mkdir(parents=True, exist_ok=True)
                shutil.copy2(sw / f"{c.case_id}.module", shrunk_carry / f"s{seed}_{c.case_id}.module")
                (shrunk_carry / f"s{seed}_{c.case_id}.txt").write_text(
                    f"map: {print_interpret_sexpr(c.map_spec)}\ninternal: {c.internal}\nvariant: {c.variant}\n"
                    + "\n".join(r.carried_mismatches) + "\n"
                )
            if not (r.false_approvals or r.growth_broken or r.carried_mismatches):
                shutil.rmtree(sw, ignore_errors=True)
            return r

        results: list[MapEvalResult] = []
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for k, r in enumerate(pool.map(worker, enumerate(cases)), 1):
                results.append(r)
                if not quiet and (k % 60 == 0 or k == count):
                    fa = sum(len(x.false_approvals) for x in results)
                    cm = sum(len(x.carried_mismatches) for x in results)
                    gb = sum(len(x.growth_broken) for x in results)
                    hb = sum(len(x.held_backs) for x in results)
                    print(f"  [maps progress {k}/{count} ({time.perf_counter()-t0:.1f}s): FALSE_APPROVAL={fa}, CARRIED_MISMATCH={cm}, GROWTH_BROKEN={gb}, HELD_BACK={hb}]")

        tot_judge = sum(r.judge_checks for r in results)
        tot_carry = sum(r.carried_checks for r in results)
        tot_grow = sum(r.growth_checks for r in results)
        all_fa = [m for r in results for m in r.false_approvals]
        all_cm = [m for r in results for m in r.carried_mismatches]
        all_gb = [m for r in results for m in r.growth_broken]
        hb_counts = Counter((tag, reason) for r in results for tag, reason in r.held_backs)
        by_fam_app_s = Counter(r.case.family for r in results if r.steps_status == "CLEAN_APPROVED")
        by_fam_app_p = Counter(r.case.family for r in results if r.paths_status == "CLEAN_APPROVED")
        by_fam_ref_s = Counter(r.case.family for r in results if r.steps_status == "CLEAN_REFUSED")
        by_fam_ref_p = Counter(r.case.family for r in results if r.paths_status == "CLEAN_REFUSED")
        errs = [r for r in results if r.steps_status.startswith("ERR:")]

        dt = time.perf_counter() - t0
        if not quiet:
            print(f"\n=== RANDOM MAPS FUZZ ({count} maps = {2*count} approvals, seed={seed}, {dt:.1f}s) ===")
            print(f"  Independent judge checks : {tot_judge} (steps + eqs + judgs across all ground terms <= size 4)")
            print(f"  Carried modal checks     : {tot_carry}")
            print(f"  Growth survival checks   : {tot_grow}")
            print(f"  Errors/timeouts          : {len(errs)}")
            print(f"  FALSE APPROVALS          : {len(all_fa)}")
            print(f"  CARRIED MISMATCHES       : {len(all_cm)}")
            print(f"  GROWTH BROKEN            : {len(all_gb)}")
            print(f"  HELD BACK (total)        : {sum(hb_counts.values())}")
            print("  Per-family summary (clean approved / clean refused):")
            for fam in sorted({r.case.family for r in results}):
                print(f"    {fam:24s}: steps_app={by_fam_app_s[fam]:3d}, steps_ref={by_fam_ref_s[fam]:3d} | paths_app={by_fam_app_p[fam]:3d}, paths_ref={by_fam_ref_p[fam]:3d}")
            if hb_counts:
                print("  HELD BACK breakdown (family/variant/mode -> reason):")
                for (tag, reason), cnt in hb_counts.most_common(25):
                    print(f"    {cnt:3d}x  {tag:46s} -> {reason}")
        for msg in all_fa[:15]:
            print(f"  [FALSE APPROVAL] {msg}")
        for msg in all_cm[:15]:
            print(f"  [CARRIED MISMATCH] {msg}")
        for msg in all_gb[:15]:
            print(f"  [GROWTH BROKEN] {msg}")
        if not (all_fa or all_cm or all_gb):
            shutil.rmtree(work, ignore_errors=True)
        bad = len(errs) + len(all_fa) + len(all_cm) + len(all_gb) + sum(hb_counts.values())
        summary = {
            "maps": count, "approvals": 2 * count, "judge_checks": tot_judge,
            "carried_checks": tot_carry, "growth_checks": tot_grow,
            "errors": len(errs), "false_approvals": len(all_fa),
            "carried_mismatches": len(all_cm), "growth_broken": len(all_gb),
            "held_back": sum(hb_counts.values()),
        }
        return (1 if bad else 0), summary
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


# =============================================================================
# 8. RANDOM EVENT MAPS (EXPLICIT TARGET-RULE SELECTION & PROOF POSITIONS)
# =============================================================================

def _build_event_map_case_one(rng: random.Random, idx: int, kind: str, work: Path) -> tuple[int, list[str]]:
    """Verify all 5 event-map laws on one randomized multi-rule / multi-reading case."""
    checks = 0
    fails: list[str] = []

    def chk(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            fails.append(f"ev#{idx}[{kind}] {msg}")

    if kind in ("unary", "binary_swap", "binder"):
        # Randomize rule names per case so nothing depends on hardcoded identifiers
        src_r = f"SrcR_{idx}"
        mid_r = f"MidR_{idx}"
        r_a = f"RuleA_{idx}"
        r_b = f"RuleB_{idx}"
        r_m = f"MergeR_{idx}"
        r_narrow = f"Narrow_{idx}"
        r_wrong = f"Wrong_{idx}"
        swap_order = rng.random() < 0.5
        s0_t = "T"

        if kind == "unary":
            src_mod = f'''Module EvCase_{idx} {{
  Theory S0() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Box . x:T |- "box" x : T; }}
    Rewrites {{ {src_r} . x:T |- "Box"(x) ~> x; }}
  }}
  Theory S1() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Tag . x:T |- "tag" x : T; }}
    Rewrites {{ {mid_r} . x:T |- "Tag"(x) ~> x; }}
  }}
  Theory S2() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Wrap . x:T |- "wrap" x : T; Keep . x:T |- "keep" x : T; }}
    Rewrites {{
      {r_a} . x:T |- "Keep"("Wrap"(x)) ~> x;
      {r_b} . x:T |- "Keep"("Wrap"(x)) ~> x;
    }}
  }}
  Theory S2Trap() {{
    S2()
    Rewrites {{
      {r_narrow} . |- "Keep"("Wrap"("A"())) ~> "A"();
      {r_wrong} . x:T |- "Keep"("Wrap"(x)) ~> "B"();
    }}
  }}
  Theory S3() {{
    Types {{ T; }}
    Terms {{ C . |- "c" : T; Wrap . x:T |- "wrap" x : T; Keep . x:T |- "keep" x : T; }}
    Rewrites {{ {r_m} . x:T |- "Keep"("Wrap"(x)) ~> x; }}
  }}
  theory S0()
}}
'''
            op01 = '("Box" "\\"Tag\\"(x)")'
            op12 = '("Tag" "\\"Keep\\"(\\"Wrap\\"(x))")'
            op02 = '("Box" "\\"Keep\\"(\\"Wrap\\"(x))")'
            op23 = '("A" "\\"C\\"()") ("B" "\\"C\\"()")'
            src_step = '("Box" ("A"))'
            src_res = '("A")'
            mid_step = '("Tag" ("A"))'
            tgt_step = '("Keep" ("Wrap" ("A")))'
            fin_step = '("Keep" ("Wrap" ("C")))'
            fin_res = '("C")'
        elif kind == "binary_swap":
            src_mod = f'''Module EvCase_{idx} {{
  Theory S0() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Pair . first:T, second:T |- "p" first second : T; }}
    Rewrites {{ {src_r} . x:T, y:T |- "Pair"(x, y) ~> x; }}
  }}
  Theory S1() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; View . second:T, first:T |- "v" second first : T; }}
    Rewrites {{ {mid_r} . x:T, y:T |- "View"(y, x) ~> x; }}
  }}
  Theory S2() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Wrap . x:T |- "w" x : T; Keep . u:T, v:T |- "k" u v : T; }}
    Rewrites {{
      {r_a} . u:T, v:T |- "Keep"(u, v) ~> v;
      {r_b} . u:T, v:T |- "Keep"(u, v) ~> v;
    }}
  }}
  Theory S2Trap() {{
    S2()
    Rewrites {{
      {r_narrow} . u:T |- "Keep"(u, "A"()) ~> "A"();
      {r_wrong} . u:T, v:T |- "Keep"(u, v) ~> u;
    }}
  }}
  Theory S3() {{
    Types {{ T; }}
    Terms {{ C . |- "c" : T; Wrap . x:T |- "w" x : T; Keep . u:T, v:T |- "k" u v : T; }}
    Rewrites {{ {r_m} . u:T, v:T |- "Keep"(u, v) ~> v; }}
  }}
  theory S0()
}}
'''
            op01 = '("Pair" "\\"View\\"(second,first)")'
            op12 = '("View" "\\"Keep\\"(\\"Wrap\\"(second),first)")'
            op02 = '("Pair" "\\"Keep\\"(\\"Wrap\\"(second),first)")'
            op23 = '("A" "\\"C\\"()") ("B" "\\"C\\"()")'
            src_step = '("Pair" ("A") ("B"))'
            src_res = '("A")'
            mid_step = '("View" ("B") ("A"))'
            tgt_step = '("Keep" ("Wrap" ("B")) ("A"))'
            fin_step = '("Keep" ("Wrap" ("C")) ("C"))'
            fin_res = '("C")'
        else:  # binder
            src_mod = f'''Module EvCase_{idx} {{
  Theory S0() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Lam . ^z.b:[T -> T] |- "l" b : T; App . f:T, x:T |- "ap" f x : T; }}
    Rewrites {{ {src_r} . x:T |- "App"("Lam"(^z.b), x) ~> [x/#0]b; }}
  }}
  Theory S1() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Fn . ^z.b:[T -> T] |- "fn" b : T; Call . x:T, f:T |- "cl" x f : T; }}
    Rewrites {{ {mid_r} . x:T |- "Call"(x, "Fn"(^z.b)) ~> [x/#0]b; }}
  }}
  Theory S2() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; Fn . ^z.b:[T -> T] |- "fn" b : T; Call . x:T, f:T |- "cl" x f : T; }}
    Rewrites {{
      {r_a} . x:T |- "Call"(x, "Fn"(^z.b)) ~> [x/#0]b;
      {r_b} . x:T |- "Call"(x, "Fn"(^z.b)) ~> [x/#0]b;
    }}
  }}
  Theory S2Trap() {{
    S2()
    Rewrites {{
      {r_narrow} . |- "Call"("A"(), "Fn"(^z.b)) ~> ["A"()/#0]b;
      {r_wrong} . x:T |- "Call"(x, "Fn"(^z.b)) ~> x;
    }}
  }}
  Theory S3() {{
    Types {{ T; }}
    Terms {{ C . |- "c" : T; Fn . ^z.b:[T -> T] |- "fn" b : T; Call . x:T, f:T |- "cl" x f : T; }}
    Rewrites {{ {r_m} . x:T |- "Call"(x, "Fn"(^z.b)) ~> [x/#0]b; }}
  }}
  theory S0()
}}
'''
            op01 = '("Lam" "\\"Fn\\"(b)") ("App" "\\"Call\\"(x,f)")'
            op12 = ''
            op02 = op01
            op23 = '("A" "\\"C\\"()") ("B" "\\"C\\"()")'
            src_step = '("App" ("Lam" (lam ^0)) ("A"))'
            src_res = '("A")'
            mid_step = '("Call" ("A") ("Fn" (lam ^0)))'
            tgt_step = mid_step
            fin_step = '("Call" ("C") ("Fn" (lam ^0)))'
            fin_res = '("C")'

        mod_p = work / f"ev_{idx}_{kind}.module"
        mod_p.write_text(src_mod)
        mf = json.dumps(str(mod_p))
        slot_a, slot_b = (0, 1) if not swap_order else (1, 0)
        tab_s2_rows = (
            f'(ev:row {tgt_step} {src_res} "{r_a}") (ev:row {tgt_step} {src_res} "{r_b}")'
            if not swap_order else
            f'(ev:row {tgt_step} {src_res} "{r_b}") (ev:row {tgt_step} {src_res} "{r_a}")'
        )
        drv = work / f"ev_{idx}_{kind}.metta"
        drv.write_text(f'''!(import! &self {json.dumps(str(LIB_EVENT_MAPS))})
(= (ev:s0) (stage {mf} "S0"))
(= (ev:s1) (stage {mf} "S1"))
(= (ev:s2) (stage {mf} "S2"))
(= (ev:s3) (stage {mf} "S3"))
(= (ev:one $s) (diagram (stages $s) (arrows) (cone $s (routes (word)))))
(= (ev:leg $x $y $f) (along (ev:one $x) (legs (via (to $y $f))) (ev:one $y)))
(= (ev:row $t $u $r) (prove "{s0_t}" $t ~> $u (witness (rewrite $r (at) $u))))
(= (ev:m02_plain) (interpret (sorts) (operators {op02}) (judgments)))
(= (ev:m02_sel $t) (interpret (sorts) (operators {op02}) (judgments) (rewrites ("{src_r}" $t))))
(= (ev:m01) (interpret (sorts) (operators {op01}) (judgments) (rewrites ("{src_r}" "{mid_r}"))))
(= (ev:m12) (interpret (sorts) (operators {op12}) (judgments) (rewrites ("{mid_r}" "{r_a}"))))
(= (ev:m02_b) (interpret (sorts) (operators {op02}) (judgments) (rewrites ("{src_r}" "{r_b}"))))
(= (ev:m23) (interpret (sorts) (operators {op23}) (judgments) (rewrites ("{r_a}" "{r_m}") ("{r_b}" "{r_m}"))))
(= (ev:m_dup) (interpret (sorts) (operators {op02}) (judgments) (rewrites ("{src_r}" "{r_a}") ("{src_r}" "{r_b}"))))
(= (ev:m_badsrc) (interpret (sorts) (operators {op02}) (judgments) (rewrites ("NoSuchSrc" "{r_a}"))))
(= (ev:m_mal) (interpret (sorts) (operators {op02}) (judgments) (rewrites ("{src_r}"))))
; Law 1 & Law 2: plain vs named accept/refuse
!(RES "plain" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m02_plain) ""))
!(RES "ok_a" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m02_sel "{r_a}") ""))
!(RES "ok_b" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m02_sel "{r_b}") ""))
!(RES "ref_narrow" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2Trap") LNil (ev:m02_sel "{r_narrow}") ""))
!(RES "ref_wrong" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2Trap") LNil (ev:m02_sel "{r_wrong}") ""))
!(RES "ref_absent" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m02_sel "NoSuchTgt") ""))
!(RES "ref_badsrc" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m_badsrc) ""))
!(RES "ref_dup" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m_dup) ""))
!(RES "ref_mal" (gslt:check-transform-map-in steps ({mf} "S0") ({mf} "S2") LNil (ev:m_mal) ""))
; Law 3a: carried proof arrives with the named rule!
(= (ev:q0) (observe declared step (at (ev:s0) "{s0_t}" {src_step}) (at (ev:s0) "{s0_t}" {src_res})))
!(let $pf (gslt:search-transform-family (fixed (ev:one (ev:s0))) (ev:q0) LNil (rounds 0 0 18000))
  (superpose (
    (RES "tr_a" (gslt:transport-transform-family (fixed (ev:one (ev:s0))) (ev:q0) $pf (ev:leg (ev:s0) (ev:s2) (ev:m02_sel "{r_a}")) LNil 20000))
    (RES "tr_b" (gslt:transport-transform-family (fixed (ev:one (ev:s0))) (ev:q0) $pf (ev:leg (ev:s0) (ev:s2) (ev:m02_sel "{r_b}")) LNil 20000))
    (RES "tr_comp" (gslt:transport-transform-family (fixed (ev:one (ev:s0))) (ev:q0) $pf (then-map (ev:leg (ev:s0) (ev:s1) (ev:m01)) (ev:leg (ev:s1) (ev:s2) (ev:m12))) LNil 20000))
  )))
; Law 3b, 4, 5: event tables, divergent routes until merger, no unarrowed swap/merge, identity & associativity
(= (ev:tabs) (tables
  (at (ev:s0) (ev:row {src_step} {src_res} "{src_r}"))
  (at (ev:s1) (ev:row {mid_step} {src_res} "{mid_r}"))
  (at (ev:s2) {tab_s2_rows})
  (at (ev:s3) (ev:row {fin_step} {fin_res} "{r_m}"))))
(= (ev:l01) (ev:leg (ev:s0) (ev:s1) (ev:m01)))
(= (ev:l12) (ev:leg (ev:s1) (ev:s2) (ev:m12)))
(= (ev:l02b) (ev:leg (ev:s0) (ev:s2) (ev:m02_b)))
(= (ev:l23) (ev:leg (ev:s2) (ev:s3) (ev:m23)))
(= (ev:p01) (through (legs (at (ev:s0) 0)) (actions)))
(= (ev:p12) (through (legs (at (ev:s1) {slot_a})) (actions)))
(= (ev:p02b) (through (legs (at (ev:s0) {slot_b})) (actions)))
(= (ev:p23) (through (legs (at (ev:s2) 0 0)) (actions)))
(= (ev:route1) (then-map (ev:l01) (ev:l12)))
(= (ev:plan1) (then-legs (ev:p01) (ev:p12)))
!(RES "ev_r1" (gslt:check-transform-event-map (ev:route1) (ev:tabs) (actions) (ev:plan1) LNil 25000))
!(RES "ev_r2" (gslt:check-transform-event-map (ev:l02b) (ev:tabs) (actions) (ev:p02b) LNil 25000))
!(RES "ev_wrongslot" (gslt:check-transform-event-map (ev:l02b) (ev:tabs) (actions) (through (legs (at (ev:s0) {slot_a})) (actions)) LNil 25000))
!(RES "ev_early_diff" (gslt:compare-transform-event-maps (ev:route1) (ev:l02b) (ev:tabs) (actions) (ev:plan1) (ev:p02b) LNil 25000))
!(RES "ev_later_merge" (gslt:compare-transform-event-maps (then-map (ev:route1) (ev:l23)) (then-map (ev:l02b) (ev:l23)) (ev:tabs) (actions) (then-legs (ev:plan1) (ev:p23)) (then-legs (ev:p02b) (ev:p23)) LNil 25000))
; Law 4: no unarrowed swap or merge on S2's two identical rules
!(RES "id_ok" (gslt:check-transform-event-map (ev:one (ev:s2)) (ev:tabs) (actions) identity LNil 20000))
!(RES "id_swap_ref" (gslt:check-transform-event-map (ev:one (ev:s2)) (ev:tabs) (actions) (legs (at (ev:s2) 1 0)) LNil 20000))
!(RES "id_merge_ref" (gslt:check-transform-event-map (ev:one (ev:s2)) (ev:tabs) (actions) (legs (at (ev:s2) 0 0)) LNil 20000))
!(RES "via_swap_ref" (gslt:check-transform-event-map (along (ev:one (ev:s2)) (legs (via)) (ev:one (ev:s2))) (ev:tabs) (actions) (legs (at (ev:s2) 1 0)) LNil 20000))
; Law 5: left/right unit & associativity
!(RES "assoc_l" (gslt:check-transform-event-map (then-map (then-map (ev:l01) (ev:l12)) (ev:l23)) (ev:tabs) (actions) (then-legs (then-legs (ev:p01) (ev:p12)) (ev:p23)) LNil 25000))
!(RES "assoc_r" (gslt:check-transform-event-map (then-map (ev:l01) (then-map (ev:l12) (ev:l23))) (ev:tabs) (actions) (then-legs (ev:p01) (then-legs (ev:p12) (ev:p23))) LNil 25000))
!(RES "unit_l" (gslt:check-transform-event-map (then-map (ev:one (ev:s0)) (ev:l02b)) (ev:tabs) (actions) (then-legs identity (ev:p02b)) LNil 25000))
!(RES "unit_r" (gslt:check-transform-event-map (then-map (ev:l02b) (ev:one (ev:s2))) (ev:tabs) (actions) (then-legs (ev:p02b) identity) LNil 25000))
''')
        got = run_cetta_driver(drv, timeout=180)
        if "__ERR__" in got:
            return checks + 1, [f"ev#{idx}[{kind}] driver error: {got['__ERR__']}"]
        for k in ("plain", "ok_a", "ok_b"):
            chk(is_approved(got.get(k, "")), f"{k} expected approved, got {got.get(k, '')[:120]}")
        for k in ("ref_narrow", "ref_wrong", "ref_absent", "ref_badsrc", "ref_dup", "ref_mal"):
            chk(not is_approved(got.get(k, "")), f"{k} FALSELY APPROVED: {got.get(k, '')[:120]}")
        tr_a = got.get("tr_a", "")
        tr_b = got.get("tr_b", "")
        tr_c = got.get("tr_comp", "")
        chk(tr_a.startswith("(found ") and f'(rewrite "{r_a}"' in tr_a and f'(rewrite "{r_b}"' not in tr_a, f"tr_a wrong rule: {tr_a[:140]}")
        chk(tr_b.startswith("(found ") and f'(rewrite "{r_b}"' in tr_b and f'(rewrite "{r_a}"' not in tr_b, f"tr_b wrong rule: {tr_b[:140]}")
        chk(tr_c.startswith("(found ") and f'(rewrite "{r_a}"' in tr_c and f'(rewrite "{r_b}"' not in tr_c, f"tr_comp wrong rule: {tr_c[:140]}")
        chk(got.get("ev_r1", "").startswith("(Ok (event-cone "), f"ev_r1 failed: {got.get('ev_r1', '')[:120]}")
        chk(got.get("ev_r2", "").startswith("(Ok (event-cone "), f"ev_r2 failed: {got.get('ev_r2', '')[:120]}")
        chk(got.get("ev_wrongslot", "").startswith("(gslt:refused "), f"ev_wrongslot FALSELY ACCEPTED: {got.get('ev_wrongslot', '')[:120]}")
        chk(got.get("ev_early_diff", "").startswith("(gslt:refused "), f"ev_early_diff FALSELY AGREED: {got.get('ev_early_diff', '')[:120]}")
        chk(got.get("ev_later_merge", "").startswith("(Ok (event-cone "), f"ev_later_merge failed: {got.get('ev_later_merge', '')[:120]}")
        chk(got.get("id_ok", "").startswith("(Ok (event-cone "), f"id_ok failed: {got.get('id_ok', '')[:120]}")
        for k in ("id_swap_ref", "id_merge_ref", "via_swap_ref"):
            chk(got.get(k, "").startswith("(gslt:refused "), f"{k} FALSELY ACCEPTED: {got.get(k, '')[:120]}")
        al, ar = got.get("assoc_l", ""), got.get("assoc_r", "")
        ul, ur = got.get("unit_l", ""), got.get("unit_r", "")
        chk(al.startswith("(Ok (event-cone ") and al == ar, f"associativity mismatch: L={al[:90]} R={ar[:90]}")
        chk(ul.startswith("(Ok (event-cone ") and ul == ur, f"unit mismatch: L={ul[:90]} R={ur[:90]}")
        return checks, fails

    if kind == "bare_collection":
        # Multi-reading bare collection source rule (carrier + raw): target rule MUST cover EVERY reading!
        ckind = rng.choice(["bag", "set", "vec"])
        ctype = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}[ckind]
        ld, rd = {"bag": ("{", "}"), "set": ("#{", "}"), "vec": ("[", "]")}[ckind]
        r_src = f"Flip_{idx}"
        r_g1 = f"Good1_{idx}"
        r_g2 = f"Good2_{idx}"
        r_car = f"OnlyCar_{idx}"
        r_raw = f"OnlyRaw_{idx}"
        mod_txt = f'''Module EvColl_{idx} {{
  Theory S() {{
    Types {{ Item; }}
    Terms {{ A . |- "a" : Item; B . |- "b" : Item; Group . xs:{ctype}(Item) |- "{ld}" xs sep(",") "{rd}" : Item ![bare]; }}
    Rewrites {{ {r_src} . r:{ctype}(Item) |- {ld}"A"(), ...r{rd} ~> {ld}"B"(), ...r{rd}; }}
  }}
  Theory TFull() {{
    Types {{ Item; }}
    Terms {{ A . |- "a" : Item; B . |- "b" : Item; Group . xs:{ctype}(Item) |- "{ld}" xs sep(",") "{rd}" : Item ![bare]; }}
    Rewrites {{
      {r_g1} . r:{ctype}(Item) |- {ld}"A"(), ...r{rd} ~> {ld}"B"(), ...r{rd};
      {r_g2} . r:{ctype}(Item) |- {ld}"A"(), ...r{rd} ~> {ld}"B"(), ...r{rd};
      {r_car} . r:{ctype}(Item) |- "Group"({ld}"A"(), ...r{rd}) ~> "Group"({ld}"B"(), ...r{rd});
    }}
  }}
  Theory TRawOnly() {{
    Types {{ Item; }}
    Terms {{ A . |- "a" : Item; B . |- "b" : Item; Group . xs:{ctype}(Item) |- "{ld}" xs sep(",") "{rd}" : Item ![wrapped]; }}
    Rewrites {{
      {r_raw} . r:{ctype}(Item) |- {ld}"A"(), ...r{rd} ~> {ld}"B"(), ...r{rd};
    }}
  }}
  theory S()
}}
'''
        mod_p = work / f"ev_coll_{idx}.module"
        mod_p.write_text(mod_txt)
        mf = json.dumps(str(mod_p))
        drv = work / f"ev_coll_{idx}.metta"
        drv.write_text(f'''!(import! &self {json.dumps(str(LIB_EVENT_MAPS))})
(= (c:s) (stage {mf} "S"))
(= (c:tf) (stage {mf} "TFull"))
(= (c:one $x) (diagram (stages $x) (arrows) (cone $x (routes (word)))))
(= (c:leg $x $y $f) (along (c:one $x) (legs (via (to $y $f))) (c:one $y)))
(= (c:sel $t) (interpret (sorts) (operators) (judgments) (rewrites ("{r_src}" $t))))
!(RES "ok_g1" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "TFull") LNil (c:sel "{r_g1}") ""))
!(RES "ok_g2" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "TFull") LNil (c:sel "{r_g2}") ""))
!(RES "ref_car" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "TFull") LNil (c:sel "{r_car}") ""))
!(RES "ref_raw" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "TRawOnly") LNil (c:sel "{r_raw}") ""))
(= (c:q_car) (observe declared step (at (c:s) "Item" ("Group" ("A"))) (at (c:s) "Item" ("Group" ("B")))))
(= (c:q_raw) (observe declared step (at (c:s) ({ctype} "Item") (({ctype} "Item") ("A"))) (at (c:s) ({ctype} "Item") (({ctype} "Item") ("B")))))
!(let $pf (gslt:search-transform-family (fixed (c:one (c:s))) (c:q_car) LNil (rounds 0 0 18000))
  (superpose (
    (RES "tr_car_g1" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q_car) $pf (c:leg (c:s) (c:tf) (c:sel "{r_g1}")) LNil 20000))
    (RES "tr_car_g2" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q_car) $pf (c:leg (c:s) (c:tf) (c:sel "{r_g2}")) LNil 20000))
  )))
!(let $pf (gslt:search-transform-family (fixed (c:one (c:s))) (c:q_raw) LNil (rounds 0 0 18000))
  (superpose (
    (RES "tr_raw_g1" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q_raw) $pf (c:leg (c:s) (c:tf) (c:sel "{r_g1}")) LNil 20000))
    (RES "tr_raw_g2" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q_raw) $pf (c:leg (c:s) (c:tf) (c:sel "{r_g2}")) LNil 20000))
  )))
''')
        got = run_cetta_driver(drv, timeout=180)
        if "__ERR__" in got:
            return checks + 1, [f"ev#{idx}[{kind}/{ckind}] driver error: {got['__ERR__']}"]
        for k in ("ok_g1", "ok_g2"):
            chk(is_approved(got.get(k, "")), f"{ckind} {k} held back: {got.get(k, '')[:120]}")
        for k in ("ref_car", "ref_raw"):
            chk(not is_approved(got.get(k, "")), f"{ckind} {k} FALSELY APPROVED partial reading: {got.get(k, '')[:120]}")
        for tag, want, forbid in (
            ("tr_car_g1", r_g1, r_g2), ("tr_car_g2", r_g2, r_g1),
            ("tr_raw_g1", r_g1, r_g2), ("tr_raw_g2", r_g2, r_g1),
        ):
            v = got.get(tag, "")
            chk(v.startswith("(found ") and f'(rewrite "{want}"' in v and f'(rewrite "{forbid}"' not in v, f"{ckind} {tag} wrong rule: {v[:140]}")
        return checks, fails

    # kind == "conditional": conditional rewrite (judgment or step premise) with 2 valid targets + stronger-cond trap
    prem_mode = rng.choice(["judg", "step"])
    r_src, r_t1, r_t2, r_str = f"CSrc_{idx}", f"CT1_{idx}", f"CT2_{idx}", f"CStr_{idx}"
    if prem_mode == "judg":
        mod_txt = f'''Module EvCond_{idx} {{
  Theory S() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; Done . |- "d" : T; Go . x:T |- "go" x : T; }}
    Judgments {{ ok(T); extra(T); }}
    Inferences {{ OkA . |- ok("A"()); OkB . |- ok("B"()); ExA . |- extra("A"()); }}
    Rewrites {{ {r_src} . x:T | ok(x) |- "Go"(x) ~> "Done"(); }}
  }}
  Theory T() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; Done . |- "d" : T; Go . x:T |- "go" x : T; }}
    Judgments {{ ok(T); extra(T); }}
    Inferences {{ OkA . |- ok("A"()); OkB . |- ok("B"()); ExA . |- extra("A"()); }}
    Rewrites {{
      {r_t1} . x:T | ok(x) |- "Go"(x) ~> "Done"();
      {r_t2} . x:T | ok(x) |- "Go"(x) ~> "Done"();
      {r_str} . x:T | ok(x), extra(x) |- "Go"(x) ~> "Done"();
    }}
  }}
  theory S()
}}
'''
    else:
        mod_txt = f'''Module EvCond_{idx} {{
  Theory S() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; Done . |- "d" : T; Go . x:T |- "go" x : T; }}
    Judgments {{ extra(T); }}
    Inferences {{ ExA . |- extra("A"()); }}
    Rewrites {{
      StepA . |- "A"() ~> "B"();
      {r_src} . x:T | x ~> "B"() |- "Go"(x) ~> "Done"();
    }}
  }}
  Theory T() {{
    Types {{ T; }}
    Terms {{ A . |- "a" : T; B . |- "b" : T; Done . |- "d" : T; Go . x:T |- "go" x : T; }}
    Judgments {{ extra(T); }}
    Inferences {{ ExA . |- extra("A"()); }}
    Rewrites {{
      StepA . |- "A"() ~> "B"();
      {r_t1} . x:T | x ~> "B"() |- "Go"(x) ~> "Done"();
      {r_t2} . x:T | x ~> "B"() |- "Go"(x) ~> "Done"();
      {r_str} . x:T | x ~> "B"(), extra(x) |- "Go"(x) ~> "Done"();
    }}
  }}
  theory S()
}}
'''
    mod_p = work / f"ev_cond_{idx}.module"
    mod_p.write_text(mod_txt)
    mf = json.dumps(str(mod_p))
    drv = work / f"ev_cond_{idx}.metta"
    drv.write_text(f'''!(import! &self {json.dumps(str(LIB_EVENT_MAPS))})
(= (c:s) (stage {mf} "S"))
(= (c:t) (stage {mf} "T"))
(= (c:one $x) (diagram (stages $x) (arrows) (cone $x (routes (word)))))
(= (c:leg $x $y $f) (along (c:one $x) (legs (via (to $y $f))) (c:one $y)))
(= (c:sel $r) (interpret (sorts) (operators) (judgments) (rewrites ("{r_src}" $r))))
!(RES "ok_t1" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "T") LNil (c:sel "{r_t1}") ""))
!(RES "ok_t2" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "T") LNil (c:sel "{r_t2}") ""))
!(RES "ref_str" (gslt:check-transform-map-in steps ({mf} "S") ({mf} "T") LNil (c:sel "{r_str}") ""))
(= (c:q) (observe declared step (at (c:s) "T" ("Go" ("A"))) (at (c:s) "T" ("Done"))))
!(let $pf (gslt:search-transform-family (fixed (c:one (c:s))) (c:q) LNil (rounds 0 0 18000))
  (superpose (
    (RES "tr_t1" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q) $pf (c:leg (c:s) (c:t) (c:sel "{r_t1}")) LNil 20000))
    (RES "tr_t2" (gslt:transport-transform-family (fixed (c:one (c:s))) (c:q) $pf (c:leg (c:s) (c:t) (c:sel "{r_t2}")) LNil 20000))
  )))
''')
    got = run_cetta_driver(drv, timeout=180)
    if "__ERR__" in got:
        return checks + 1, [f"ev#{idx}[cond/{prem_mode}] driver error: {got['__ERR__']}"]
    for k in ("ok_t1", "ok_t2"):
        chk(is_approved(got.get(k, "")), f"cond/{prem_mode} {k} held back: {got.get(k, '')[:120]}")
    chk(not is_approved(got.get("ref_str", "")), f"cond/{prem_mode} ref_str FALSELY APPROVED: {got.get('ref_str', '')[:120]}")
    for tag, want, forbid in (("tr_t1", r_t1, r_t2), ("tr_t2", r_t2, r_t1)):
        v = got.get(tag, "")
        chk(v.startswith("(found ") and f'(rewrite "{want}"' in v and f'(rewrite "{forbid}"' not in v, f"cond/{prem_mode} {tag} wrong rule: {v[:140]}")
    return checks, fails


def run_event_maps_fuzz(
    count: int = 40,
    seed: int = 2030,
    jobs: int = 4,
    work_root: Path | None = None,
    quiet: bool = False,
) -> tuple[int, dict[str, int], list[str]]:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_evmaps_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"evmaps_s{seed}_n{count}"
        if work.exists(): shutil.rmtree(work)
        work.mkdir(parents=True, exist_ok=True)
        t0 = time.perf_counter()
        kinds = ("unary", "binary_swap", "binder", "bare_collection", "conditional")
        master = random.Random(seed)
        jobs_in = [(i, kinds[i % len(kinds)], master.randint(1, 10**9)) for i in range(count)]

        def worker(item):
            i, k, s = item
            sw = work / f"ev_{i:03d}"
            sw.mkdir(parents=True, exist_ok=True)
            c, f = _build_event_map_case_one(random.Random(s), i, k, sw)
            if not f:
                shutil.rmtree(sw, ignore_errors=True)
            return c, f

        tot_checks = 0
        all_fails: list[str] = []
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for c, f in pool.map(worker, jobs_in):
                tot_checks += c
                all_fails.extend(f)

        dt = time.perf_counter() - t0
        if not quiet:
            print(f"=== EVENT MAPS FUZZ ({count} cases, seed={seed}, {dt:.1f}s) ===")
            print(f"  Checks   : {tot_checks}")
            print(f"  Failures : {len(all_fails)}")
            for msg in all_fails[:15]:
                print(f"  [FAIL] {msg}")
        if not all_fails:
            shutil.rmtree(work, ignore_errors=True)
        return (0 if not all_fails else 1), {"cases": count, "checks": tot_checks, "failures": len(all_fails)}, all_fails
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent random theory-map and event-map fuzzer.")
    ap.add_argument("--mode", choices=["selftest", "fuzz", "event-maps"], default="fuzz")
    ap.add_argument("--count", type=int, default=280)
    ap.add_argument("--seed", type=int, default=2030)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cetta", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("--work", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    args = ap.parse_args()
    if args.cetta is not None:
        set_cetta(args.cetta)
    if args.mode == "selftest":
        return run_selftest(work_root=args.work)
    if args.mode == "event-maps":
        rc, _, _ = run_event_maps_fuzz(count=args.count, seed=args.seed, jobs=args.jobs, work_root=args.work)
        return rc
    rc, _ = run_fuzz_maps(count=args.count, seed=args.seed, jobs=args.jobs, work_root=args.work)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
