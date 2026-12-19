#!/usr/bin/env python3
"""Independent textbook reference calculator for structured GSLT languages.

Implements the operational and equational definitions directly in pure Python
(sharing no code with CeTTa):
  - Canonical de Bruijn terms up to alpha-renaming and collection algebra
    (HashBag = commutative monoid/semigroup, HashSet = join-semilattice,
    Vec = free monoid/semigroup)
  - Type-first, declaration-scoped Literal Owners Law:
      1. When an expected target sort T is known, only constructors of result
         sort T are candidates (bare first, then unique unmarked, refusing
         multiple unmarked constructors as ambiguous); when no sort is known,
         bare owners (or the unique unmarked owner) plus the raw collection
         sort apply.
      2. Same-sort readings take precedence over cross-sort readings.
      3. Ownership is fixed statically at the rule's declaration stage
         (extensions, joins, and replacements never alter earlier rules).
  - Polymorphic constructors and rules (SortVar / SortApp ground instantiation)
  - Bounded equational closure (congruence under all constructors/binders and
    AC/semilattice/monoid sub-collection root equations under flatten)
  - 1-step transitions at root and declared congruence frames under both
    internal=presentation (literal premises) and internal=equational
  - `forAll(xs, x, premise)` over HashBag, HashSet, and Vec
  - Least-fixed-point Judgments and Inferences (relational and functional
    modes, including `fresh x:S with h1 in { b1 }` local hypotheses)
  - Modal `dia`/`box` from the successor graph and strict sort inference
  - Boundedness guarantee: whenever any cap is hit, returns "unknown".
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys
from typing import Literal

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.language import (
    BV,
    FN,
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
    sort_str,
    sort_subst,
)

InternalMode = Literal["presentation", "equational"]


# =============================================================================
# 1. CANONICAL TERM OPERATIONS & STRICT SORT INFERENCE
# =============================================================================

@lru_cache(maxsize=65536)
def term_key(t: Term) -> str:
    if isinstance(t, BV):
        return f"0:{t.idx:04d}"
    if isinstance(t, FN):
        return f"1:{sort_str(t.sort)}:{t.name}"
    if isinstance(t, Lam):
        return f"2:({term_key(t.body)})"
    if isinstance(t, CollTerm):
        return f"3:{t.kind}:{sort_str(t.elem_sort)}:[{','.join(term_key(x) for x in t.items)}]"
    if isinstance(t, Con):
        ts = ",".join(sort_str(s) for s in t.type_args)
        return f"4:{t.name}[{ts}]({','.join(term_key(a) for a in t.args)})"
    raise TypeError(t)


def _canon_items(kind: CollKind, items: list[Term] | tuple[Term, ...]) -> tuple[Term, ...]:
    if kind == "bag":
        return tuple(sorted(items, key=term_key))
    if kind == "set":
        return tuple(sorted(set(items), key=term_key))
    return tuple(items)  # vec preserves order & multiplicity


def shift(t: Term, delta: int, cut: int = 0) -> Term:
    if delta == 0:
        return t
    if isinstance(t, BV):
        return BV(t.idx + delta) if t.idx >= cut else t
    if isinstance(t, FN):
        return t
    if isinstance(t, Lam):
        return Lam(shift(t.body, delta, cut + 1))
    if isinstance(t, CollTerm):
        return CollTerm(t.kind, t.elem_sort, _canon_items(t.kind, [shift(x, delta, cut) for x in t.items]))
    if isinstance(t, Con):
        return Con(t.name, tuple(shift(a, delta, cut) for a in t.args), type_args=t.type_args)
    raise TypeError(t)


def subst(t: Term, k: int, val: Term) -> Term:
    if isinstance(t, BV):
        if t.idx == k:
            return shift(val, k, 0)
        if t.idx > k:
            return BV(t.idx - 1)
        return t
    if isinstance(t, FN):
        return t
    if isinstance(t, Lam):
        return Lam(subst(t.body, k + 1, val))
    if isinstance(t, CollTerm):
        return CollTerm(t.kind, t.elem_sort, _canon_items(t.kind, [subst(x, k, val) for x in t.items]))
    if isinstance(t, Con):
        return Con(t.name, tuple(subst(a, k, val) for a in t.args), type_args=t.type_args)
    raise TypeError(t)


def free_bvs(t: Term, depth: int = 0) -> set[int]:
    if isinstance(t, BV):
        return {t.idx - depth} if t.idx >= depth else set()
    if isinstance(t, FN):
        return set()
    if isinstance(t, Lam):
        return free_bvs(t.body, depth + 1)
    if isinstance(t, CollTerm):
        out: set[int] = set()
        for x in t.items:
            out.update(free_bvs(x, depth))
        return out
    if isinstance(t, Con):
        out = set()
        for a in t.args:
            out.update(free_bvs(a, depth))
        return out
    raise TypeError(t)


def free_fns(t: Term) -> set[str]:
    if isinstance(t, BV):
        return set()
    if isinstance(t, FN):
        return {t.name}
    if isinstance(t, Lam):
        return free_fns(t.body)
    if isinstance(t, CollTerm):
        out: set[str] = set()
        for x in t.items:
            out.update(free_fns(x))
        return out
    if isinstance(t, Con):
        out = set()
        for a in t.args:
            out.update(free_fns(a))
        return out
    raise TypeError(t)


def permute_bvs(t: Term, mapping: dict[int, int], depth: int = 0) -> Term:
    if isinstance(t, BV):
        rel = t.idx - depth
        return BV(mapping[rel] + depth) if rel in mapping else t
    if isinstance(t, FN):
        return t
    if isinstance(t, Lam):
        return Lam(permute_bvs(t.body, mapping, depth + 1))
    if isinstance(t, CollTerm):
        return CollTerm(t.kind, t.elem_sort, _canon_items(t.kind, [permute_bvs(x, mapping, depth) for x in t.items]))
    if isinstance(t, Con):
        return Con(t.name, tuple(permute_bvs(a, mapping, depth) for a in t.args), type_args=t.type_args)
    raise TypeError(t)


def norm_term(lang: LangSpec, t: Term) -> Term:
    cmap = lang.ctor_map()

    def go(x: Term) -> Term:
        if isinstance(x, (BV, FN)):
            return x
        if isinstance(x, Lam):
            return Lam(go(x.body))
        if isinstance(x, CollTerm):
            return CollTerm(x.kind, x.elem_sort, _canon_items(x.kind, [go(e) for e in x.items]))
        if isinstance(x, Con):
            c = cmap.get(x.name)
            if c is not None and c.is_coll_ctor:
                assert len(x.args) == 1 and isinstance(x.args[0], CollTerm)
                ct = x.args[0]
                raw = [go(e) for e in ct.items]
                items: list[Term] = []
                for it in raw:
                    if c.flatten and isinstance(it, Con) and it.name == c.name:
                        sub = it.args[0]
                        assert isinstance(sub, CollTerm)
                        items.extend(sub.items)
                    else:
                        items.append(it)
                if c.unit is not None:
                    u_term = Con(c.unit, ())
                    items = [it for it in items if it != u_term]
                canon = _canon_items(ct.kind, items)
                if c.unit is not None and len(canon) == 0:
                    return Con(c.unit, ())
                if c.flatten and len(canon) == 1:
                    return canon[0]
                return Con(c.name, (CollTerm(ct.kind, ct.elem_sort, canon),))
            return Con(x.name, tuple(go(a) for a in x.args), type_args=x.type_args)
        raise TypeError(x)

    return go(t)


def infer_sort(lang: LangSpec, t: Term, bv_env: tuple[Sort, ...] = ()) -> Sort | None:
    cmap = lang.ctor_map()
    if isinstance(t, BV):
        return bv_env[t.idx] if 0 <= t.idx < len(bv_env) else None
    if isinstance(t, FN):
        return t.sort
    if isinstance(t, Lam):
        return None
    if isinstance(t, CollTerm):
        for e in t.items:
            if infer_sort(lang, e, bv_env) != t.elem_sort:
                return None
        return CollSort(t.kind, t.elem_sort)
    if isinstance(t, Con):
        c = cmap.get(t.name)
        if c is None or len(t.args) != len(c.params) or len(t.type_args) != len(c.type_params):
            return None
        smap = dict(zip(c.type_params, t.type_args))
        for p, arg in zip(c.params, t.args):
            if isinstance(p, PlainParam):
                if infer_sort(lang, arg, bv_env) != sort_subst(p.sort, smap):
                    return None
            elif isinstance(p, CollParam):
                exp_es = sort_subst(p.elem_sort, smap)
                if not isinstance(arg, CollTerm) or arg.kind != p.kind or arg.elem_sort != exp_es:
                    return None
                if infer_sort(lang, arg, bv_env) != CollSort(p.kind, exp_es):
                    return None
            elif isinstance(p, BinderParam):
                cur = arg
                ext = list(bv_env)
                for bs in p.binder_sorts:
                    if not isinstance(cur, Lam):
                        return None
                    ext.insert(0, sort_subst(bs, smap))
                    cur = cur.body
                if infer_sort(lang, cur, tuple(ext)) != sort_subst(p.body_sort, smap):
                    return None
        return sort_subst(c.result_sort, smap)
    return None


def term_size(t: Term) -> int:
    if isinstance(t, (BV, FN)):
        return 1
    if isinstance(t, Lam):
        return 1 + term_size(t.body)
    if isinstance(t, CollTerm):
        return 1 + sum(term_size(x) for x in t.items)
    if isinstance(t, Con):
        return 1 + sum(term_size(a) for a in t.args)
    return 1


# =============================================================================
# 2. EXACT 3-PART LITERAL OWNERS LAW & RULE READING RESOLUTION
# =============================================================================

def literal_owners(
    lang: LangSpec,
    kind: CollKind,
    elem_sort: Sort | None,
    decl_stage: int,
    result_sort: Sort | None = None,
    allow_multi_bare: bool = True,
) -> tuple[list[CtorSpec], bool]:
    """Implement the corrected type-first Literal Owners Law:
      1. Candidates are collection ctors for (kind, elem_sort) declared at owner_stage <= decl_stage.
      2. If expected type `result_sort` is known, ONLY constructors of `result_sort` count.
      3. Marked ![bare] constructors come first; if >1 at a known non-LHS position (`not allow_multi_bare`), AMBIGUOUS.
      4. Else if exactly 1 is unmarked (coll_mode == 'default'), it owns the literal.
      5. Else if >= 2 are unmarked, AMBIGUOUS (rule must be refused naming them).
      6. Wrapped ctors NEVER own a bare literal.
    """
    cands = [
        c for c in lang.ctors
        if c.is_coll_ctor
        and c.coll_kind == kind
        and c.owner_stage <= decl_stage
        and (elem_sort is None or c.coll_elem_sort == elem_sort)
        and (result_sort is None or c.result_sort == result_sort)
    ]
    bare = [c for c in cands if c.coll_mode == "bare"]
    if bare:
        if len(bare) > 1 and not allow_multi_bare:
            return [], True  # Several equally good bare owners at known non-LHS type
        return bare, False
    unmarked = [c for c in cands if c.coll_mode == "default"]
    if len(unmarked) == 1:
        return unmarked, False
    if len(unmarked) > 1:
        return [], True  # Ambiguous!
    return [], False


@dataclass(frozen=True)
class ResolvedRule:
    name: str
    lhs_sort: Sort
    rhs_sort: Sort
    var_sorts: dict[str, Sort]
    premises: tuple[Premise, ...]
    lhs: Pat
    rhs: Pat
    type_map: dict[str, Sort]
    decl_stage: int = 0


def _pat_sort(lang: LangSpec, p: Pat, vs: dict[str, Sort], tmap: dict[str, Sort]) -> Sort | None:
    cmap = lang.ctor_map()
    if isinstance(p, PVar):
        s = vs.get(p.name)
        return sort_subst(s, tmap) if s is not None else None
    if isinstance(p, PCon):
        c = cmap.get(p.name)
        if c is None:
            return None
        return sort_subst(c.result_sort, tmap)
    if isinstance(p, PSubst):
        return _pat_sort(lang, p.body, vs, tmap)
    return None


def _infer_coll_lit_elem(lang: LangSpec, p: PCollLit, vs: dict[str, Sort], tmap: dict[str, Sort]) -> Sort | None:
    if p.rest_var is not None:
        rs = vs.get(p.rest_var)
        if isinstance(rs, CollSort) and rs.kind == p.kind:
            return sort_subst(rs.elem, tmap)
    for e in p.elems:
        es = _pat_sort(lang, e, vs, tmap)
        if es is not None:
            return es
    return None


def _cartesian(lists: list[list[Pat]]) -> list[list[Pat]]:
    acc: list[list[Pat]] = [[]]
    for lst in lists:
        acc = [pref + [x] for pref in acc for x in lst]
    return acc


def _resolve_nested_colls(
    lang: LangSpec, p: Pat, expected_sort: Sort | None, vs: dict[str, Sort], tmap: dict[str, Sort], decl_stage: int
) -> tuple[list[Pat], bool]:
    """Expand nested PCollLit occurrences according to the Literal Owners Law."""
    cmap = lang.ctor_map()
    if isinstance(p, (PVar, PBV, PHoasApp)):
        return [p], False
    if isinstance(p, PLam):
        bs, amb = _resolve_nested_colls(lang, p.body, expected_sort, vs, tmap, decl_stage)
        return [PLam(p.binder_name, b) for b in bs], amb
    if isinstance(p, PSubst):
        bs, a1 = _resolve_nested_colls(lang, p.body, expected_sort, vs, tmap, decl_stage)
        ags, a2 = _resolve_nested_colls(lang, p.arg, None, vs, tmap, decl_stage)
        return [PSubst(b, a, p.use_subst_keyword) for b in bs for a in ags], (a1 or a2)
    if isinstance(p, PCon):
        c = cmap.get(p.name)
        if c is None or len(p.args) != len(c.params):
            return [], False
        per_arg: list[list[Pat]] = []
        any_amb = False
        for param, arg in zip(c.params, p.args):
            if isinstance(param, PlainParam):
                r, a = _resolve_nested_colls(lang, arg, sort_subst(param.sort, tmap), vs, tmap, decl_stage)
                per_arg.append(r); any_amb = any_amb or a
            elif isinstance(param, CollParam):
                es = sort_subst(param.elem_sort, tmap)
                if isinstance(arg, PCollLit) and arg.kind == param.kind:
                    el_lists = []
                    for e in arg.elems:
                        r, a = _resolve_nested_colls(lang, e, es, vs, tmap, decl_stage)
                        el_lists.append(r); any_amb = any_amb or a
                    per_arg.append([PCollLit(arg.kind, tuple(comb), arg.rest_var) for comb in _cartesian(el_lists)])
                else:
                    r, a = _resolve_nested_colls(lang, arg, CollSort(param.kind, es), vs, tmap, decl_stage)
                    per_arg.append(r); any_amb = any_amb or a
            elif isinstance(param, BinderParam):
                r, a = _resolve_nested_colls(lang, arg, sort_subst(param.body_sort, tmap), vs, tmap, decl_stage)
                per_arg.append(r); any_amb = any_amb or a
        return [PCon(p.name, tuple(args)) for args in _cartesian(per_arg)], any_amb
    if isinstance(p, PCollLit):
        elem_sort = _infer_coll_lit_elem(lang, p, vs, tmap)
        if isinstance(expected_sort, CollSort):
            if expected_sort.kind != p.kind:
                return [], False
            es = elem_sort or expected_sort.elem
            if es != expected_sort.elem:
                return [], False
            el_lists = []
            any_amb = False
            for e in p.elems:
                r, a = _resolve_nested_colls(lang, e, es, vs, tmap, decl_stage)
                el_lists.append(r); any_amb = any_amb or a
            return [PCollLit(p.kind, tuple(comb), p.rest_var) for comb in _cartesian(el_lists)], any_amb
        if expected_sort is not None:
            owners, amb = literal_owners(
                lang, p.kind, elem_sort, decl_stage, result_sort=expected_sort, allow_multi_bare=False
            )
            if amb:
                return [], True
            out: list[Pat] = []
            any_amb = False
            for oc in owners:
                oes = oc.coll_elem_sort
                assert oes is not None
                el_lists = []
                for e in p.elems:
                    r, a = _resolve_nested_colls(lang, e, oes, vs, tmap, decl_stage)
                    el_lists.append(r); any_amb = any_amb or a
                for comb in _cartesian(el_lists):
                    out.append(PCon(oc.name, (PCollLit(p.kind, tuple(comb), p.rest_var),)))
            return out, any_amb
        return [p], False
    return [p], False


def resolve_rule_readings(
    lang: LangSpec,
    name: str,
    var_sorts_t: tuple[tuple[str, Sort], ...],
    premises: tuple[Premise, ...],
    lhs: Pat,
    rhs: Pat,
    type_params: tuple[str, ...] = (),
    decl_stage: int = 0,
) -> tuple[list[ResolvedRule], bool]:
    """Resolve all typed readings under the 3-part Literal Owners Law (+ polymorphic instantiation)."""
    ground = lang.ground_sorts()
    tmaps: list[dict[str, Sort]] = [{}]
    if type_params:
        tmaps = [dict(zip(type_params, comb)) for comb in product(ground, repeat=len(type_params))]

    all_readings: list[ResolvedRule] = []
    any_amb = False

    for tmap in tmaps:
        vs = {k: sort_subst(v, tmap) for k, v in var_sorts_t if not isinstance(v, tuple)}
        if isinstance(lhs, PCollLit):
            elem_sort = _infer_coll_lit_elem(lang, lhs, vs, tmap)
            rhs_is_same_lit = isinstance(rhs, PCollLit) and rhs.kind == lhs.kind
            rhs_named_sort = None if rhs_is_same_lit else _pat_sort(lang, rhs, vs, tmap)

            chosen: list[tuple[Sort, Sort, Pat, Pat]] = []
            if (not rhs_is_same_lit) and (rhs_named_sort is not None):
                # Rule 1 (type known from RHS!): only constructors of rhs_named_sort count!
                if isinstance(rhs_named_sort, CollSort) and rhs_named_sort.kind == lhs.kind:
                    chosen.append((rhs_named_sort, rhs_named_sort, lhs, rhs))
                else:
                    owners, amb = literal_owners(
                        lang, lhs.kind, elem_sort, decl_stage,
                        result_sort=rhs_named_sort, allow_multi_bare=True,
                    )
                    if amb:
                        any_amb = True
                        continue
                    if owners:
                        for oc in owners:
                            chosen.append((oc.result_sort, rhs_named_sort, PCon(oc.name, (lhs,)), rhs))
                    else:
                        # No owner at rhs_named_sort (heterogeneous cross-sort rule): fall back to untyped
                        owners_u, amb_u = literal_owners(
                            lang, lhs.kind, elem_sort, decl_stage, result_sort=None, allow_multi_bare=True,
                        )
                        if amb_u:
                            any_amb = True
                            continue
                        for oc in owners_u:
                            chosen.append((oc.result_sort, rhs_named_sort, PCon(oc.name, (lhs,)), rhs))
                        if elem_sort is not None:
                            chosen.append((CollSort(lhs.kind, elem_sort), rhs_named_sort, lhs, rhs))
            else:
                # Rule 2 (no type known: bare literal on both sides at root!)
                owners, amb = literal_owners(
                    lang, lhs.kind, elem_sort, decl_stage, result_sort=None, allow_multi_bare=True,
                )
                if amb:
                    any_amb = True
                    continue
                for oc in owners:
                    lp = PCon(oc.name, (lhs,))
                    rp = PCon(oc.name, (rhs,)) if rhs_is_same_lit else rhs
                    chosen.append((oc.result_sort, oc.result_sort, lp, rp))
                if elem_sort is not None:
                    raw_s = CollSort(lhs.kind, elem_sort)
                    chosen.append((raw_s, raw_s, lhs, rhs))

            for ls, rs, lp, rp in chosen:
                l_res, a1 = _resolve_nested_colls(lang, lp, ls, vs, tmap, decl_stage)
                r_res, a2 = _resolve_nested_colls(lang, rp, rs, vs, tmap, decl_stage)
                any_amb = any_amb or a1 or a2
                for lr in l_res:
                    for rr in r_res:
                        all_readings.append(ResolvedRule(name, ls, rs, vs, premises, lr, rr, tmap, decl_stage))
        else:
            ls = _pat_sort(lang, lhs, vs, tmap)
            rs = _pat_sort(lang, rhs, vs, tmap) or ls
            if ls is None:
                ls = rs
            if ls is None or rs is None:
                continue
            l_res, a1 = _resolve_nested_colls(lang, lhs, ls, vs, tmap, decl_stage)
            r_res, a2 = _resolve_nested_colls(lang, rhs, rs, vs, tmap, decl_stage)
            any_amb = any_amb or a1 or a2
            for lr in l_res:
                for rr in r_res:
                    all_readings.append(ResolvedRule(name, ls, rs, vs, premises, lr, rr, tmap, decl_stage))

    return all_readings, any_amb


# =============================================================================
# 3. HIGHER-ORDER & ALGEBRAIC COLLECTION PATTERN MATCHING (BAG, SET, VEC)
# =============================================================================

@dataclass(frozen=True)
class BoundVal:
    binders: tuple[str | None, ...]
    term: Term


def _adapt_val(val: BoundVal, target_binders: tuple[str | None, ...]) -> Term | None:
    src_b, dst_b = val.binders, target_binders
    if src_b == dst_b:
        return val.term
    ks, kd = len(src_b), len(dst_b)
    if ks == 0:
        return shift(val.term, kd, 0)
    used = free_bvs(val.term, 0)
    if kd == 0:
        if any(0 <= idx < ks for idx in used):
            return None
        return shift(val.term, -ks, ks)
    if all(n is not None for n in src_b) and len(set(src_b)) == ks:
        dst_pos = {name: (kd - 1 - pos) for pos, name in enumerate(dst_b) if name is not None}
        mapping: dict[int, int] = {}
        for pos, name in enumerate(src_b):
            si = ks - 1 - pos
            if si in used:
                if name not in dst_pos:
                    return None
                mapping[si] = dst_pos[name]
        for idx in used:
            if idx >= ks:
                mapping[idx] = idx + (kd - ks)
        return permute_bvs(val.term, mapping, 0)
    if ks == kd:
        return val.term
    if kd > ks:
        return shift(val.term, kd - ks, 0)
    diff = ks - kd
    if any(0 <= idx < diff for idx in used):
        return None
    return shift(val.term, -diff, diff)


def match_pat(
    lang: LangSpec,
    pat: Pat,
    term: Term,
    env: dict[str, BoundVal],
    tmap: dict[str, Sort],
    binders: tuple[str | None, ...] = (),
) -> list[dict[str, BoundVal]]:
    cmap = lang.ctor_map()

    if isinstance(pat, PBV):
        return [env] if term == BV(pat.idx) else []

    if isinstance(pat, PHoasApp):
        # Match ?body[x] under `^x` binder (inside `fresh x` conclusion like Lam(a, ^x.?body[x]))
        # Binds meta_var to the open body captured under the current binders!
        if pat.meta_var in env:
            exp = _adapt_val(env[pat.meta_var], binders)
            return [env] if (exp is not None and norm_term(lang, exp) == norm_term(lang, term)) else []
        nenv = dict(env)
        nenv[pat.meta_var] = BoundVal(binders, term)
        return [nenv]

    if isinstance(pat, PVar):
        if pat.name in env:
            exp = _adapt_val(env[pat.name], binders)
            return [env] if (exp is not None and norm_term(lang, exp) == norm_term(lang, term)) else []
        nenv = dict(env)
        nenv[pat.name] = BoundVal(binders, term)
        return [nenv]

    if isinstance(pat, PLam):
        if not isinstance(term, Lam):
            return []
        return match_pat(lang, pat.body, term.body, env, tmap, binders + (pat.binder_name,))

    if isinstance(pat, PCollLit):
        if not isinstance(term, CollTerm) or term.kind != pat.kind:
            return []
        return _match_coll_items(lang, pat, term.elem_sort, term.items, env, tmap, binders)

    if isinstance(pat, PCon):
        c = cmap.get(pat.name)
        if c is not None and c.is_coll_ctor:
            assert len(pat.args) == 1 and isinstance(pat.args[0], PCollLit)
            cpat = pat.args[0]
            ces = c.coll_elem_sort
            assert ces is not None
            if isinstance(term, Con) and term.name == c.name:
                ct = term.args[0]
                assert isinstance(ct, CollTerm)
                items = ct.items
            elif c.unit is not None and term == Con(c.unit, ()):
                items = ()
            elif c.flatten:
                items = (term,)
            else:
                return []
            res = _match_coll_items(lang, cpat, ces, items, env, tmap, binders, flatten_ctor=c if c.flatten else None)
            if c.unit is not None and any(isinstance(e, PCon) and e.name == c.unit for e in cpat.elems):
                res.extend(_match_coll_items(lang, cpat, ces, _canon_items(cpat.kind, list(items) + [Con(c.unit, ())]), env, tmap, binders, flatten_ctor=c if c.flatten else None))
            return res

        if not isinstance(term, Con) or term.name != pat.name or len(term.args) != len(pat.args):
            return []
        # Check polymorphic type args match tmap (if tp is bound in tmap); unbound tp takes term.type_args!
        tmap_local = dict(tmap)
        if c is not None and c.type_params:
            if len(term.type_args) != len(c.type_params):
                return []
            for tp, ta in zip(c.type_params, term.type_args):
                if tp in tmap_local:
                    if tmap_local[tp] != ta:
                        return []
                else:
                    tmap_local[tp] = ta
        envs = [env]
        for pa, ta in zip(pat.args, term.args):
            nxt: list[dict[str, BoundVal]] = []
            for e in envs:
                nxt.extend(match_pat(lang, pa, ta, e, tmap_local, binders))
            envs = nxt
            if not envs:
                return []
        return envs

    raise TypeError(f"cannot match pattern {pat!r}")


def _make_sub_term(lang: LangSpec, c: CtorSpec, items: tuple[Term, ...]) -> Term:
    kind = c.coll_kind
    ces = c.coll_elem_sort
    assert kind is not None and ces is not None
    canon = _canon_items(kind, items)
    if len(canon) == 0:
        return Con(c.unit, ()) if c.unit is not None else Con(c.name, (CollTerm(kind, ces, ()),))
    if len(canon) == 1 and c.flatten:
        return canon[0]
    return norm_term(lang, Con(c.name, (CollTerm(kind, ces, canon),)))


def _match_coll_items(
    lang: LangSpec,
    cpat: PCollLit,
    elem_sort: Sort,
    items: tuple[Term, ...],
    env: dict[str, BoundVal],
    tmap: dict[str, Sort],
    binders: tuple[str | None, ...],
    flatten_ctor: CtorSpec | None = None,
) -> list[dict[str, BoundVal]]:
    k = len(cpat.elems)
    n = len(items)
    kind = cpat.kind

    def bind_rest(e: dict[str, BoundVal], rem_items: tuple[Term, ...]) -> list[dict[str, BoundVal]]:
        assert cpat.rest_var is not None
        rem_coll = CollTerm(kind, elem_sort, _canon_items(kind, rem_items))
        if cpat.rest_var in e:
            exp = _adapt_val(e[cpat.rest_var], binders)
            return [e] if (exp is not None and norm_term(lang, exp) == norm_term(lang, rem_coll)) else []
        ne = dict(e)
        ne[cpat.rest_var] = BoundVal(binders, rem_coll)
        return [ne]

    # --- FLATTEN ALGEBRAIC SUB-COLLECTION SPLITTING (when a pattern slot can match a sub-collection!) ---
    if flatten_ctor is not None and k > 0 and any(isinstance(ep, PVar) for ep in cpat.elems) and n <= 4 and k <= 3:
        if kind == "set":
            # In a flattened HashSet (join-semilattice with bottom = empty S() or unit),
            # each pattern slot matches ANY subset sub_j <= items such that union(sub_j) [U rest] == items!
            item_list = list(items)
            all_subsets: list[tuple[Term, ...]] = []
            for bits in range(1 << n):
                all_subsets.append(tuple(item_list[i] for i in range(n) if (bits >> i) & 1))
            out_s: list[dict[str, BoundVal]] = []
            item_set = set(items)
            for chosen_subs in product(all_subsets, repeat=k):
                union_set: set[Term] = set()
                for sb in chosen_subs:
                    union_set.update(sb)
                if cpat.rest_var is None and union_set != item_set:
                    continue
                sub_terms = [_make_sub_term(lang, flatten_ctor, sb) for sb in chosen_subs]
                envs = [env]
                for pe, st in zip(cpat.elems, sub_terms):
                    nxt: list[dict[str, BoundVal]] = []
                    for e in envs:
                        nxt.extend(match_pat(lang, pe, st, e, tmap, binders))
                    envs = nxt
                    if not envs:
                        break
                if not envs:
                    continue
                if cpat.rest_var is None:
                    out_s.extend(envs)
                else:
                    base_rem = item_set - union_set
                    u_list = sorted(union_set, key=term_key)
                    for bits in range(1 << len(u_list)):
                        kept = [u_list[i] for i in range(len(u_list)) if (bits >> i) & 1]
                        rem = tuple(base_rem) + tuple(kept)
                        for e in envs:
                            out_s.extend(bind_rest(e, rem))
            return out_s
        if kind == "bag":
            # Assign each of the n items to one of k slots (or to rest if rest_var is present)!
            n_buckets = k + (1 if cpat.rest_var is not None else 0)
            out_b: list[dict[str, BoundVal]] = []
            seen_part: set[tuple[str, ...]] = set()
            for assign in product(range(n_buckets), repeat=n):
                buckets: list[list[Term]] = [[] for _ in range(n_buckets)]
                for it, bidx in zip(items, assign):
                    buckets[bidx].append(it)
                # Canonical partition key (dedup identical multiset splits)
                pkey = tuple(",".join(term_key(x) for x in _canon_items("bag", bk)) for bk in buckets)
                if pkey in seen_part:
                    continue
                seen_part.add(pkey)
                sub_terms = [_make_sub_term(lang, flatten_ctor, tuple(buckets[j])) for j in range(k)]
                envs = [env]
                for pe, st in zip(cpat.elems, sub_terms):
                    nxt = []
                    for e in envs:
                        nxt.extend(match_pat(lang, pe, st, e, tmap, binders))
                    envs = nxt
                    if not envs:
                        break
                if not envs:
                    continue
                if cpat.rest_var is None:
                    out_b.extend(envs)
                else:
                    for e in envs:
                        out_b.extend(bind_rest(e, tuple(buckets[k])))
            return out_b
        if kind == "vec":
            # Ordered contiguous partition of items into k slices (+ optional rest suffix)!
            def gen_splits(pos: int, slots_left: int):
                if slots_left == 0:
                    if cpat.rest_var is None:
                        if pos == n:
                            yield [], ()
                    else:
                        yield [], items[pos:]
                    return
                for end in range(pos, n + 1):
                    for tail_slices, rest_items in gen_splits(end, slots_left - 1):
                        yield [items[pos:end]] + tail_slices, rest_items
            out_v: list[dict[str, BoundVal]] = []
            for slices, rest_items in gen_splits(0, k):
                sub_terms = [_make_sub_term(lang, flatten_ctor, sl) for sl in slices]
                envs = [env]
                for pe, st in zip(cpat.elems, sub_terms):
                    nxt = []
                    for e in envs:
                        nxt.extend(match_pat(lang, pe, st, e, tmap, binders))
                    envs = nxt
                    if not envs:
                        break
                if not envs:
                    continue
                if cpat.rest_var is None:
                    out_v.extend(envs)
                else:
                    for e in envs:
                        out_v.extend(bind_rest(e, rest_items))
            return out_v

    # --- VEC: ordered prefix + rest suffix ---
    if kind == "vec":
        if cpat.rest_var is None and n != k:
            return []
        if cpat.rest_var is not None and n < k:
            return []
        envs = [env]
        for pe, it in zip(cpat.elems, items[:k]):
            nxt: list[dict[str, BoundVal]] = []
            for e in envs:
                nxt.extend(match_pat(lang, pe, it, e, tmap, binders))
            envs = nxt
            if not envs:
                return []
        if cpat.rest_var is None:
            return envs
        out: list[dict[str, BoundVal]] = []
        for e in envs:
            out.extend(bind_rest(e, items[k:]))
        return out

    # --- BAG: multiset distinct-index permutations ---
    if kind == "bag":
        if cpat.rest_var is None and n != k:
            return []
        if cpat.rest_var is not None and n < k:
            return []
        out = []
        seen_c: set[tuple[str, ...]] = set()
        for chosen in permutations(range(n), k):
            ck = tuple(term_key(items[i]) for i in chosen)
            if ck in seen_c:
                continue
            seen_c.add(ck)
            envs = [env]
            for pe, idx in zip(cpat.elems, chosen):
                nxt = []
                for e in envs:
                    nxt.extend(match_pat(lang, pe, items[idx], e, tmap, binders))
                envs = nxt
                if not envs:
                    break
            if not envs:
                continue
            if cpat.rest_var is None:
                out.extend(envs)
            else:
                cset = set(chosen)
                rem = tuple(items[i] for i in range(n) if i not in cset)
                for e in envs:
                    out.extend(bind_rest(e, rem))
        return out

    # --- SET: idempotent join-semilattice surjections / union splits ---
    if kind == "set":
        if k > 0 and n == 0:
            return []
        if k == 0:
            if cpat.rest_var is None:
                return [env] if n == 0 else []
            return bind_rest(env, items)
        out = []
        item_set = set(items)
        for chosen_items in product(items, repeat=k):
            matched_set = set(chosen_items)
            if cpat.rest_var is None and matched_set != item_set:
                continue
            envs = [env]
            for pe, it in zip(cpat.elems, chosen_items):
                nxt = []
                for e in envs:
                    nxt.extend(match_pat(lang, pe, it, e, tmap, binders))
                envs = nxt
                if not envs:
                    break
            if not envs:
                continue
            if cpat.rest_var is None:
                out.extend(envs)
            else:
                base_rem = item_set - matched_set
                m_list = sorted(matched_set, key=term_key)
                # Every subset K of matched_set can ALSO remain in rest (since {a} U {a, ...} = {a, ...})!
                for bits in range(1 << len(m_list)):
                    kept = [m_list[i] for i in range(len(m_list)) if (bits >> i) & 1]
                    rem = tuple(base_rem) + tuple(kept)
                    for e in envs:
                        out.extend(bind_rest(e, rem))
        return out

    raise ValueError(kind)


def instantiate_pat(
    lang: LangSpec,
    pat: Pat,
    env: dict[str, BoundVal],
    tmap: dict[str, Sort],
    binders: tuple[str | None, ...] = (),
    expected_coll_elem: Sort | None = None,
) -> Term | None:
    cmap = lang.ctor_map()

    if isinstance(pat, PBV):
        return BV(pat.idx)

    if isinstance(pat, PHoasApp):
        # Instantiate ?body[x] by substituting env[x] for BV(0) in captured open body!
        if pat.meta_var not in env or pat.arg_var not in env:
            return None
        bv_body = env[pat.meta_var]
        arg_t = _adapt_val(env[pat.arg_var], binders)
        if arg_t is None:
            return None
        if len(bv_body.binders) == len(binders) + 1:
            return norm_term(lang, subst(bv_body.term, 0, arg_t))
        return None

    if isinstance(pat, PVar):
        if pat.name not in env:
            return None
        ad = _adapt_val(env[pat.name], binders)
        return norm_term(lang, ad) if ad is not None else None

    if isinstance(pat, PLam):
        b = instantiate_pat(lang, pat.body, env, tmap, binders + (pat.binder_name,))
        return Lam(b) if b is not None else None

    if isinstance(pat, PSubst):
        arg_v = instantiate_pat(lang, pat.arg, env, tmap, binders)
        if arg_v is None:
            return None
        if isinstance(pat.body, PVar) and pat.body.name in env:
            bv = env[pat.body.name]
            if len(bv.binders) == len(binders) + 1:
                return norm_term(lang, subst(bv.term, 0, arg_v))
            if isinstance(bv.term, Lam):
                ad = _adapt_val(bv, binders)
                if ad is not None and isinstance(ad, Lam):
                    return norm_term(lang, subst(ad.body, 0, arg_v))
        body_v = instantiate_pat(lang, pat.body, env, tmap, binders)
        if body_v is None or not isinstance(body_v, Lam):
            return None
        return norm_term(lang, subst(body_v.body, 0, arg_v))

    if isinstance(pat, PCollLit):
        es = expected_coll_elem
        items: list[Term] = []
        for e in pat.elems:
            ev = instantiate_pat(lang, e, env, tmap, binders)
            if ev is None:
                return None
            items.append(ev)
        if pat.rest_var is not None:
            if pat.rest_var not in env:
                return None
            rv = _adapt_val(env[pat.rest_var], binders)
            if rv is None or not isinstance(rv, CollTerm) or rv.kind != pat.kind:
                return None
            es = es or rv.elem_sort
            items.extend(rv.items)
        if es is None:
            return None
        return CollTerm(pat.kind, es, _canon_items(pat.kind, items))

    if isinstance(pat, PCon):
        c = cmap.get(pat.name)
        if c is None or len(pat.args) != len(c.params):
            return None
        targs = tuple(sort_subst(SortVar(tp), tmap) for tp in c.type_params)
        if c.is_coll_ctor:
            assert len(pat.args) == 1 and isinstance(pat.args[0], PCollLit)
            ct = instantiate_pat(lang, pat.args[0], env, tmap, binders, expected_coll_elem=c.coll_elem_sort)
            if ct is None or not isinstance(ct, CollTerm):
                return None
            return norm_term(lang, Con(c.name, (ct,)))
        args: list[Term] = []
        for pa in pat.args:
            av = instantiate_pat(lang, pa, env, tmap, binders)
            if av is None:
                return None
            args.append(av)
        return norm_term(lang, Con(c.name, tuple(args), type_args=targs))

    raise TypeError(f"cannot instantiate pattern {pat!r}")


# =============================================================================
# 4. UNIVERSAL REFERENCE CALCULATOR (EQUATIONS, STEPS, JUDGMENTS, MODAL)
# =============================================================================

@dataclass
class RefCalc:
    lang: LangSpec
    max_eq_nodes: int = 120
    max_eq_depth: int = 5
    max_term_size: int = 26
    max_reach_steps: int = 6
    max_reach_states: int = 80
    max_judg_depth: int = 6

    def __post_init__(self):
        self.cmap = self.lang.ctor_map()
        self.jmap = self.lang.judg_map()
        self.ambiguous_rules: list[str] = []
        self.resolved_eqs: list[ResolvedRule] = []
        for eq in self.lang.equations:
            rs, amb = resolve_rule_readings(self.lang, eq.name, eq.var_sorts, eq.premises, eq.lhs, eq.rhs, eq.type_params, eq.decl_stage)
            if amb: self.ambiguous_rules.append(eq.name)
            self.resolved_eqs.extend(rs)
        self.resolved_rws: list[ResolvedRule] = []
        for rw in self.lang.rewrites:
            rs, amb = resolve_rule_readings(self.lang, rw.name, rw.var_sorts, rw.premises, rw.lhs, rw.rhs, rw.type_params, rw.decl_stage)
            if amb: self.ambiguous_rules.append(rw.name)
            self.resolved_rws.extend(rs)
        # Resolve bare collection congruences using Law 1 + Law 3 (literal owners at cg.decl_stage!)
        self.resolved_congs: list[tuple[CongSpec, list[CtorSpec]]] = []
        for cg in self.lang.congruences:
            c = self.cmap[cg.ctor_name]
            if c.is_coll_ctor and cg.bare_coll_syntax:
                assert c.coll_kind is not None
                owners, amb = literal_owners(self.lang, c.coll_kind, c.coll_elem_sort, cg.decl_stage)
                if amb: self.ambiguous_rules.append(cg.name)
                self.resolved_congs.append((cg, owners))
            else:
                self.resolved_congs.append((cg, [c]))
        # Resolve nested bare collections inside Inference rules
        self.resolved_infs: list[tuple[InferSpec, tuple[Pat, ...]]] = []
        for inf in self.lang.inferences:
            jd = self.jmap[inf.pred]
            vs_simple = {k: v for k, v in inf.var_sorts if not isinstance(v, tuple)}
            per_a = []
            for s_exp, a_pat in zip(jd.all_sorts, inf.args):
                res_a, amb = _resolve_nested_colls(self.lang, a_pat, s_exp, vs_simple, {}, inf.decl_stage)
                if amb: self.ambiguous_rules.append(inf.name)
                per_a.append(res_a)
            for comb in _cartesian(per_a):
                self.resolved_infs.append((inf, tuple(comb)))

        self._eq_cache: dict[tuple[Sort, Term], tuple[frozenset[Term], bool]] = {}
        self._eq_nb_cache: dict[tuple[Sort, Term], tuple[frozenset[Term], bool]] = {}
        self._succ_cache: dict[tuple[Sort, Term, InternalMode], tuple[dict[Term, Term], bool]] = {}
        self._cond_eq_depth: int = 0
        self.has_conditional_eqs = any(len(e.premises) > 0 for e in self.resolved_eqs)

    def check_fresh(self, name_val: Term, target_val: Term) -> bool:
        if isinstance(name_val, BV):
            return name_val.idx not in free_bvs(target_val, 0)
        if isinstance(name_val, FN):
            return name_val.name not in free_fns(target_val)
        return False

    # ---- Bounded Least-Fixed-Point Judgment Evaluator (relations & functional modes, fresh + with!) ----
    def eval_judgment(
        self,
        pred: str,
        in_args: tuple[Term, ...],
        internal: InternalMode = "presentation",
        hyps: tuple[tuple[str, tuple[Term, ...]], ...] = (),
        fresh_ctr: int = 0,
        visited: frozenset = frozenset(),
        depth: int = 0,
    ) -> tuple[set[tuple[Term, ...]], bool]:
        """Compute all derivable output tuples `outs` for `pred(in_args...) -> (outs...)`
        (or `{()}` when `pred` is a pure relation with 0 output args and holds!).
        Returns `(set_of_output_tuples, complete)`.
        """
        jd = self.jmap.get(pred)
        if jd is None or depth > self.max_judg_depth:
            return set(), False
        n_in = len(jd.in_sorts)
        assert len(in_args) == n_in
        norm_in = tuple(norm_term(self.lang, a) for a in in_args)
        gkey = (pred, norm_in, hyps)
        if gkey in visited:
            return set(), True  # cycle in least fixed point contributes nothing new!
        visited2 = visited | {gkey}

        results: set[tuple[Term, ...]] = set()
        complete = True

        # 1. Check local hypotheses (`with ...`) — purely syntactic!
        for hp, hargs in hyps:
            if hp != pred or len(hargs) != len(jd.all_sorts):
                continue
            h_in = tuple(norm_term(self.lang, x) for x in hargs[:n_in])
            h_out = tuple(norm_term(self.lang, x) for x in hargs[n_in:])
            if h_in == norm_in:
                results.add(h_out)

        # 2. Try every Inference rule for `pred` (receives exact syntactic `norm_in`!)
        for inf, conc_args in self.resolved_infs:
            if inf.pred != pred:
                continue
            in_pats = conc_args[:n_in]
            out_pats = conc_args[n_in:]
            envs: list[dict[str, BoundVal]] = [{}]
            for pa, ta in zip(in_pats, norm_in):
                nxt: list[dict[str, BoundVal]] = []
                for e in envs:
                    nxt.extend(match_pat(self.lang, pa, ta, e, {}))
                envs = nxt
                if not envs:
                    break
            for env in envs:
                # Satisfy premises left-to-right (premises may bind output variables!)
                sat_envs, p_comp = self._solve_infer_premises(
                    inf.premises, env, internal, hyps, fresh_ctr, visited2, depth
                )
                if not p_comp:
                    complete = False
                for senv in sat_envs:
                    outs: list[Term] = []
                    ok_o = True
                    for op in out_pats:
                        ov = instantiate_pat(self.lang, op, senv, {})
                        if ov is None:
                            ok_o = False; break
                        outs.append(norm_term(self.lang, ov))
                    if ok_o:
                        results.add(tuple(outs))
        return results, complete

    def _solve_infer_premises(
        self,
        prems: tuple[Premise, ...],
        env: dict[str, BoundVal],
        internal: InternalMode,
        hyps: tuple[tuple[str, tuple[Term, ...]], ...],
        fresh_ctr: int,
        visited: frozenset,
        depth: int,
    ) -> tuple[list[dict[str, BoundVal]], bool]:
        if not prems:
            return [env], True
        head, tail = prems[0], prems[1:]
        complete = True
        mid_envs: list[dict[str, BoundVal]] = []

        if isinstance(head, JudgPrem):
            jd = self.jmap[head.pred]
            n_in = len(jd.in_sorts)
            in_vals: list[Term] = []
            for p_in in head.args[:n_in]:
                v = instantiate_pat(self.lang, p_in, env, {})
                if v is None:
                    return [], True
                in_vals.append(v)
            outs_set, jc = self.eval_judgment(head.pred, tuple(in_vals), internal, hyps, fresh_ctr, visited, depth + 1)
            if not jc:
                complete = False
            out_pats = head.args[n_in:]
            for out_tup in outs_set:
                envs_o = [env]
                for op, ov in zip(out_pats, out_tup):
                    nxt: list[dict[str, BoundVal]] = []
                    for e in envs_o:
                        nxt.extend(match_pat(self.lang, op, ov, e, {}))
                    envs_o = nxt
                mid_envs.extend(envs_o)

        elif isinstance(head, FreshWithPrem):
            # Introduce a fresh free name `FN(__fr{fresh_ctr}, head.sort)`!
            fr = FN(f"__fr{fresh_ctr}", head.sort)
            env_fr = dict(env)
            env_fr[head.var] = BoundVal((), fr)
            # Instantiate hypotheses with `fr`
            new_hyps_list = list(hyps)
            ok_h = True
            for hp in head.hyps:
                h_args: list[Term] = []
                for ha in hp.args:
                    hv = instantiate_pat(self.lang, ha, env_fr, {})
                    if hv is None:
                        ok_h = False; break
                    h_args.append(norm_term(self.lang, hv))
                if not ok_h:
                    break
                new_hyps_list.append((hp.pred, tuple(h_args)))
            if ok_h:
                sub_envs, sc = self._solve_infer_premises(
                    head.body, env_fr, internal, tuple(new_hyps_list), fresh_ctr + 1, visited, depth + 1
                )
                if not sc:
                    complete = False
                # Escape check: any newly bound outer vars MUST NOT mention `fr`!
                for se in sub_envs:
                    clean_e = {k: v for k, v in se.items() if k != head.var}
                    if all(fr.name not in free_fns(v.term) for v in clean_e.values()):
                        mid_envs.append(clean_e)
        else:
            ok, pc = self._check_premises((head,), env, {}, internal, depth=depth + 1)
            if not pc:
                complete = False
            if ok:
                mid_envs.append(env)

        final_envs: list[dict[str, BoundVal]] = []
        for me in mid_envs:
            f_e, tc = self._solve_infer_premises(tail, me, internal, hyps, fresh_ctr, visited, depth)
            if not tc:
                complete = False
            final_envs.extend(f_e)
        return final_envs, complete

    def query_judgment_ground(
        self, pred: str, args: tuple[Term, ...], internal: InternalMode = "presentation"
    ) -> Literal["yes", "no", "unknown"]:
        jd = self.jmap[pred]
        n_in = len(jd.in_sorts)
        in_a = tuple(norm_term(self.lang, x) for x in args[:n_in])
        out_a = tuple(norm_term(self.lang, x) for x in args[n_in:])
        outs, comp = self.eval_judgment(pred, in_a, internal=internal)
        if out_a in outs:
            return "yes"
        return "no" if comp else "unknown"

    # ---- Equational closure (including AC/semilattice/monoid flatten sub-cuts!) ----
    def _eq_neighbors(
        self, term: Term, sort: Sort, allow_cond_fn=None, skip_coll_eq: str | None = None, root_only: bool = False
    ) -> tuple[set[Term] | frozenset[Term], bool]:
        cacheable = (allow_cond_fn is None and skip_coll_eq is None and not root_only)
        if cacheable:
            hit = self._eq_nb_cache.get((sort, term))
            if hit is not None:
                return hit
        out: set[Term] = set()
        complete = True

        for eq in self.resolved_eqs:
            if eq.lhs_sort != sort or eq.rhs_sort != sort:
                continue
            for p_from, p_to in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
                for env in match_pat(self.lang, p_from, term, {}, eq.type_map):
                    if any(v not in env for v in eq.var_sorts):
                        complete = False
                        continue
                    if eq.premises:
                        if allow_cond_fn is None:
                            complete = False
                            continue
                        ok, pc = allow_cond_fn(eq.premises, env, eq.type_map)
                        if not pc: complete = False
                        if not ok: continue
                    res = instantiate_pat(self.lang, p_to, env, eq.type_map)
                    if res is None:
                        complete = False
                        continue
                    if term_size(res) > self.max_term_size:
                        complete = False; continue
                    out.add(norm_term(self.lang, res))

        # Flattened HashSet idempotence expansion: x = C(x, x) = C(x, y) for each direct eq neighbor y of x!
        if out and not (isinstance(term, Con) and (self.cmap.get(term.name) is not None and self.cmap[term.name].is_coll_ctor)):
            for c in self.lang.ctors:
                if c.is_coll_ctor and c.coll_kind == "set" and c.flatten and c.result_sort == sort and c.coll_elem_sort == sort:
                    for nb in list(out):
                        if nb != term:
                            cand = norm_term(self.lang, Con(c.name, (CollTerm("set", sort, _canon_items("set", [term, nb])),)))
                            if term_size(cand) <= self.max_term_size:
                                out.add(cand)
                            else:
                                complete = False

        if root_only:
            return out, complete

        if isinstance(term, CollTerm):
            for i, it in enumerate(term.items):
                sns, sc = self._eq_neighbors(it, term.elem_sort, allow_cond_fn)
                if not sc: complete = False
                for sn in sns:
                    cand = CollTerm(term.kind, term.elem_sort, _canon_items(term.kind, list(term.items[:i]) + [sn] + list(term.items[i + 1 :])))
                    if term_size(cand) <= self.max_term_size: out.add(cand)
                    else: complete = False
        elif isinstance(term, Con):
            c = self.cmap.get(term.name)
            if c is not None:
                smap = dict(zip(c.type_params, term.type_args))
                if c.is_coll_ctor:
                    ct = term.args[0]
                    assert isinstance(ct, CollTerm)
                    ces = c.coll_elem_sort
                    assert ces is not None
                    for i, it in enumerate(ct.items):
                        sns, sc = self._eq_neighbors(it, ces, allow_cond_fn)
                        if not sc: complete = False
                        for sn in sns:
                            new_ct = CollTerm(ct.kind, ces, _canon_items(ct.kind, list(ct.items[:i]) + [sn] + list(ct.items[i + 1 :])))
                            cand = norm_term(self.lang, Con(c.name, (new_ct,)))
                            if term_size(cand) <= self.max_term_size: out.add(cand)
                            else: complete = False
                    if c.flatten and len(ct.items) >= 3 and c.name != skip_coll_eq:
                        # Sub-collection root-equation congruence under flatten (elements already handled above!)
                        sub_cache: dict[Term, tuple[set[Term], bool]] = {}
                        for sub_t, make_cand in self._flatten_cuts(c, ct.items, include_singletons=False):
                            cached = sub_cache.get(sub_t)
                            if cached is None:
                                cached = self._eq_neighbors(sub_t, ces, allow_cond_fn, skip_coll_eq=c.name, root_only=True)
                                sub_cache[sub_t] = cached
                            sns, sc = cached
                            if not sc: complete = False
                            for sn in sns:
                                cand = make_cand(sn)
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
                else:
                    for i, (param, arg) in enumerate(zip(c.params, term.args)):
                        if isinstance(param, PlainParam):
                            sns, sc = self._eq_neighbors(arg, sort_subst(param.sort, smap), allow_cond_fn)
                            if not sc: complete = False
                            for sn in sns:
                                cand = norm_term(self.lang, Con(c.name, term.args[:i] + (sn,) + term.args[i + 1 :], type_args=term.type_args))
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
                        elif isinstance(param, CollParam):
                            sns, sc = self._eq_neighbors(arg, CollSort(param.kind, sort_subst(param.elem_sort, smap)), allow_cond_fn)
                            if not sc: complete = False
                            for sn in sns:
                                cand = norm_term(self.lang, Con(c.name, term.args[:i] + (sn,) + term.args[i + 1 :], type_args=term.type_args))
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
                        elif isinstance(param, BinderParam):
                            cur, k = arg, len(param.binder_sorts)
                            ok_l = True
                            for _ in range(k):
                                if not isinstance(cur, Lam): ok_l = False; break
                                cur = cur.body
                            if ok_l:
                                sns, sc = self._eq_neighbors(cur, sort_subst(param.body_sort, smap), allow_cond_fn)
                                if not sc: complete = False
                                for sn in sns:
                                    w = sn
                                    for _ in range(k): w = Lam(w)
                                    cand = norm_term(self.lang, Con(c.name, term.args[:i] + (w,) + term.args[i + 1 :], type_args=term.type_args))
                                    if term_size(cand) <= self.max_term_size: out.add(cand)
                                    else: complete = False
        if cacheable:
            res_nb = (frozenset(out), complete)
            self._eq_nb_cache[(sort, term)] = res_nb
            return res_nb
        return out, complete

    def _flatten_cuts(self, c: CtorSpec, items: tuple[Term, ...], include_singletons: bool = False):
        """Yield `(sub_term, lambda new_sub -> rebuilt_norm_term)` for algebraic flatten cuts."""
        kind = c.coll_kind
        ces = c.coll_elem_sort
        assert kind is not None and ces is not None
        n = len(items)
        if kind == "bag":
            seen_s: set[tuple[str, ...]] = set()
            for sub_k in range(2, n):
                for idxs in combinations(range(n), sub_k):
                    sk = tuple(term_key(items[j]) for j in idxs)
                    if sk in seen_s: continue
                    seen_s.add(sk)
                    sub_t = Con(c.name, (CollTerm("bag", ces, tuple(items[j] for j in idxs)),))
                    iset = set(idxs)
                    rem = [items[j] for j in range(n) if j not in iset]
                    yield sub_t, (lambda sn, r=rem: norm_term(self.lang, Con(c.name, (CollTerm("bag", ces, _canon_items("bag", r + [sn])),))))
        elif kind == "set":
            # Join-semilattice cuts: any subset `sub` (size 1..n) with any subset `kept` of `sub` remaining in `rem`!
            # Skip (sub=all, kept=empty) since root rewrite already handles stepping the whole set!
            lo = 1 if include_singletons else 2
            for sub_k in range(lo, n + 1):
                for idxs in combinations(range(n), sub_k):
                    sub_items = tuple(items[j] for j in idxs)
                    sub_t = sub_items[0] if len(sub_items) == 1 else Con(c.name, (CollTerm("set", ces, sub_items),))
                    iset = set(idxs)
                    base_rem = [items[j] for j in range(n) if j not in iset]
                    for bits in range(1 << sub_k):
                        if sub_k == n and bits == 0:
                            continue  # whole set without keeping any element = root!
                        kept = [sub_items[b] for b in range(sub_k) if (bits >> b) & 1]
                        rem = base_rem + kept
                        yield sub_t, (lambda sn, r=rem: norm_term(self.lang, Con(c.name, (CollTerm("set", ces, _canon_items("set", r + [sn])),))))
        elif kind == "vec":
            # Free semigroup prefix/contiguous slices (for head congruence we only use prefixes in raw_step1,
            # here for equational congruence we cover all contiguous slices [i:j] of len 2..n-1)
            for i in range(n):
                for j in range(i + 2, n + 1):
                    if i == 0 and j == n: continue
                    sub_t = Con(c.name, (CollTerm("vec", ces, items[i:j]),))
                    pre, post = list(items[:i]), list(items[j:])
                    yield sub_t, (lambda sn, a=pre, b=post: norm_term(self.lang, Con(c.name, (CollTerm("vec", ces, tuple(a + [sn] + b)),))))

    def eq_class(self, sort: Sort, term: Term) -> tuple[frozenset[Term], bool]:
        t0 = norm_term(self.lang, term)
        key = (sort, t0)
        if key in self._eq_cache:
            return self._eq_cache[key]
        if not self.resolved_eqs:
            res = (frozenset([t0]), True)
            self._eq_cache[key] = res
            return res
        if self.has_conditional_eqs:
            if self._cond_eq_depth >= 2:
                return frozenset([t0]), False
            res = self._eq_class_conditional(sort, t0)
            if self._cond_eq_depth == 0:
                self._eq_cache[key] = res
            return res
        seen: set[Term] = {t0}
        q: deque[tuple[Term, int]] = deque([(t0, 0)])
        complete = True
        while q:
            cur, d = q.popleft()
            ns, c_ok = self._eq_neighbors(cur, sort)
            if not c_ok: complete = False
            if d >= self.max_eq_depth:
                if any(x not in seen for x in ns): complete = False
                continue
            for nxt in sorted(ns, key=term_key):
                if nxt not in seen:
                    if len(seen) >= self.max_eq_nodes:
                        complete = False; break
                    seen.add(nxt); q.append((nxt, d + 1))
            if len(seen) >= self.max_eq_nodes:
                complete = False
                break
        res = (frozenset(seen), complete)
        if complete:
            for x in seen:
                self._eq_cache[(sort, x)] = res
        else:
            self._eq_cache[key] = res
        return res

    def _eq_class_conditional(self, sort: Sort, t0: Term) -> tuple[frozenset[Term], bool]:
        self._cond_eq_depth += 1
        try:
            seen: set[Term] = {t0}
            complete = True
            for _ in range(3):
                prev = len(seen)
                def allow_cond(prems, env, tmap):
                    return self._check_premises(prems, env, tmap, internal="equational", depth=2)
                q: deque[tuple[Term, int]] = deque((x, 0) for x in sorted(seen, key=term_key))
                while q:
                    cur, d = q.popleft()
                    if d >= min(self.max_eq_depth, 3): continue
                    ns, c_ok = self._eq_neighbors(cur, sort, allow_cond_fn=allow_cond)
                    if not c_ok: complete = False
                    for nxt in sorted(ns, key=term_key):
                        if nxt not in seen:
                            if len(seen) >= self.max_eq_nodes: complete = False; break
                            seen.add(nxt); q.append((nxt, d + 1))
                    if len(seen) >= self.max_eq_nodes:
                        complete = False
                        break
                if len(seen) == prev or len(seen) >= self.max_eq_nodes: break
            else:
                complete = False
            return frozenset(seen), complete
        finally:
            self._cond_eq_depth -= 1

    def are_equal(self, sort: Sort, t1: Term, t2: Term) -> Literal["yes", "no", "unknown"]:
        n1, n2 = norm_term(self.lang, t1), norm_term(self.lang, t2)
        if n1 == n2: return "yes"
        ec1, c1 = self.eq_class(sort, n1)
        if n2 in ec1: return "yes"
        ec2, c2 = self.eq_class(sort, n2)
        if ec1 & ec2: return "yes"
        return "no" if (c1 and c2) else "unknown"

    def canon_rep(self, sort: Sort, t: Term) -> tuple[Term, bool]:
        ec, comp = self.eq_class(sort, t)
        return min(ec, key=term_key), comp

    # ---- Premise checking (Step, Path, Fresh, ForAll, Judgment) ----
    def _check_premises(
        self,
        prems: tuple[Premise, ...],
        env: dict[str, BoundVal],
        tmap: dict[str, Sort],
        internal: InternalMode,
        depth: int = 0,
    ) -> tuple[bool, bool]:
        if depth > 4:
            return False, False
        complete = True
        for pr in prems:
            if isinstance(pr, FreshPrem):
                if pr.var not in env: return False, complete
                nv = env[pr.var].term
                tv = instantiate_pat(self.lang, pr.target, env, tmap)
                if tv is None or not self.check_fresh(nv, tv):
                    return False, complete
            elif isinstance(pr, ForAllPrem):
                if pr.coll_var not in env: return False, complete
                cv = env[pr.coll_var].term
                if not isinstance(cv, CollTerm): return False, complete
                for elem in cv.items:
                    sub_e = dict(env)
                    sub_e[pr.elem_var] = BoundVal(env[pr.coll_var].binders, elem)
                    ok, sc = self._check_premises((pr.body,), sub_e, tmap, internal, depth + 1)
                    if not sc: complete = False
                    if not ok: return False, complete
            elif isinstance(pr, JudgPrem):
                jd = self.jmap[pr.pred]
                n_in = len(jd.in_sorts)
                in_vals: list[Term] = []
                for p_in in pr.args[:n_in]:
                    v = instantiate_pat(self.lang, p_in, env, tmap)
                    if v is None: return False, complete
                    in_vals.append(v)
                outs_set, jc = self.eval_judgment(pr.pred, tuple(in_vals), internal=internal, depth=depth + 1)
                if not jc: complete = False
                out_pats = pr.args[n_in:]
                matched_any = False
                for out_tup in outs_set:
                    cand_tups: list[tuple[Term, ...]] = [out_tup]
                    if internal == "equational" and self.resolved_eqs and jd.out_sorts:
                        per_o = []
                        for s_o, o_v in zip(jd.out_sorts, out_tup):
                            ec, c_ec = self.eq_class(s_o, o_v)
                            if not c_ec: complete = False
                            per_o.append(list(ec))
                        cand_tups = list(product(*per_o))
                    for c_out in cand_tups:
                        envs_o = [env]
                        for op, ov in zip(out_pats, c_out):
                            nxt = []
                            for e in envs_o:
                                nxt.extend(match_pat(self.lang, op, ov, e, tmap))
                            envs_o = nxt
                        if envs_o:
                            env.update(envs_o[0])
                            matched_any = True
                            break
                    if matched_any:
                        break
                if not matched_any:
                    return False, complete
            elif isinstance(pr, PathPrem):
                lv = instantiate_pat(self.lang, pr.lhs, env, tmap)
                rv = instantiate_pat(self.lang, pr.rhs, env, tmap)
                if lv is None or rv is None: return False, complete
                psort = infer_sort(self.lang, lv) or infer_sort(self.lang, rv)
                if psort is None: return False, complete
                ans = self.reach_check(psort, lv, rv, internal=internal) if depth < 2 else "unknown"
                if ans == "no": return False, complete
                if ans == "unknown": return False, False
            elif isinstance(pr, StepPrem):
                lv = instantiate_pat(self.lang, pr.lhs, env, tmap)
                rv = instantiate_pat(self.lang, pr.rhs, env, tmap)
                if lv is None or rv is None: return False, complete
                psort = infer_sort(self.lang, lv) or infer_sort(self.lang, rv)
                if psort is None: return False, complete
                if internal == "presentation":
                    direct, dc = self.raw_step1(psort, lv, internal=internal, depth=depth + 1)
                    if rv in direct: continue
                    if not dc: complete = False
                    return False, complete
                else:
                    ec_l, cl = self.eq_class(psort, lv)
                    ec_r, cr = self.eq_class(psort, rv)
                    found, sc = False, (cl and cr)
                    for l_alt in ec_l:
                        direct, dc = self.raw_step1(psort, l_alt, internal=internal, depth=depth + 1)
                        if not dc: sc = False
                        if direct & ec_r: found = True; break
                        for r_alt in direct:
                            eq_res = self.are_equal(psort, r_alt, rv)
                            if eq_res == "yes": found = True; break
                            if eq_res == "unknown": sc = False
                        if found: break
                    if not found:
                        return False, complete and sc
            else:
                raise TypeError(pr)
        return True, complete

    # ---- Direct 1-step rewrite (root + declared congruence frames) ----
    def raw_step1(
        self,
        sort: Sort,
        term: Term,
        internal: InternalMode = "presentation",
        depth: int = 0,
        skip_coll_cong: str | None = None,
    ) -> tuple[set[Term], bool]:
        if depth > 4:
            return set(), False
        t0 = norm_term(self.lang, term)
        out: set[Term] = set()
        complete = True

        for rw in self.resolved_rws:
            if rw.lhs_sort != sort:
                continue
            for env in match_pat(self.lang, rw.lhs, t0, {}, rw.type_map):
                env_work = dict(env)
                if rw.premises:
                    ok, pc = self._check_premises(rw.premises, env_work, rw.type_map, internal=internal, depth=depth)
                    if not pc: complete = False
                    if not ok: continue
                res = instantiate_pat(self.lang, rw.rhs, env_work, rw.type_map)
                if res is None: continue
                if term_size(res) > self.max_term_size:
                    complete = False; continue
                out.add(norm_term(self.lang, res))

        for cg, target_ctors in self.resolved_congs:
            ref_c = self.cmap[cg.ctor_name]
            if ref_c.is_coll_ctor:
                kind = ref_c.coll_kind
                ces = ref_c.coll_elem_sort
                assert kind is not None and ces is not None
                # Raw collection sort congruence when bare_coll_syntax!
                if cg.bare_coll_syntax and sort == CollSort(kind, ces) and isinstance(t0, CollTerm) and t0.kind == kind:
                    idxs = [0] if (kind == "vec" and len(t0.items) > 0) else list(range(len(t0.items)))
                    for i in idxs:
                        subs, sc = self._step_for_frame(ces, t0.items[i], internal, depth + 1)
                        if not sc: complete = False
                        for sn in subs:
                            cand = CollTerm(kind, ces, _canon_items(kind, list(t0.items[:i]) + [sn] + list(t0.items[i + 1 :])))
                            if term_size(cand) <= self.max_term_size: out.add(cand)
                            else: complete = False
                # Carrier congruence on ONLY the resolved owner constructors!
                for c in target_ctors:
                    if c.name == skip_coll_cong:
                        continue
                    if sort != c.result_sort or not (isinstance(t0, Con) and t0.name == c.name):
                        continue
                    ct = t0.args[0]
                    assert isinstance(ct, CollTerm)
                    items = ct.items
                    if kind == "vec":
                        # Head-position congruence: index 0, plus proper prefixes [0:p] under flatten!
                        if items:
                            subs, sc = self._step_for_frame(ces, items[0], internal, depth + 1)
                            if not sc: complete = False
                            for sn in subs:
                                cand = norm_term(self.lang, Con(c.name, (CollTerm("vec", ces, (sn,) + items[1:]),)))
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
                            if c.flatten:
                                for p_len in range(2, len(items)):
                                    sub_t = Con(c.name, (CollTerm("vec", ces, items[:p_len]),))
                                    subs, sc = self._step_for_frame(ces, sub_t, internal, depth + 1, skip_coll_cong=c.name)
                                    if not sc: complete = False
                                    for sn in subs:
                                        cand = norm_term(self.lang, Con(c.name, (CollTerm("vec", ces, (sn,) + items[p_len:]),)))
                                        if term_size(cand) <= self.max_term_size: out.add(cand)
                                        else: complete = False
                    else:
                        # Bag or Set: single-element steps
                        for i, it in enumerate(items):
                            subs, sc = self._step_for_frame(ces, it, internal, depth + 1)
                            if not sc: complete = False
                            for sn in subs:
                                cand = norm_term(self.lang, Con(c.name, (CollTerm(kind, ces, _canon_items(kind, list(items[:i]) + [sn] + list(items[i + 1 :]))),)))
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
                                if kind == "set":
                                    cand_keep = norm_term(self.lang, Con(c.name, (CollTerm("set", ces, _canon_items("set", list(items) + [sn])),)))
                                    if term_size(cand_keep) <= self.max_term_size: out.add(cand_keep)
                                    else: complete = False
                        # Flatten sub-bag / sub-set cuts (skip redundant re-cutting of same coll!)
                        if c.flatten and len(items) >= 2:
                            for sub_t, make_cand in self._flatten_cuts(c, items, include_singletons=False):
                                subs, sc = self._step_for_frame(ces, sub_t, internal, depth + 1, skip_coll_cong=c.name)
                                if not sc: complete = False
                                for sn in subs:
                                    cand = make_cand(sn)
                                    if term_size(cand) <= self.max_term_size: out.add(cand)
                                    else: complete = False
                            if c.unit is not None:
                                _, c_uec = self.eq_class(ces, Con(c.unit, ()))
                                if not c_uec: complete = False
                                u_subs, usc = self._step_for_frame(ces, Con(c.unit, ()), internal, depth + 1, skip_coll_cong=c.name)
                                if not usc: complete = False
                                for sn in u_subs:
                                    cand = norm_term(self.lang, Con(c.name, (CollTerm(kind, ces, _canon_items(kind, list(items) + [sn])),)))
                                    if term_size(cand) <= self.max_term_size: out.add(cand)
                                    else: complete = False
            else:
                c = ref_c
                if isinstance(t0, Con) and t0.name == c.name:
                    smap = dict(zip(c.type_params, t0.type_args))
                    if sort_subst(c.result_sort, smap) != sort:
                        continue
                    p = c.params[cg.slot_idx]
                    arg = t0.args[cg.slot_idx]
                    if isinstance(p, PlainParam):
                        subs, sc = self._step_for_frame(sort_subst(p.sort, smap), arg, internal, depth + 1)
                        if not sc: complete = False
                        for sn in subs:
                            cand = norm_term(self.lang, Con(c.name, t0.args[: cg.slot_idx] + (sn,) + t0.args[cg.slot_idx + 1 :], type_args=t0.type_args))
                            if term_size(cand) <= self.max_term_size: out.add(cand)
                            else: complete = False
                    elif isinstance(p, BinderParam):
                        cur, k = arg, len(p.binder_sorts)
                        ok_l = True
                        for _ in range(k):
                            if not isinstance(cur, Lam): ok_l = False; break
                            cur = cur.body
                        if ok_l:
                            subs, sc = self._step_for_frame(sort_subst(p.body_sort, smap), cur, internal, depth + 1)
                            if not sc: complete = False
                            for sn in subs:
                                w = sn
                                for _ in range(k): w = Lam(w)
                                cand = norm_term(self.lang, Con(c.name, t0.args[: cg.slot_idx] + (w,) + t0.args[cg.slot_idx + 1 :], type_args=t0.type_args))
                                if term_size(cand) <= self.max_term_size: out.add(cand)
                                else: complete = False
        return out, complete

    def _step_for_frame(
        self, sort: Sort, term: Term, internal: InternalMode, depth: int, skip_coll_cong: str | None = None
    ) -> tuple[set[Term], bool]:
        if internal == "presentation":
            return self.raw_step1(sort, term, internal=internal, depth=depth, skip_coll_cong=skip_coll_cong)
        ec, c_ec = self.eq_class(sort, term)
        out: set[Term] = set()
        comp = c_ec
        for alt in ec:
            s1, c1 = self.raw_step1(sort, alt, internal=internal, depth=depth, skip_coll_cong=skip_coll_cong)
            if not c1: comp = False
            out.update(s1)
        return out, comp

    def successors(self, sort: Sort, term: Term, internal: InternalMode = "presentation") -> tuple[dict[Term, Term], bool]:
        t0 = norm_term(self.lang, term)
        skey = (sort, t0, internal)
        hit = self._succ_cache.get(skey)
        if hit is not None:
            return hit
        ec, c_ec = self.eq_class(sort, t0)
        reps: dict[Term, Term] = {}
        comp = c_ec
        raw_nxts: set[Term] = set()
        for alt in ec:
            s1, c1 = self.raw_step1(sort, alt, internal=internal, depth=0)
            if not c1: comp = False
            raw_nxts.update(s1)
        known_rep: dict[tuple[Sort, Term], tuple[Term, bool]] = {}
        # Each class contributes one representative. The differential tests
        # sample these in order, even when Python changes its set iteration.
        for nxt in sorted(raw_nxts, key=term_key):
            ns = infer_sort(self.lang, nxt) or sort
            kr = known_rep.get((ns, nxt))
            if kr is not None:
                rep, cr = kr
            else:
                ec_n, cr = self.eq_class(ns, nxt)
                rep = min(ec_n, key=term_key)
                for x in ec_n:
                    known_rep.setdefault((ns, x), (rep, cr))
            if not cr: comp = False
            reps.setdefault(rep, nxt)
        res = (reps, comp)
        self._succ_cache[skey] = res
        return res

    def step_check(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation") -> Literal["yes", "no", "unknown"]:
        succs, comp = self.successors(sort, src, internal=internal)
        for sample in succs.values():
            eq = self.are_equal(sort, sample, tgt)
            if eq == "yes": return "yes"
            if eq == "unknown": comp = False
        return "no" if comp else "unknown"

    def reach_graph(self, sort: Sort, start: Term, internal: InternalMode = "presentation"):
        rep0, c0 = self.canon_rep(sort, start)
        visited: dict[Term, int] = {rep0: 0}
        normals: set[Term] = set()
        complete = c0
        has_cycle = False
        q: deque[tuple[Term, int]] = deque([(rep0, 0)])
        while q:
            cur, d = q.popleft()
            succs, sc = self.successors(sort, cur, internal=internal)
            if not sc: complete = False
            if not succs and sc: normals.add(cur)
            for srep in succs.keys():
                if srep in visited:
                    has_cycle = True; continue
                if d + 1 > self.max_reach_steps or len(visited) >= self.max_reach_states:
                    complete = False; continue
                visited[srep] = d + 1
                q.append((srep, d + 1))
        return {
            "start_rep": rep0,
            "visited": visited,
            "normals": normals,
            "complete": complete,
            "outcomes_complete": complete and not has_cycle,
        }

    def eq_dists(self, sort: Sort, term: Term, max_d: int = 3) -> dict[Term, int]:
        """BFS shortest equational distance (in equation rule uses) up to `max_d`."""
        t0 = norm_term(self.lang, term)
        dists: dict[Term, int] = {t0: 0}
        if not self.resolved_eqs or max_d <= 0:
            return dists
        allow_cond = None
        if self.has_conditional_eqs:
            if self._cond_eq_depth >= 2:
                return dists
            self._cond_eq_depth += 1
            def allow_cond(prems, env, tmap):
                return self._check_premises(prems, env, tmap, internal="equational", depth=2)
        try:
            q: deque[tuple[Term, int]] = deque([(t0, 0)])
            while q:
                cur, d = q.popleft()
                if d >= max_d:
                    continue
                ns, _ = self._eq_neighbors(cur, sort, allow_cond_fn=allow_cond)
                for nxt in sorted(ns, key=term_key):
                    if nxt not in dists:
                        if len(dists) >= self.max_eq_nodes:
                            break
                        dists[nxt] = d + 1
                        q.append((nxt, d + 1))
            return dists
        finally:
            if allow_cond is not None:
                self._cond_eq_depth -= 1

    def eq_short_dist(self, sort: Sort, t1: Term, t2: Term, max_d: int = 3) -> int | None:
        """Exact shortest equational proof length (<= max_d rule uses), meet-in-the-middle."""
        n1, n2 = norm_term(self.lang, t1), norm_term(self.lang, t2)
        if n1 == n2:
            return 0
        d1 = self.eq_dists(sort, n1, max_d=max_d)
        if n2 in d1 and d1[n2] <= max_d:
            return d1[n2]
        d2 = self.eq_dists(sort, n2, max_d=max_d)
        best: int | None = None
        for m, c1 in d1.items():
            if m in d2:
                tot = c1 + d2[m]
                if tot <= max_d and (best is None or tot < best):
                    best = tot
        return best

    def judg_short(self, pred: str, args: tuple[Term, ...], internal: InternalMode = "presentation", max_uses: int = 3) -> bool:
        """True if `pred(args)` has an inductive derivation of at most `max_uses` inference steps."""
        jd = self.jmap[pred]
        n_in = len(jd.in_sorts)
        in_a = tuple(norm_term(self.lang, x) for x in args[:n_in])
        out_a = tuple(norm_term(self.lang, x) for x in args[n_in:])
        start_depth = max(0, self.max_judg_depth - max_uses)
        outs, _ = self.eval_judgment(pred, in_a, internal=internal, depth=start_depth)
        return out_a in outs

    def step_short_cost(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation", max_uses: int = 3) -> int | None:
        """Return rule-use count <= max_uses if `src ~> tgt` has a short proof, else None."""
        s0, t0 = norm_term(self.lang, src), norm_term(self.lang, tgt)
        # Fast path: 1 direct rewrite rule use!
        direct, _ = self.raw_step1(sort, s0, internal=internal, depth=0)
        if t0 in direct:
            return 1
        d_src = self.eq_dists(sort, s0, max_d=max_uses - 1)
        d_tgt = self.eq_dists(sort, t0, max_d=max_uses - 1)
        best: int | None = None
        for alt, c1 in d_src.items():
            if c1 + 1 > max_uses:
                continue
            nxt_set, _ = self.raw_step1(sort, alt, internal=internal, depth=0)
            for nxt in sorted(nxt_set, key=term_key):
                if nxt in d_tgt:
                    tot = c1 + 1 + d_tgt[nxt]
                    if tot <= max_uses and (best is None or tot < best):
                        best = tot
                elif c1 + 1 < max_uses:
                    ed = self.eq_short_dist(sort, nxt, t0, max_d=max_uses - c1 - 1)
                    if ed is not None:
                        tot = c1 + 1 + ed
                        if tot <= max_uses and (best is None or tot < best):
                            best = tot
        return best

    def reach_short_cost(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation", max_uses: int = 3) -> int | None:
        """Return rule-use count <= max_uses if `src ~>* tgt` has a short proof, else None."""
        ed0 = self.eq_short_dist(sort, src, tgt, max_d=max_uses)
        if ed0 is not None:
            return ed0
        sc1 = self.step_short_cost(sort, src, tgt, internal=internal, max_uses=max_uses)
        if sc1 is not None:
            return sc1
        # Check 2..max_uses direct rewrite steps (bounded BFS without eq expansion bloat)
        s0, t0 = norm_term(self.lang, src), norm_term(self.lang, tgt)
        dist: dict[Term, int] = {s0: 0}
        q: deque[tuple[Term, int]] = deque([(s0, 0)])
        while q:
            cur, d = q.popleft()
            if d >= max_uses:
                continue
            s1, _ = self.raw_step1(sort, cur, internal=internal, depth=0)
            for nxt in sorted(s1, key=term_key):
                if nxt == t0:
                    return d + 1
                if d + 1 < max_uses:
                    ed = self.eq_short_dist(sort, nxt, t0, max_d=max_uses - (d + 1))
                    if ed is not None:
                        return d + 1 + ed
                if nxt not in dist and len(dist) < 60:
                    dist[nxt] = d + 1
                    q.append((nxt, d + 1))
        return None

    def reach_check(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation") -> Literal["yes", "no", "unknown"]:
        g = self.reach_graph(sort, src, internal=internal)
        comp = g["complete"]
        for vrep in g["visited"].keys():
            eq = self.are_equal(sort, vrep, tgt)
            if eq == "yes": return "yes"
            if eq == "unknown": comp = False
        return "no" if comp else "unknown"

    def modal_dia_point(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation") -> Literal["yes", "no", "unknown"]:
        return self.step_check(sort, src, tgt, internal=internal)

    def modal_box_point(self, sort: Sort, src: Term, tgt: Term, internal: InternalMode = "presentation") -> Literal["yes", "no", "unknown"]:
        succs, comp = self.successors(sort, src, internal=internal)
        all_yes = True
        for sample in succs.values():
            eq = self.are_equal(sort, sample, tgt)
            if eq == "no": return "no"
            if eq == "unknown": all_yes = False
        return "yes" if (comp and all_yes) else "unknown"
