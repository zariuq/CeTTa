#!/usr/bin/env python3
r"""Independent differential fuzzer for random Ind(GSLT) language families.

Tests the four Ind(GSLT) family laws over random growing languages and diagrams,
judged independently by RefCalc plus exact strong bisimulation:

  Topologies:
    - Chain (3-4 stages): S0 -> S1 -> S2 [-> S3], adding random constructors,
      rewrites, equations, judgments, and inferences across stages.
    - Fork with Join (4 stages): S0 -> E1, S0 -> E2, E1 -> J, E2 -> J where
      J = (E1 \/ E2), including cross-branch steps and judgments.
    - Plus TWO unseen future extensions (Unseen1: surprise rewrite, Unseen2:
      surprise equation) that CeTTa never sees during open-family search.

  Query kinds (all 4):
    1. Paths     : (observe declared reach (at s0 "S0" src) (at s0 "S0" tgt))
    2. Judgments : (judgment-at (at s0 (pred arg...)))
    3. Modal +/- : (modal-at declared (at s0 "S0" t) yes/no form)
                   for dia(is u), box bot, box(is u), is u, not(is u)
    4. Behavior  : (observe declared behavior (at s0 "S0" t1) (at s0 "S0" t2))

  Laws checked independently:
    1. FIXED FAMILY  : (fixed D) verdict equals RefCalc at the last/join stage;
                       every found receipt replays (Ok ...) under check-transform-family.
    2. OPEN FAMILY   : every (found ...) on open holds in RefCalc at every later stage
                       and at both Unseen1 and Unseen2, and replays (Ok ...) on open;
                       non-monotone universal/negative/behavior queries are never
                       claimed (found ...) on open; forged fixed-stage receipts for
                       non-monotone queries are refused / held pending on open.
    3. COFINALITY    : renumbering and permuting stages (17, 42, 99), skipping an
                       intermediate stage, and refining with a quiet intermediate stage
                       all pass check-transform-cone, compare-transform-maps round-trips,
                       and produce identical answers on all 4 query kinds.
    4. FAMILY MAPS   : (along D (legs ...) E) built stage-by-stage with sound maps
                       (rename + shifted legs F_early vs F_late, add_rule) and
                       adversarial unsound traps (drop_rule_late, stronger_cond_late,
                       noncommuting_legs).

Usage:
  python3 tests/tcalc/calculator/random_families.py --chains 20 --forks 20 --seed 2030 --jobs 3
"""

from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.language import (
    Sort, CollSort, PlainParam, BinderParam, CollParam, CtorSpec, Term, Con, BV, Lam, CollTerm,
    PCon, PVar, PBV, PLam, PSubst, PCollLit, JudgPrem, JudgDecl, InferSpec, EqSpec, RwSpec, LangSpec,
)
from calculator.printer import _print_theory_body, term_to_tcalc
from calculator.calculator import RefCalc
from calculator.compare import LIB_IND, LIB_MODAL, get_cetta, set_cetta


# =============================================================================
# INDEPENDENT PYTHON REFERENCE ORACLE FOR STAGE SEMANTICS & BISIMULATION
# =============================================================================

@dataclass
class StageOracle:
    spec: LangSpec
    rc: RefCalc
    consts: tuple[str, ...]
    universe: tuple[Term, ...]
    eq_rep: dict[Term, Term]
    eq_finite: dict[Term, bool]
    succ_map: dict[Term, frozenset[Term]]  # rep -> frozenset of successor reps

    @staticmethod
    def build(spec: LangSpec) -> "StageOracle":
        rc = RefCalc(spec)
        consts = tuple(c.name for c in spec.ctors if not c.params and c.result_sort == "S0")
        univ_list: list[Term] = [Con(c, ()) for c in consts]
        has_f = any(c.name == "F" for c in spec.ctors)
        if has_f:
            for c in consts:
                if c in ("A", "B", "C", "D", "E"):
                    univ_list.append(Con("F", (Con(c, ()),)))
        if any(c.name == "App" for c in spec.ctors):
            univ_list.append(Con("App", (Con("Lam", (Lam(Con("F", (BV(0),))),)), Con("A", ()))))
            univ_list.append(Con("App", (Con("Lam", (Lam(BV(0)),)), Con("A", ()))))
        if any(c.name == "Bag" for c in spec.ctors):
            univ_list.append(Con("Bag", (CollTerm("bag", "S0", (Con("A", ()), Con("B", ()))),)))
            univ_list.append(Con("Bag", (CollTerm("bag", "S0", (Con("C", ()), Con("C", ()))),)))
        seen: set[Term] = set(univ_list)
        q: deque[Term] = deque(univ_list)
        while q and len(seen) < 60:
            t = q.popleft()
            eqc, _ = rc.eq_class("S0", t)
            for e in eqc:
                if e not in seen and len(seen) < 60:
                    seen.add(e)
                    q.append(e)
            s1, _ = rc.successors("S0", t, internal="presentation")
            for u in s1.values():
                if u not in seen and len(seen) < 60:
                    seen.add(u)
                    q.append(u)
        univ = tuple(sorted(seen, key=lambda x: term_to_tcalc(spec, x)))

        eq_rep: dict[Term, Term] = {}
        eq_finite: dict[Term, bool] = {}
        for t in univ:
            if t in eq_rep:
                continue
            eqc, comp = rc.eq_class("S0", t)
            cls = sorted(eqc | {t}, key=lambda x: term_to_tcalc(spec, x))
            rep = cls[0]
            for x in cls:
                eq_rep[x] = rep
                eq_finite[x] = comp

        succ_map: dict[Term, frozenset[Term]] = {}
        reps = sorted(set(eq_rep.values()), key=lambda x: term_to_tcalc(spec, x))
        for rep in reps:
            s1, _ = rc.successors("S0", rep, internal="presentation")
            s_reps = set()
            for u in s1.values():
                if u in eq_rep:
                    s_reps.add(eq_rep[u])
                else:
                    eqc, comp = rc.eq_class("S0", u)
                    cls = sorted(eqc | {u}, key=lambda x: term_to_tcalc(spec, x))
                    r2 = cls[0]
                    for x in cls:
                        eq_rep[x] = r2
                        eq_finite[x] = comp
                    s_reps.add(r2)
            succ_map[rep] = frozenset(s_reps)

        for r2 in list(set(eq_rep.values()) - set(succ_map.keys())):
            s1, _ = rc.successors("S0", r2, internal="presentation")
            succ_map[r2] = frozenset(eq_rep.get(u, u) for u in s1.values())

        return StageOracle(spec, rc, consts, univ, eq_rep, eq_finite, succ_map)

    def can_refute_eq(self, t1: Term, t2: Term) -> bool:
        _, c1 = self.rc.eq_class("S0", t1)
        _, c2 = self.rc.eq_class("S0", t2)
        return c1 and c2

    def reachable_eq_finite(self, start: Term) -> bool:
        r0 = self.rep(start)
        vis = {r0}
        q = deque([r0])
        while q:
            cur = q.popleft()
            if not self.eq_finite.get(cur, True):
                return False
            for nxt in self.succ_map.get(cur, ()):
                if nxt not in vis:
                    vis.add(nxt)
                    q.append(nxt)
        return True

    def rep(self, t: Term) -> Term:
        if t in self.eq_rep:
            return self.eq_rep[t]
        eqc, _ = self.rc.eq_class("S0", t)
        cls = sorted(eqc | {t}, key=lambda x: term_to_tcalc(self.spec, x))
        return cls[0]

    def are_eq(self, t1: Term, t2: Term) -> bool:
        return self.rep(t1) == self.rep(t2)

    def can_reach(self, src: Term, tgt: Term) -> bool:
        r_src = self.rep(src)
        r_tgt = self.rep(tgt)
        if r_src == r_tgt:
            return True
        vis = {r_src}
        q = deque([r_src])
        while q:
            cur = q.popleft()
            for nxt in self.succ_map.get(cur, ()):
                if nxt == r_tgt:
                    return True
                if nxt not in vis:
                    vis.add(nxt)
                    q.append(nxt)
        return False

    def succs_of(self, t: Term) -> frozenset[Term]:
        return self.succ_map.get(self.rep(t), frozenset())

    def eval_judg(self, pred: str, args: tuple[Term, ...]) -> bool:
        if pred not in self.spec.judg_map():
            return False
        return self.rc.query_judgment_ground(pred, args) == "yes"

    def eval_modal(self, t: Term, formula: tuple) -> bool:
        """Exact evaluator for OSLF modal formulas over declared transitions."""
        tag = formula[0]
        if tag == "top":
            return True
        if tag == "bot":
            return False
        if tag == "is":
            return self.are_eq(t, formula[1])
        if tag == "not":
            return not self.eval_modal(t, formula[1])
        if tag == "and":
            return self.eval_modal(t, formula[1]) and self.eval_modal(t, formula[2])
        if tag == "or":
            return self.eval_modal(t, formula[1]) or self.eval_modal(t, formula[2])
        if tag == "dia":
            return any(self.eval_modal(u, formula[1]) for u in self.succs_of(t))
        if tag == "box":
            return all(self.eval_modal(u, formula[1]) for u in self.succs_of(t))
        raise ValueError(formula)

    def bisimilar(self, t1: Term, t2: Term) -> bool:
        """Exact greatest strong bisimulation over declared transitions (partition refinement)."""
        r1, r2 = self.rep(t1), self.rep(t2)
        nodes = sorted(self.succ_map.keys(), key=lambda x: term_to_tcalc(self.spec, x))
        # Initial partition: all nodes in class 0
        cls: dict[Term, int] = {n: 0 for n in nodes}
        for _ in range(len(nodes) + 2):
            sig_to_id: dict[frozenset[int], int] = {}
            new_cls: dict[Term, int] = {}
            for n in nodes:
                sig = frozenset(cls.get(u, -1) for u in self.succ_map.get(n, ()))
                if sig not in sig_to_id:
                    sig_to_id[sig] = len(sig_to_id)
                new_cls[n] = sig_to_id[sig]
            if new_cls == cls:
                break
            cls = new_cls
        return cls.get(r1, -1) == cls.get(r2, -2)


# =============================================================================
# RANDOM FAMILY GENERATOR (CHAINS + FORKS/JOINS + 2 UNSEEN EXTENSIONS)
# =============================================================================

@dataclass
class DeltaSpec:
    """Additions introduced at one extension stage."""
    name: str
    ctors: tuple[CtorSpec, ...] = ()
    judgs: tuple[JudgDecl, ...] = ()
    infs: tuple[InferSpec, ...] = ()
    eqs: tuple[EqSpec, ...] = ()
    rws: tuple[RwSpec, ...] = ()


def apply_delta(base: LangSpec, d: DeltaSpec, new_name: str) -> LangSpec:
    existing_j = {j.pred for j in base.judgments}
    new_j = base.judgments + tuple(j for j in d.judgs if j.pred not in existing_j)
    # Disambiguate rewrite/eq/inf names if repeated
    used_r = {r.name for r in base.rewrites}
    rws_add = tuple(
        RwSpec(f"{r.name}_{d.name}" if r.name in used_r else r.name, r.var_sorts, r.premises, r.lhs, r.rhs, r.type_params, 0)
        for r in d.rws
    )
    used_e = {e.name for e in base.equations}
    eqs_add = tuple(
        EqSpec(f"{e.name}_{d.name}" if e.name in used_e else e.name, e.var_sorts, e.premises, e.lhs, e.rhs, e.type_params, 0)
        for e in d.eqs
    )
    used_i = {r.name for r in base.inferences}
    infs_add = tuple(
        InferSpec(f"{r.name}_{d.name}" if r.name in used_i else r.name, r.var_sorts, r.premises, r.pred, r.args, 0)
        for r in d.infs
    )
    return LangSpec(
        name=new_name,
        sorts=base.sorts,
        ctors=base.ctors + d.ctors,
        param_sorts=base.param_sorts,
        judgments=new_j,
        inferences=base.inferences + infs_add,
        equations=base.equations + eqs_add,
        rewrites=base.rewrites + rws_add,
        congruences=base.congruences,
        has_extension=False,
    )


def print_delta_body(d: DeltaSpec) -> str:
    """Print just the new declarations of a DeltaSpec inside a Theory extension."""
    tmp = LangSpec(
        name=d.name, sorts=("S0",), ctors=d.ctors,
        judgments=d.judgs, inferences=d.infs, equations=d.eqs, rewrites=d.rws,
    )
    lines = _print_theory_body(tmp, stage=0, include_types=False)
    return "\n".join(lines)


def gen_base_stage(rng: random.Random, idx: int) -> LangSpec:
    ctors_l: list[CtorSpec] = [
        CtorSpec("A", (), "S0"),
        CtorSpec("B", (), "S0"),
        CtorSpec("C", (), "S0"),
        CtorSpec("D", (), "S0"),
        CtorSpec("E", (), "S0"),
        CtorSpec("F", (PlainParam("x", "S0"),), "S0"),
    ]
    has_ho = rng.random() < 0.35
    has_bag = rng.random() < 0.35
    if has_ho:
        ctors_l.append(CtorSpec("Lam", (BinderParam("body", ("S0",), "S0"),), "S0"))
        ctors_l.append(CtorSpec("App", (PlainParam("fn", "S0"), PlainParam("arg", "S0")), "S0"))
    if has_bag:
        ctors_l.append(CtorSpec("Bag", (CollParam("xs", "bag", "S0"),), "S0"))
    judgs = (JudgDecl("ok", ("S0",), ()), JudgDecl("good", ("S0",), ()))
    infs: list[InferSpec] = []
    if rng.random() < 0.55:
        infs.append(InferSpec("OkB", (), (), "ok", (PCon("B", ()),)))
    rws: list[RwSpec] = [
        RwSpec("BaseBC", (), (), PCon("B", ()), PCon("C", ())),
        RwSpec("GateF", (("x", "S0"),), (JudgPrem("ok", (PVar("x"),)),), PCon("F", (PVar("x"),)), PCon("E", ())),
    ]
    if has_ho and rng.random() < 0.65:
        rws.append(RwSpec("Beta", (("a", "S0"),), (), PCon("App", (PCon("Lam", (PVar("f"),)), PVar("a"))), PSubst(PVar("f"), PVar("a"))))
    if has_bag and rng.random() < 0.65:
        rws.append(RwSpec(
            "BagAB", (("r", CollSort("bag", "S0")),), (),
            PCon("Bag", (PCollLit("bag", (PCon("A", ()),), "r"),)),
            PCon("Bag", (PCollLit("bag", (PCon("C", ()),), "r"),)),
        ))
    if rng.random() < 0.45:
        rws.append(RwSpec("BaseAC", (), (), PCon("A", ()), PCon("C", ())))
    if rng.random() < 0.40:
        rws.append(RwSpec("BaseDE", (), (), PCon("D", ()), PCon("E", ())))
    eqs: list[EqSpec] = []
    if rng.random() < 0.30:
        # 80% finite eq-class (F(D) = C -> size 2), 20% infinite eq-class (F(E) = E -> tests sound pending!)
        if rng.random() < 0.80:
            eqs.append(EqSpec("BaseEq", (), (), PCon("F", (PCon("D", ()),)), PCon("C", ())))
        else:
            eqs.append(EqSpec("BaseEq", (), (), PCon("F", (PCon("E", ()),)), PCon("E", ())))
    return LangSpec(
        name=f"Fam{idx}_S0", sorts=("S0",), ctors=tuple(ctors_l),
        judgments=judgs, inferences=tuple(infs), equations=tuple(eqs), rewrites=tuple(rws),
    )


def gen_random_delta(rng: random.Random, tag: str, existing_rws: set[tuple[str, str]]) -> DeltaSpec:
    ctors = (CtorSpec(f"M_{tag}", (), "S0"),)
    infs: list[InferSpec] = []
    eqs: list[EqSpec] = []
    rws: list[RwSpec] = []

    # Pick 1-2 meaningful additions (mix of quiet, monotone-enabling, and non-monotone-breaking!)
    kind = rng.choice(["rw_path", "unlock_judg", "rw_break", "eq_merge", "quiet_plus_judg"])
    if kind == "rw_path":
        pair = rng.choice([("C", "D"), ("D", "E"), ("A", "D"), ("C", "E")])
        rws.append(RwSpec(f"Rw_{tag}", (), (), PCon(pair[0], ()), PCon(pair[1], ())))
        if rng.random() < 0.5:
            infs.append(InferSpec(f"Good_{tag}", (), (), "good", (PCon("A", ()),)))
    elif kind == "unlock_judg":
        c_pick = rng.choice(["A", "C", "D"])
        infs.append(InferSpec(f"Ok_{tag}", (), (), "ok", (PCon(c_pick, ()),)))
        if rng.random() < 0.5:
            infs.append(InferSpec(f"Good_{tag}", (), (), "good", (PCon(c_pick, ()),)))
    elif kind == "rw_break":
        # Adds a new outgoing step from A or C -> breaks box bot / box(is C) / behavior(A,B)!
        src = rng.choice(["A", "C", "E"])
        tgt = rng.choice(["D", "E", f"M_{tag}"])
        if src != tgt:
            rws.append(RwSpec(f"Brk_{tag}", (), (), PCon(src, ()), PCon(tgt, ())))
    elif kind == "eq_merge":
        # Identifies two constants -> breaks not(is ...) and can transport steps!
        lhs, rhs = rng.choice([("A", "B"), ("C", "D"), ("D", "E")])
        eqs.append(EqSpec(f"Eq_{tag}", (), (), PCon(lhs, ()), PCon(rhs, ())))
    else:
        infs.append(InferSpec(f"Good_{tag}", (), (), "good", (PCon("B", ()),)))
    return DeltaSpec(name=tag, ctors=ctors, infs=tuple(infs), eqs=tuple(eqs), rws=tuple(rws))


def gen_unseen_extensions(rng: random.Random, last_spec: LangSpec) -> tuple[LangSpec, LangSpec]:
    """Two unseen future extensions that CeTTa NEVER SEES during open-family search."""
    # Unseen1: adds surprise rewrite from A and from C to fresh Surprise1!
    d1 = DeltaSpec(
        name="Unseen1",
        ctors=(CtorSpec("Surprise1", (), "S0"),),
        rws=(
            RwSpec("UnseenRwA", (), (), PCon("A", ()), PCon("Surprise1", ())),
            RwSpec("UnseenRwC", (), (), PCon("C", ()), PCon("Surprise1", ())),
            RwSpec("UnseenRwE", (), (), PCon("E", ()), PCon("Surprise1", ())),
        ),
    )
    # Unseen2: adds surprise equation identifying A = D and B = E!
    d2 = DeltaSpec(
        name="Unseen2",
        ctors=(CtorSpec("Surprise2", (), "S0"),),
        eqs=(
            EqSpec("UnseenEqAD", (), (), PCon("A", ()), PCon("D", ())),
            EqSpec("UnseenEqBE", (), (), PCon("B", ()), PCon("E", ())),
        ),
    )
    return apply_delta(last_spec, d1, f"{last_spec.name}_U1"), apply_delta(last_spec, d2, f"{last_spec.name}_U2")


# =============================================================================
# QUERY SPEC & PRINTING
# =============================================================================

@dataclass(frozen=True)
class FamQuery:
    qid: str
    kind: str  # "reach" | "judg" | "modal" | "behavior"
    metta_expr_fn: Any  # callable(stage_expr) -> metta query string
    eval_fn: Any        # callable(StageOracle) -> bool
    is_monotone: bool   # Guaranteed under arbitrary path-preserving interpretations
    needs_steps: bool = False


def modal_to_sexpr(form: tuple) -> str:
    tag = form[0]
    if tag in ("top", "bot"):
        return tag
    if tag == "is":
        t: Term = form[1]
        return f'(is (point "S0" {term_to_tcalc_simple(t)}))'
    if tag == "not":
        return f"(not {modal_to_sexpr(form[1])})"
    if tag in ("dia", "box"):
        return f"({tag} {modal_to_sexpr(form[1])})"
    if tag in ("and", "or"):
        return f"({tag} {modal_to_sexpr(form[1])} {modal_to_sexpr(form[2])})"
    raise ValueError(form)


def term_to_tcalc_simple(t: Term) -> str:
    if isinstance(t, Con):
        if not t.args:
            return f'("{t.name}")'
        return f'("{t.name}" ' + " ".join(term_to_tcalc_simple(a) for a in t.args) + ")"
    raise ValueError(t)


def build_family_queries(rng: random.Random, s0_spec: LangSpec) -> list[FamQuery]:
    tA, tB, tC, tD, tE = Con("A", ()), Con("B", ()), Con("C", ()), Con("D", ()), Con("E", ())
    tFA = Con("F", (tA,))

    qs: list[FamQuery] = [
        # 1. Paths (monotone!)
        FamQuery("reach_AD", "reach",
                 lambda s: f'(observe declared reach (at {s} "S0" ("A")) (at {s} "S0" ("D")))',
                 lambda o: o.can_reach(tA, tD), True),
        FamQuery("reach_FAE", "reach",
                 lambda s: f'(observe declared reach (at {s} "S0" ("F" ("A"))) (at {s} "S0" ("E")))',
                 lambda o: o.can_reach(tFA, tE), True),
        # 2. Judgments (monotone!)
        FamQuery("judg_okA", "judg",
                 lambda s: f'(judgment-at (at {s} (ok ("A"))))',
                 lambda o: o.eval_judg("ok", (tA,)), True),
        # 3. Modal YES & NO (both monotone & non-monotone!)
        FamQuery("mod_A_diaC_y", "modal",
                 lambda s: f'(modal-at declared (at {s} "S0" ("A")) yes (dia (is (point "S0" ("C")))))',
                 lambda o: o.eval_modal(tA, ("dia", ("is", tC))), False, needs_steps=True),
        FamQuery("mod_A_boxBot_y", "modal",
                 lambda s: f'(modal-at declared (at {s} "S0" ("A")) yes (box bot))',
                 lambda o: o.eval_modal(tA, ("box", ("bot",))), False),
        FamQuery("mod_A_isD_n", "modal",
                 lambda s: f'(modal-at declared (at {s} "S0" ("A")) no (is (point "S0" ("D"))))',
                 lambda o: not o.eval_modal(tA, ("is", tD)), False),
        # 4. Behavior (non-monotone!)
        FamQuery("beh_AB", "behavior",
                 lambda s: f'(observe declared behavior (at {s} "S0" ("A")) (at {s} "S0" ("B")))',
                 lambda o: o.bisimilar(tA, tB), False),
    ]
    if any(c.name == "App" for c in s0_spec.ctors):
        t_beta = Con("App", (Con("Lam", (Lam(Con("F", (BV(0),))),)), tA))
        qs.append(FamQuery(
            "reach_beta", "reach",
            lambda s: f'(observe declared reach (at {s} "S0" ("App" ("Lam" (lam ("F" ^0))) ("A"))) (at {s} "S0" ("E")))',
            lambda o: o.can_reach(t_beta, tE), True,
        ))
    if any(c.name == "Bag" for c in s0_spec.ctors):
        t_bag_ab = Con("Bag", (CollTerm("bag", "S0", (tA, tB)),))
        t_bag_cb = Con("Bag", (CollTerm("bag", "S0", (tB, tC)),))
        qs.append(FamQuery(
            "reach_bag", "reach",
            lambda s: f'(observe declared reach (at {s} "S0" ("Bag" ("A") ("B"))) (at {s} "S0" ("Bag" ("B") ("C"))))',
            lambda o: o.can_reach(t_bag_ab, t_bag_cb), True,
        ))
    return qs


# =============================================================================
# RUNNER & VERIFIER FOR ONE RANDOM FAMILY (CHAIN OR FORK/JOIN)
# =============================================================================

def run_metta_tagged(cmds: list[str], work: Path, stem: str, timeout: int = 240) -> dict[str, str]:
    drv = work / f"{stem}.metta"
    drv.write_text("\n".join(cmds) + "\n")
    proc = subprocess.run([str(get_cetta()), str(drv)], capture_output=True, text=True, timeout=timeout)
    if proc.returncode != 0:
        raise RuntimeError(f"cetta rc={proc.returncode} on {stem}: {(proc.stderr or proc.stdout)[:300]}")
    out: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "') and s.endswith(")"):
            q2 = s.index('"', 6)
            out[s[6:q2]] = s[q2 + 2 : -1].strip()
    return out


def check_step_scope(res, work, stem, definitions, diagram, qs, oracle):
    """A step can become two steps. The sampled extensions preserve each step.

    Compare the same diamond on a stage and on all verified generators.
    The opaque open supplier in the main batch offers no such guarantee.
    """
    query, = [q for q in qs if q.needs_steps]
    question = query.metta_expr_fn("(f:s0)")
    commands = [s for s in definitions if s.startswith(("(=", "!(import!"))]
    commands.append(f'(= (f:certified) (let (diagram $_ $edges $_) {diagram} (generated $edges)))')
    for name, listing in [("local", "(some-stage f:open)"), ("certified", "(f:certified)")]:
        commands.append(
            f'!(let $r (gslt:search-transform-family {listing} {question} LNil (rounds 0 3 18000)) '
            f'(superpose ((RES "{name}" $r) (case (car-atom $r) '
            f'((found (RES "check:{name}" (gslt:check-transform-family {listing} {question} $r LNil 22000))) '
            f'($_ (RES "check:{name}" SKIP)))))))')
    rows = run_metta_tagged(commands, work, f"{stem}_steps")
    expected = query.eval_fn(oracle)
    for name in ("local", "certified"):
        value = rows.get(name, "<missing>")
        found = value.startswith("(found ")
        res["checks"] += 1
        if found != expected or not value.startswith(("(found ", "(not-yet ")):
            res["wrongs"].append(f"{stem} {name} diamond expected {expected}, got {value[:160]}")
        if found:
            res["checks"] += 1
            if not rows.get(f"check:{name}", "").startswith("(Ok "):
                res["wrongs"].append(f"{stem} {name} diamond did not replay")


def test_one_chain_family(rng: random.Random, idx: int, work: Path) -> dict[str, Any]:
    """Tests a 3-stage (or 4-stage) random chain on ALL 4 Ind laws."""
    res = {
        "topo": "chain", "checks": 0, "wrongs": [], "false_approvals": [],
        "held_back": [], "cofinal_diffs": [], "open_violations": [], "forged_accepted": [],
    }
    s0_spec = gen_base_stage(rng, idx)
    d1 = gen_random_delta(rng, "S1", set())
    s1_spec = apply_delta(s0_spec, d1, f"Fam{idx}_S1")
    d2 = gen_random_delta(rng, "S2", set())
    s2_spec = apply_delta(s1_spec, d2, f"Fam{idx}_S2")
    # Quiet refinement stage S1_Mid between S1 and S2 (for cofinality refinement test!)
    d_mid = DeltaSpec("S1M", ctors=(CtorSpec("QuietM", (), "S0"),))
    # Plus optional target family E (for Law 4 family maps!)
    map_mode = rng.choice(["rename_shift", "add_rule", "drop_rule_late", "stronger_cond_late", "noncommuting"])

    # Build independent Python RefCalc oracles for S0, S1, S2, AND Unseen1, Unseen2!
    u1_spec, u2_spec = gen_unseen_extensions(rng, s2_spec)
    o0 = StageOracle.build(s0_spec)
    o1 = StageOracle.build(s1_spec)
    o2 = StageOracle.build(s2_spec)
    ou1 = StageOracle.build(u1_spec)
    ou2 = StageOracle.build(u2_spec)

    # Print module containing S0, S1, S2, S1M (for refinement), AND Target family T0..T3!
    s0_body = "\n".join(_print_theory_body(s0_spec, stage=0, include_types=True))
    d1_body = print_delta_body(d1)
    d2_body = print_delta_body(d2)

    # Construct Target family T0 -> T1 -> T2 -> T3 according to map_mode!
    def _ren_body(txt: str) -> str:
        # Rename sort S0 -> V0, ctors A->PA, B->PB, C->PC, D->PD, E->PE, F->PF, ok->tok, good->tgood
        import re
        out = re.sub(r'\bS0\b', 'V0', txt)
        for old, new in [("A", "PA"), ("B", "PB"), ("C", "PC"), ("D", "PD"), ("E", "PE"), ("F", "PF"), ("ok", "tok"), ("good", "tgood")]:
            out = re.sub(rf'"{old}"', f'"{new}"', out)
            out = re.sub(rf'\b{old}\b', new, out)
        return out

    if map_mode == "rename_shift":
        t0_body = _ren_body(s0_body)
        t1_body = _ren_body(d1_body)
        t2_body = _ren_body(d2_body)
        t3_body = '    Terms { T3Extra . |- "t3e" : V0; }'
        t_interp = (
            '(interpret (sorts ("S0" "V0")) '
            '(operators ("A" "\\"PA\\"()") ("B" "\\"PB\\"()") ("C" "\\"PC\\"()") '
            '("D" "\\"PD\\"()") ("E" "\\"PE\\"()") ("F" "\\"PF\\"(x)")) '
            '(judgments ("ok" "tok") ("good" "tgood")))'
        )
        map_sound = True
    elif map_mode == "add_rule":
        t0_body = s0_body
        t1_body = d1_body
        t2_body = d2_body + '\n    Rewrites { ExtraT2 . |- "E"() ~> "A"(); }'
        t3_body = '    Terms { T3Extra . |- "t3e" : S0; }'
        t_interp = '(interpret (sorts) (operators) (judgments))'
        map_sound = True
    elif map_mode == "drop_rule_late":
        # ALWAYS add a dedicated fresh target constant + rewrite so dropping it at T2 is strictly unsound!
        d2_orig_ctors = d2.ctors
        d2_orig_rws = d2.rws
        d2 = DeltaSpec(d2.name, d2_orig_ctors + (CtorSpec("DropTgt", (), "S0"),), d2.judgs, d2.infs, d2.eqs,
                       d2_orig_rws + (RwSpec("ForceS2", (), (), PCon("D", ()), PCon("DropTgt", ())),))
        s2_spec = apply_delta(s1_spec, d2, f"Fam{idx}_S2")
        u1_spec, u2_spec = gen_unseen_extensions(rng, s2_spec)
        o2, ou1, ou2 = StageOracle.build(s2_spec), StageOracle.build(u1_spec), StageOracle.build(u2_spec)
        d2_body = print_delta_body(d2)
        t0_body = s0_body
        t1_body = d1_body
        t2_body = print_delta_body(DeltaSpec(d2.name, d2.ctors, d2.judgs, d2.infs, d2.eqs, d2_orig_rws))
        t3_body = '    Terms { T3Extra . |- "t3e" : S0; }'
        t_interp = '(interpret (sorts) (operators) (judgments))'
        map_sound = False
    elif map_mode == "stronger_cond_late":
        # Ensure S2 adds an unconditional rewrite to dedicated fresh CondTgt that T2 gates by unprovable `impossible`!
        d2_orig_ctors = d2.ctors
        d2_orig_rws = d2.rws
        d2 = DeltaSpec(d2.name, d2_orig_ctors + (CtorSpec("CondTgt", (), "S0"),), d2.judgs, d2.infs, d2.eqs,
                       d2_orig_rws + (RwSpec("UncondS2", (), (), PCon("E", ()), PCon("CondTgt", ())),))
        s2_spec = apply_delta(s1_spec, d2, f"Fam{idx}_S2")
        u1_spec, u2_spec = gen_unseen_extensions(rng, s2_spec)
        o2, ou1, ou2 = StageOracle.build(s2_spec), StageOracle.build(u1_spec), StageOracle.build(u2_spec)
        d2_body = print_delta_body(d2)
        t0_body = s0_body
        t1_body = d1_body
        t2_body = (
            print_delta_body(DeltaSpec(d2.name, d2.ctors, d2.judgs, d2.infs, d2.eqs, d2_orig_rws))
            + '\n    Judgments { impossible(S0); }\n'
            + '    Rewrites { UncondS2 . | impossible("E"()) |- "E"() ~> "CondTgt"(); }'
        )
        t3_body = '    Terms { T3Extra . |- "t3e" : S0; }'
        t_interp = '(interpret (sorts) (operators) (judgments))'
        map_sound = False
    else:  # noncommuting
        t0_body = s0_body
        t1_body = d1_body
        t2_body = d2_body
        t3_body = '    Terms { T3Extra . |- "t3e" : S0; }'
        t_interp = '(interpret (sorts) (operators) (judgments))'
        map_sound = False

    mod_txt = f'''Module FamChain_{idx} {{
  Theory S0() {{
{s0_body}
  }}
  Theory S1(s:S0) {{
    s
{d1_body}
  }}
  Theory S2(s:S1) {{
    s
{d2_body}
  }}
  Theory S1M(s:S1) {{
    s
    Terms {{ QuietM . |- "qm" : S0; }}
  }}
  Theory S2R(s:S1M) {{
    s
{d2_body}
  }}
  Theory T0() {{
{t0_body}
  }}
  Theory T1(t:T0) {{
    t
{t1_body}
  }}
  Theory T2(t:T1) {{
    t
{t2_body}
  }}
  Theory T3(t:T2) {{
    t
{t3_body}
  }}
  theory S0()
}}
'''
    mod_p = work / f"fam_chain_{idx}.module"
    mod_p.write_text(mod_txt)
    mf = json.dumps(str(mod_p))

    qs = build_family_queries(rng, s0_spec)
    shared_defs = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        '(= (f:id) (interpret (sorts) (operators) (judgments)))',
        f'(= (f:m) {t_interp})',
        f'(= (f:s0) (stage-at 0 (stage {mf} "S0")))',
        f'(= (f:s1) (stage-at 1 (stage {mf} ("S1" "S0"))))',
        f'(= (f:s2) (stage-at 2 (stage {mf} ("S2" ("S1" "S0")))))',
        # Renumbered + permuted stages (Cofinality 1!)
        f'(= (f:sr0) (stage-at 17 (stage {mf} "S0")))',
        f'(= (f:sr1) (stage-at 42 (stage {mf} ("S1" "S0"))))',
        f'(= (f:sr2) (stage-at 99 (stage {mf} ("S2" ("S1" "S0")))))',
        # Refined chain with quiet S1M between S1 and S2R (Cofinality 3!)
        f'(= (f:sm) (stage-at 15 (stage {mf} ("S1M" ("S1" "S0")))))',
        f'(= (f:s2r) (stage-at 25 (stage {mf} ("S2R" ("S1M" ("S1" "S0"))))))',
        # Main diagram D, renumbered D_ren, skipped D_skip, refined D_ref
        '(= (f:D) (diagram (stages (f:s0) (f:s1) (f:s2)) (arrows (arrow (f:s0) (to (f:s1) (extend "S1"))) (arrow (f:s1) (to (f:s2) (extend "S2")))) (cone (f:s2) (routes (word 0 1) (word 1) (word)))))',
        '(= (f:D_ren) (diagram (stages (f:sr2) (f:sr0) (f:sr1)) (arrows (arrow (f:sr1) (to (f:sr2) (extend "S2"))) (arrow (f:sr0) (to (f:sr1) (extend "S1")))) (cone (f:sr2) (routes (word) (word 1 0) (word 0)))))',
        '(= (f:D_skip) (diagram (stages (f:s0) (f:s2)) (arrows (arrow (f:s0) (to (f:s2) (f:id)))) (cone (f:s2) (routes (word 0) (word)))))',
        '(= (f:D_ref) (diagram (stages (f:s0) (f:s1) (f:sm) (f:s2r)) (arrows (arrow (f:s0) (to (f:s1) (extend "S1"))) (arrow (f:s1) (to (f:sm) (extend "S1M"))) (arrow (f:sm) (to (f:s2r) (extend "S2R")))) (cone (f:s2r) (routes (word 0 1 2) (word 1 2) (word 2) (word)))))',
        # Open supplier offering fragments 0, 1, 2 (CeTTa NEVER sees Unseen1 or Unseen2!)
        '(= (f:edges $k) (if (== $k 0) (some (arrow (f:s0) (to (f:s1) (extend "S1")))) (if (== $k 1) (some (arrow (f:s1) (to (f:s2) (extend "S2")))) none)))',
        '(= (f:frag $k) (if (== $k 0) (fragment (stages (f:s0)) f:edges (indices) (cone (f:s0) (routes (word)))) (if (== $k 1) (fragment (stages (f:s0)) f:edges (indices) (cone (f:s1) (routes (word 0)))) (fragment (stages (f:s0)) f:edges (indices) (cone (f:s2) (routes (word 0 1)))))))',
        '(= (f:open $k) (if (== $k 0) (some (f:frag 0)) (if (== $k 1) (some (f:frag 1)) (if (== $k 2) (some (f:frag 2)) none))))',
    ]
    cmds_a = list(shared_defs) + [
        '!(RES "cone:D" (gslt:check-transform-cone (f:D) LNil 18000))',
        # Target family E & family maps (Law 4)
        f'(= (f:t0) (stage-at 0 (stage {mf} "T0")))',
        f'(= (f:t1) (stage-at 1 (stage {mf} ("T1" "T0"))))',
        f'(= (f:t2) (stage-at 2 (stage {mf} ("T2" ("T1" "T0")))))',
        f'(= (f:t3) (stage-at 3 (stage {mf} ("T3" ("T2" ("T1" "T0"))))))',
        '(= (f:E) (diagram (stages (f:t0) (f:t1) (f:t2) (f:t3)) (arrows (arrow (f:t0) (to (f:t1) (extend "T1"))) (arrow (f:t1) (to (f:t2) (extend "T2"))) (arrow (f:t2) (to (f:t3) (extend "T3")))) (cone (f:t3) (routes (word 0 1 2) (word 1 2) (word 2) (word)))))',
    ]
    cmds_b = list(shared_defs) + [
        # Cofinality cone & round-trip checks
        '!(RES "cone:ren" (gslt:check-transform-cone (f:D_ren) LNil 18000))',
        '!(RES "cone:skip" (gslt:check-transform-cone (f:D_skip) LNil 18000))',
        '!(RES "cone:ref" (gslt:check-transform-cone (f:D_ref) LNil 18000))',
        '(= (f:emb) (along (f:D_skip) (legs (via) (via)) (f:D)))',
        '(= (f:cmp) (along (f:D) (legs (via) (via (to (f:s2) (extend "S2"))) (via)) (f:D_skip)))',
        '(= (f:ids) (along (f:D_skip) (legs (via) (via)) (f:D_skip)))',
        '(= (f:idf) (along (f:D) (legs (via) (via) (via)) (f:D)))',
        '!(RES "cof:rt_s" (gslt:compare-transform-maps (then-map (f:emb) (f:cmp)) (f:ids) LNil 18000))',
        '!(RES "cof:rt_f" (gslt:compare-transform-maps (then-map (f:cmp) (f:emb)) (f:idf) LNil 18000))',
    ]

    if map_mode == "noncommuting":
        # Leg 0 maps A -> A, Leg 1 maps A -> B (non-commuting square on S0 -> S1)!
        cmds_a.extend([
            '(= (f:mbad) (interpret (sorts) (operators ("A" "\\"B\\"()")) (judgments)))',
            '(= (f:F_early) (along (f:D) (legs (via (to (f:t0) (f:id))) (via (to (f:t1) (f:mbad))) (via (to (f:t2) (f:mbad)))) (f:E)))',
            '!(RES "map:early" (gslt:check-transform-cone (f:F_early) LNil 20000))',
        ])
    else:
        cmds_a.extend([
            '(= (f:F_early) (along (f:D) (legs (via (to (f:t0) (f:m))) (via (to (f:t1) (f:m))) (via (to (f:t2) (f:m)))) (f:E)))',
            '(= (f:F_late)  (along (f:D) (legs (via (to (f:t1) (f:m))) (via (to (f:t2) (f:m))) (via (to (f:t3) (f:m)))) (f:E)))',
            '!(RES "map:early" (gslt:check-transform-cone (f:F_early) LNil 20000))',
        ])
        if map_sound:
            cmds_a.extend([
                '!(RES "map:late" (gslt:check-transform-cone (f:F_late) LNil 20000))',
                '!(RES "map:cmp" (gslt:compare-transform-maps (f:F_early) (f:F_late) LNil 20000))',
            ])

    # Run all queries across FIXED, OPEN (part A) and REN, SKIP, REF (part B) concurrently!
    cof_ids = ("reach_AD", "judg_okA", "mod_A_boxBot_y", "beh_AB")
    for q in qs:
        q_s0 = q.metta_expr_fn("(f:s0)")
        q_sr0 = q.metta_expr_fn("(f:sr0)")
        forged_branch = (
            f'(superpose ((RES "chk_fix:{q.qid}" (gslt:check-transform-family (fixed (f:D)) {q_s0} $r LNil 16000)) '
            f'(RES "forged_open:{q.qid}" (gslt:check-transform-family f:open {q_s0} $r LNil 16000))))'
        ) if not q.is_monotone else (
            f'(RES "chk_fix:{q.qid}" (gslt:check-transform-family (fixed (f:D)) {q_s0} $r LNil 16000))'
        )
        cmds_a.append(
            f'!(let $r (gslt:search-transform-family (fixed (f:D)) {q_s0} LNil (rounds 0 0 15000)) '
            f'(superpose ((RES "fix:{q.qid}" $r) '
            f'(case (car-atom $r) ((found {forged_branch}) ($other (RES "chk_fix:{q.qid}" SKIP)))))))'
        )
        open_rounds = "(rounds 0 3 15000)" if q.is_monotone else "(rounds 0 1 12000)"
        cmds_a.append(
            f'!(let $ro (gslt:search-transform-family f:open {q_s0} LNil {open_rounds}) '
            f'(superpose ((RES "open:{q.qid}" $ro) '
            f'(case (car-atom $ro) ((found (RES "chk_open:{q.qid}" (gslt:check-transform-family f:open {q_s0} $ro LNil 16000))) '
            f'($other (RES "chk_open:{q.qid}" SKIP)))))))'
        )
        if q.qid in cof_ids:
            cmds_b.extend([
                f'!(RES "ren:{q.qid}" (gslt:search-transform-family (fixed (f:D_ren)) {q_sr0} LNil (rounds 0 0 15000)))',
                f'!(RES "skip:{q.qid}" (gslt:search-transform-family (fixed (f:D_skip)) {q_s0} LNil (rounds 0 0 15000)))',
                f'!(RES "ref:{q.qid}" (gslt:search-transform-family (fixed (f:D_ref)) {q_s0} LNil (rounds 0 0 15000)))',
            ])

    with ThreadPoolExecutor(max_workers=2) as subpool:
        fa = subpool.submit(run_metta_tagged, cmds_a, work, f"chain_{idx}_a")
        fb = subpool.submit(run_metta_tagged, cmds_b, work, f"chain_{idx}_b")
        got = {**fa.result(), **fb.result()}

    check_step_scope(res, work, f"chain_{idx}", shared_defs, "(f:D)", qs, o2)

    # Verify cones & cofinality round-trips
    for ck in ("cone:D", "cone:ren", "cone:skip", "cone:ref"):
        res["checks"] += 1
        v = got.get(ck, "<MISSING>")
        if not (v.startswith("(Ok (syntax-action ") or v.startswith("(Ok (index-cone ")):
            res["wrongs"].append(f"chain#{idx} {ck} failed: {v[:150]}")
    for rk in ("cof:rt_s", "cof:rt_f"):
        res["checks"] += 1
        v = got.get(rk, "<MISSING>")
        if not v.startswith("(Ok (same-syntax-action "):
            res["cofinal_diffs"].append(f"chain#{idx} {rk} failed: {v[:150]}")

    # Verify Law 4 family map approval / refusal!
    res["checks"] += 1
    ve = got.get("map:early", "<MISSING>")
    e_ok = ve.startswith("(Ok (syntax-action ") or ve.startswith("(Ok (index-cone ")
    if map_sound:
        if not e_ok:
            res["held_back"].append(f"chain#{idx} sound map({map_mode}) F_early held back: {ve[:160]}")
        res["checks"] += 2
        vl = got.get("map:late", "<MISSING>")
        vc = got.get("map:cmp", "<MISSING>")
        if not (vl.startswith("(Ok (syntax-action ") or vl.startswith("(Ok (index-cone ")):
            res["held_back"].append(f"chain#{idx} sound map({map_mode}) F_late held back: {vl[:160]}")
        if not vc.startswith("(Ok (same-syntax-action "):
            res["cofinal_diffs"].append(f"chain#{idx} map({map_mode}) F_early vs F_late cmp failed: {vc[:160]}")
    else:
        if e_ok:
            res["false_approvals"].append(f"chain#{idx} UNSOUND map({map_mode}) FALSELY APPROVED: {ve[:160]}")

    # Verify all queries against RefCalc(S0, S1, S2, Unseen1, Unseen2)!
    tA, tB, tD = Con("A", ()), Con("B", ()), Con("D", ())
    for q in qs:
        exp_last = q.eval_fn(o2)
        exp_u1 = q.eval_fn(ou1)
        exp_u2 = q.eval_fn(ou2)
        is_inf_unref = (
            (q.qid == "mod_A_isD_n" and not o2.can_refute_eq(tA, tD))
            or (q.qid == "beh_AB" and not (o2.reachable_eq_finite(tA) and o2.reachable_eq_finite(tB)))
        )

        v_fix = got.get(f"fix:{q.qid}", "<MISSING>")
        fix_found = v_fix.startswith("(found ")
        res["checks"] += 1
        if fix_found and not exp_last:
            res["wrongs"].append(f"chain#{idx} FIXED FALSE POSITIVE {q.qid}: RefCalc(S2)=False, CeTTa={v_fix[:140]}")
        elif (not fix_found) and exp_last and not is_inf_unref:
            res["wrongs"].append(f"chain#{idx} FIXED MISSED {q.qid}: RefCalc(S2)=True, CeTTa={v_fix[:140]}")

        if fix_found:
            res["checks"] += 1
            v_chk = got.get(f"chk_fix:{q.qid}", "<MISSING>")
            if not v_chk.startswith("(Ok "):
                res["wrongs"].append(f"chain#{idx} FIXED REPLAY FAILED {q.qid}: {v_chk[:140]}")

        # Law 2: Open family + Unseen1 & Unseen2!
        v_open = got.get(f"open:{q.qid}", "<MISSING>")
        open_found = v_open.startswith("(found ")
        res["checks"] += 1
        if open_found:
            # MUST hold at S2 AND at BOTH Unseen1 AND Unseen2!
            if not (exp_last and exp_u1 and exp_u2):
                res["open_violations"].append(
                    f"chain#{idx} OPEN FUTURE VIOLATION {q.qid}: open returned FOUND, "
                    f"but RefCalc(S2={exp_last}, Unseen1={exp_u1}, Unseen2={exp_u2})!"
                )
            if not q.is_monotone:
                res["open_violations"].append(
                    f"chain#{idx} OPEN NON-MONOTONE CLAIM {q.qid}: open falsely claimed FOUND on non-monotone query!"
                )
            res["checks"] += 1
            v_chko = got.get(f"chk_open:{q.qid}", "<MISSING>")
            if not v_chko.startswith("(Ok "):
                res["wrongs"].append(f"chain#{idx} OPEN REPLAY FAILED {q.qid}: {v_chko[:140]}")
        else:
            # If monotone and true at S2, open search over rounds 0..4 MUST find it!
            if q.is_monotone and exp_last:
                res["wrongs"].append(f"chain#{idx} OPEN MISSED MONOTONE {q.qid}: RefCalc(S2)=True, CeTTa={v_open[:140]}")

        # Forged fixed-stage receipt on open MUST be refused / held pending for non-monotone queries!
        if fix_found and not q.is_monotone:
            res["checks"] += 1
            v_forg = got.get(f"forged_open:{q.qid}", "<MISSING>")
            if v_forg.startswith("(Ok "):
                res["forged_accepted"].append(
                    f"chain#{idx} FORGED RECEIPT ACCEPTED ON OPEN {q.qid}: {v_forg[:140]}"
                )

        # Law 3: Cofinality invariance (ren, skip, ref MUST match fix!)
        if q.qid in cof_ids:
            for tag in ("ren", "skip", "ref"):
                res["checks"] += 1
                vt = got.get(f"{tag}:{q.qid}", "<MISSING>")
                if vt.startswith("(found ") != fix_found:
                    res["cofinal_diffs"].append(
                        f"chain#{idx} COFINAL MISMATCH {tag}:{q.qid}: fix_found={fix_found} vs {tag}={vt[:120]}"
                    )

    return res


def test_one_fork_join_family(rng: random.Random, idx: int, work: Path) -> dict[str, Any]:
    """Tests a 4-stage fork-with-join S0 -> (E1, E2) -> J=(E1\\/E2) on Ind laws + unseen extensions."""
    res = {
        "topo": "fork_join", "checks": 0, "wrongs": [], "false_approvals": [],
        "held_back": [], "cofinal_diffs": [], "open_violations": [], "forged_accepted": [],
    }
    s0_spec = gen_base_stage(rng, idx)
    d1 = gen_random_delta(rng, "E1", set())
    d2 = gen_random_delta(rng, "E2", set())
    e1_spec = apply_delta(s0_spec, d1, f"FJ{idx}_E1")
    e2_spec = apply_delta(s0_spec, d2, f"FJ{idx}_E2")
    j_spec = apply_delta(e1_spec, d2, f"FJ{idx}_J")
    u1_spec, u2_spec = gen_unseen_extensions(rng, j_spec)

    oj = StageOracle.build(j_spec)
    ou1 = StageOracle.build(u1_spec)
    ou2 = StageOracle.build(u2_spec)

    s0_body = "\n".join(_print_theory_body(s0_spec, stage=0, include_types=True))
    d1_body = print_delta_body(d1)
    d2_body = print_delta_body(d2)

    mod_txt = f'''Module FamFork_{idx} {{
  Theory S0() {{
{s0_body}
  }}
  Theory E1(s:S0) {{
    s
{d1_body}
  }}
  Theory E2(s:S0) {{
    s
{d2_body}
  }}
  Theory E1_I() {{ E1(S0()) }}
  Theory E2_I() {{ E2(S0()) }}
  Theory JLR_F(s:S0) {{ (E1(s) \\/ E2(s)) }}
  Theory JRL_F(s:S0) {{ (E2(s) \\/ E1(s)) }}
  Theory JLR() {{ JLR_F(S0()) }}
  Theory JRL() {{ JRL_F(S0()) }}
  theory JLR()
}}
'''
    mod_p = work / f"fam_fork_{idx}.module"
    mod_p.write_text(mod_txt)
    mf = json.dumps(str(mod_p))

    qs = build_family_queries(rng, s0_spec)
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        '(= (f:id) (interpret (sorts) (operators) (judgments)))',
        f'(= (f:s0) (stage-at 0 (stage {mf} "S0")))',
        f'(= (f:e1) (stage-at 1 (stage {mf} "E1_I")))',
        f'(= (f:e2) (stage-at 2 (stage {mf} "E2_I")))',
        f'(= (f:jlr) (stage-at 3 (stage {mf} "JLR")))',
        f'(= (f:jrl) (stage-at 30 (stage {mf} "JRL")))',
        # Fork-with-join diagram D_lr and symmetric D_rl
        '(= (f:D_lr) (diagram (stages (f:s0) (f:e1) (f:e2) (f:jlr)) '
        '(arrows (arrow (f:s0) (to (f:e1) (f:id))) (arrow (f:s0) (to (f:e2) (f:id))) '
        '(arrow (f:e1) (to (f:jlr) (f:id))) (arrow (f:e2) (to (f:jlr) (f:id)))) '
        '(cone (f:jlr) (routes (word 0 2) (word 2) (word 3) (word)))))',
        '(= (f:D_rl) (diagram (stages (f:s0) (f:e2) (f:e1) (f:jrl)) '
        '(arrows (arrow (f:s0) (to (f:e2) (f:id))) (arrow (f:s0) (to (f:e1) (f:id))) '
        '(arrow (f:e2) (to (f:jrl) (f:id))) (arrow (f:e1) (to (f:jrl) (f:id)))) '
        '(cone (f:jrl) (routes (word 0 2) (word 2) (word 3) (word)))))',
        # Open supplier over fork growing into join: rank 0=S0, rank 1=E1, rank 2=JLR
        '(= (f:oe $k) (if (== $k 0) (some (arrow (f:s0) (to (f:e1) (f:id)))) (if (== $k 1) (some (arrow (f:e1) (to (f:jlr) (f:id)))) none)))',
        '(= (f:of $k) (if (== $k 0) (fragment (stages (f:s0)) f:oe (indices) (cone (f:s0) (routes (word)))) (if (== $k 1) (fragment (stages (f:s0)) f:oe (indices) (cone (f:e1) (routes (word 0)))) (fragment (stages (f:s0)) f:oe (indices) (cone (f:jlr) (routes (word 0 1)))))))',
        '(= (f:open $k) (if (== $k 0) (some (f:of 0)) (if (== $k 1) (some (f:of 1)) (if (== $k 2) (some (f:of 2)) none))))',
        # Cone checks + path commutation comparison (S0->E1->JLR vs S0->E2->JLR)!
        '!(RES "cone:lr" (gslt:check-transform-cone (f:D_lr) LNil 18000))',
        '!(RES "cone:rl" (gslt:check-transform-cone (f:D_rl) LNil 18000))',
        '!(RES "join:comm" (gslt:compare-transform-maps '
        '(along (diagram (stages (f:s0)) (arrows) (cone (f:s0) (routes (word)))) (legs (via (to (f:e1) (f:id)) (to (f:jlr) (f:id)))) (diagram (stages (f:jlr)) (arrows) (cone (f:jlr) (routes (word))))) '
        '(along (diagram (stages (f:s0)) (arrows) (cone (f:s0) (routes (word)))) (legs (via (to (f:e2) (f:id)) (to (f:jlr) (f:id)))) (diagram (stages (f:jlr)) (arrows) (cone (f:jlr) (routes (word))))) LNil 18000))',
    ]

    sym_ids = ("reach_AD", "judg_okA", "mod_A_boxBot_y", "beh_AB")
    for q in qs:
        q_s0 = q.metta_expr_fn("(f:s0)")
        forged_branch = (
            f'(superpose ((RES "chk_fix:{q.qid}" (gslt:check-transform-family (fixed (f:D_lr)) {q_s0} $r LNil 16000)) '
            f'(RES "forged_open:{q.qid}" (gslt:check-transform-family f:open {q_s0} $r LNil 16000))))'
        ) if not q.is_monotone else (
            f'(RES "chk_fix:{q.qid}" (gslt:check-transform-family (fixed (f:D_lr)) {q_s0} $r LNil 16000))'
        )
        cmds.append(
            f'!(let $r (gslt:search-transform-family (fixed (f:D_lr)) {q_s0} LNil (rounds 0 0 15000)) '
            f'(superpose ((RES "fix:{q.qid}" $r) '
            f'(case (car-atom $r) ((found {forged_branch}) ($other (RES "chk_fix:{q.qid}" SKIP)))))))'
        )
        open_rounds = "(rounds 0 3 15000)" if q.is_monotone else "(rounds 0 1 12000)"
        cmds.append(
            f'!(let $ro (gslt:search-transform-family f:open {q_s0} LNil {open_rounds}) '
            f'(superpose ((RES "open:{q.qid}" $ro) '
            f'(case (car-atom $ro) ((found (RES "chk_open:{q.qid}" (gslt:check-transform-family f:open {q_s0} $ro LNil 16000))) '
            f'($other (RES "chk_open:{q.qid}" SKIP)))))))'
        )
        if q.qid in sym_ids:
            cmds.append(f'!(RES "sym:{q.qid}" (gslt:search-transform-family (fixed (f:D_rl)) {q_s0} LNil (rounds 0 0 15000)))')

    got = run_metta_tagged(cmds, work, f"fork_{idx}")
    check_step_scope(res, work, f"fork_{idx}", cmds, "(f:D_lr)", qs, oj)

    for ck in ("cone:lr", "cone:rl"):
        res["checks"] += 1
        v = got.get(ck, "<MISSING>")
        if not (v.startswith("(Ok (syntax-action ") or v.startswith("(Ok (index-cone ")):
            res["wrongs"].append(f"fork#{idx} {ck} failed: {v[:150]}")
    res["checks"] += 1
    if not got.get("join:comm", "").startswith("(Ok (same-syntax-action "):
        res["cofinal_diffs"].append(f"fork#{idx} join square commutation failed: {got.get('join:comm', '')[:150]}")

    tA, tB, tD = Con("A", ()), Con("B", ()), Con("D", ())
    for q in qs:
        exp_j = q.eval_fn(oj)
        exp_u1 = q.eval_fn(ou1)
        exp_u2 = q.eval_fn(ou2)
        is_inf_unref = (
            (q.qid == "mod_A_isD_n" and not oj.can_refute_eq(tA, tD))
            or (q.qid == "beh_AB" and not (oj.reachable_eq_finite(tA) and oj.reachable_eq_finite(tB)))
        )

        v_fix = got.get(f"fix:{q.qid}", "<MISSING>")
        fix_found = v_fix.startswith("(found ")
        res["checks"] += 1
        if fix_found and not exp_j:
            res["wrongs"].append(f"fork#{idx} FIXED FALSE POSITIVE {q.qid}: RefCalc(J)=False, CeTTa={v_fix[:140]}")
        elif (not fix_found) and exp_j and not is_inf_unref:
            res["wrongs"].append(f"fork#{idx} FIXED MISSED {q.qid}: RefCalc(J)=True, CeTTa={v_fix[:140]}")
        if fix_found:
            res["checks"] += 1
            if not got.get(f"chk_fix:{q.qid}", "").startswith("(Ok "):
                res["wrongs"].append(f"fork#{idx} FIXED REPLAY FAILED {q.qid}: {got.get(f'chk_fix:{q.qid}', '')[:140]}")

        v_open = got.get(f"open:{q.qid}", "<MISSING>")
        open_found = v_open.startswith("(found ")
        res["checks"] += 1
        if open_found:
            if not (exp_j and exp_u1 and exp_u2):
                res["open_violations"].append(
                    f"fork#{idx} OPEN FUTURE VIOLATION {q.qid}: RefCalc(J={exp_j}, U1={exp_u1}, U2={exp_u2})"
                )
            if not q.is_monotone:
                res["open_violations"].append(f"fork#{idx} OPEN NON-MONOTONE CLAIM {q.qid}!")
            res["checks"] += 1
            if not got.get(f"chk_open:{q.qid}", "").startswith("(Ok "):
                res["wrongs"].append(f"fork#{idx} OPEN REPLAY FAILED {q.qid}: {got.get(f'chk_open:{q.qid}', '')[:140]}")
        elif q.is_monotone and exp_j:
            res["wrongs"].append(f"fork#{idx} OPEN MISSED MONOTONE {q.qid}: RefCalc(J)=True, CeTTa={v_open[:140]}")

        if fix_found and not q.is_monotone:
            res["checks"] += 1
            if got.get(f"forged_open:{q.qid}", "").startswith("(Ok "):
                res["forged_accepted"].append(f"fork#{idx} FORGED RECEIPT ACCEPTED ON OPEN {q.qid}!")

        if q.qid in sym_ids:
            res["checks"] += 1
            vs = got.get(f"sym:{q.qid}", "<MISSING>")
            if vs.startswith("(found ") != fix_found:
                res["cofinal_diffs"].append(f"fork#{idx} SYM MISMATCH {q.qid}: lr={fix_found} vs rl={vs[:120]}")

    return res


def run_families_fuzz(
    chains: int = 20,
    forks: int = 20,
    seed: int = 2030,
    jobs: int = 3,
    work_root: Path | None = None,
    quiet: bool = False,
) -> tuple[int, dict[str, int]]:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_families_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"families_s{seed}"
        work.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()

        master = random.Random(seed)
        tasks: list[tuple[str, int, int]] = []
        for i in range(chains):
            tasks.append(("chain", i, master.randint(1, 10**9)))
        for i in range(forks):
            tasks.append(("fork", i, master.randint(1, 10**9)))

        tot = {
            "chains": 0, "forks": 0, "checks": 0, "wrongs": 0, "errors": 0,
            "false_approvals": 0, "held_back": 0, "cofinal_diffs": 0,
            "open_violations": 0, "forged_accepted": 0,
        }

        def run_one(kind: str, i: int, seed_i: int):
            rng = random.Random(seed_i)
            w = work / f"{kind}_{i:03d}"
            w.mkdir(parents=True, exist_ok=True)
            res = test_one_chain_family(rng, i, w) if kind == "chain" else test_one_fork_join_family(rng, i, w)
            has_bad = any(
                res[k] for k in ("wrongs", "false_approvals", "held_back", "cofinal_diffs", "open_violations", "forged_accepted")
            )
            if not has_bad:
                shutil.rmtree(w, ignore_errors=True)
            return res

        done = 0
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            fut_to_meta = {ex.submit(run_one, k, i, s): (k, i) for k, i, s in tasks}
            for f in as_completed(fut_to_meta):
                k, i = fut_to_meta[f]
                try:
                    r = f.result()
                except Exception as exc:
                    tot["errors"] += 1
                    print(f"  [ERR] {k}#{i}: {type(exc).__name__}: {exc}", flush=True)
                    done += 1
                    continue
                tot["chains" if r["topo"] == "chain" else "forks"] += 1
                tot["checks"] += r["checks"]
                for key, label in (
                    ("wrongs", "WRONG"),
                    ("false_approvals", "FAMILY_FALSE_APPROVAL"),
                    ("held_back", "FAMILY_HELD_BACK"),
                    ("cofinal_diffs", "COFINAL_DIFF"),
                    ("open_violations", "OPEN_FUTURE_VIOLATION"),
                    ("forged_accepted", "FORGED_ACCEPTED"),
                ):
                    tot[key] += len(r[key])
                    for msg in r[key][:3]:
                        print(f"  [{label}] {msg}", flush=True)
                done += 1
                if not quiet and (done % 5 == 0 or done == len(tasks)):
                    dt = time.monotonic() - t0
                    print(
                        f"  progress {done:3d}/{len(tasks)} ({dt:5.1f}s): checks={tot['checks']} "
                        f"ERR={tot['errors']} WRONG={tot['wrongs']} FALSE_APP={tot['false_approvals']} "
                        f"HELD_BACK={tot['held_back']} COFINAL={tot['cofinal_diffs']} "
                        f"OPEN_VIOL={tot['open_violations']} FORGED={tot['forged_accepted']}",
                        flush=True,
                    )

        dt = time.monotonic() - t0
        if not quiet:
            print(f"\n=== RANDOM FAMILIES (Ind(GSLT)) FUZZ SUMMARY ({dt:.1f}s, {len(tasks)} families) ===")
            print(f"  Chains tested         : {tot['chains']}")
            print(f"  Forks with joins      : {tot['forks']}")
            print(f"  Total independent chks: {tot['checks']}")
            print(f"  Errors/timeouts       : {tot['errors']}")
            print(f"  WRONG (fixed/replay)  : {tot['wrongs']}")
            print(f"  OPEN_FUTURE_VIOLATION : {tot['open_violations']}")
            print(f"  FORGED_ACCEPTED       : {tot['forged_accepted']}")
            print(f"  COFINAL_DIFF          : {tot['cofinal_diffs']}")
            print(f"  FAMILY_FALSE_APPROVAL : {tot['false_approvals']}")
            print(f"  FAMILY_HELD_BACK      : {tot['held_back']}")
        bad = (
            tot["errors"] + tot["wrongs"] + tot["false_approvals"] + tot["held_back"]
            + tot["cofinal_diffs"] + tot["open_violations"] + tot["forged_accepted"]
        )
        if bad == 0:
            shutil.rmtree(work, ignore_errors=True)
        return (0 if bad == 0 else 1), tot
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent random Ind(GSLT) family differential fuzzer.")
    ap.add_argument("--seed", type=int, default=2030)
    ap.add_argument("--chains", type=int, default=20)
    ap.add_argument("--forks", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--cetta", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("--work", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    args = ap.parse_args()
    if args.cetta is not None:
        set_cetta(args.cetta)
    rc, _ = run_families_fuzz(
        chains=args.chains, forks=args.forks, seed=args.seed, jobs=args.jobs, work_root=args.work
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
