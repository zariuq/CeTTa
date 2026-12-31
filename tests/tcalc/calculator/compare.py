#!/usr/bin/env python3
"""Differential comparison harness and 18-suite self-test (Calculator vs CeTTa).

Compares the independent pure-Python reference calculator against CeTTa on:
  - Type-first, declaration-scoped literal ownership and ambiguity refusal
  - Successors, outcomes, equalities (=), 1-step (~>), multi-step (~>*),
    relational and functional judgments, modal (dia/box), and strict typing
  - Both internal=presentation and internal=equational
  - Nine calculator-free laws: budget monotonicity, step-is-path, symmetric
    equality-is-path, target/source equality closure, path composition,
    NO-UNDECIDED, rule-order invariance, and unrelated-rule invariance
  - Big-term machinery stress (13/57-element collections, depth-50 nesting)
    and short-proof fairness detection (MISSED@200k)

Usage:
  python3 tests/tcalc/calculator/compare.py [--cetta PATH] [--work DIR]
"""

from __future__ import annotations

import argparse
from contextlib import nullcontext
from dataclasses import dataclass, field
import json
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from threading import BoundedSemaphore
import time

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.printer import parse_tcalc_term, print_module, sort_to_tcalc, term_to_tcalc
from calculator.calculator import InternalMode, RefCalc, infer_sort, norm_term
from calculator.language import (
    BV,
    BinderParam,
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

REPO = Path(__file__).resolve().parents[3]
CETTA = REPO / "cetta"
LIB_MODAL = REPO / "lib/tcalc_gslt_modal_maps.metta"
LIB_IND = REPO / "lib/tcalc_gslt_ind.metta"
LIB_EVENT_MAPS = REPO / "lib/tcalc_gslt_event_maps.metta"
LIB_TRANSFORM = REPO / "lib/tcalc_gslt_transform.metta"
_slots = nullcontext()


def set_jobs(jobs: int | None) -> None:
    """Share one subprocess budget across the calculator's nested worker pools."""
    global _slots
    _slots = BoundedSemaphore(jobs) if jobs is not None else nullcontext()


def set_cetta(path: Path | str) -> None:
    global CETTA
    CETTA = Path(path).resolve()


def get_cetta() -> Path:
    return CETTA


@dataclass
class DiffReport:
    lang_name: str
    checks: int = 0
    unknowns: int = 0
    wrongs: list[str] = field(default_factory=list)
    missed: list[str] = field(default_factory=list)
    literal_owners_diffs: list[str] = field(default_factory=list)
    bug3_judg_diffs: list[str] = field(default_factory=list)


def compile_module_text(mod_text: str, work: Path, stem: str) -> tuple[bool, Path, str]:
    mod_p = work / f"{stem}.module"
    tc_p = work / f"{stem}.tcalc"
    drv_p = work / f"{stem}.compile.metta"
    mod_p.write_text(mod_text)
    if tc_p.exists():
        tc_p.unlink()
    drv_p.write_text(
        f'!(import! &self {json.dumps(str(LIB_MODAL))})\n'
        f'!(let $c (gslt:compile-inferences {json.dumps(str(mod_p))} "" LNil) '
        f'(case $c (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(tc_p))} $t) (println! (OK $r $f)))) '
        f'($e (println! (ERR $e))))))\n'
    )
    proc = run_limited([str(get_cetta()), str(drv_p)], 60)
    if proc.returncode != 0 or "(OK " not in proc.stdout or not tc_p.exists():
        return False, mod_p, (proc.stdout + proc.stderr).strip()[:280]
    return True, mod_p, tc_p.read_text()


def run_limited(command: list[str], seconds: int) -> subprocess.CompletedProcess:
    """Allow processor time per request, including requests batched in one driver.

    The generators write one directive per query at the left margin.
    Sharing imports across queries does not change the search budget
    of any one query. Keep a separate elapsed-time guard for stalls.
    """
    driver = Path(command[-1])
    if driver.suffix == ".metta" and driver.is_file():
        with driver.open(encoding="utf-8") as lines:
            requests = sum(line.startswith("!(") and not line.startswith("!(import!") for line in lines)
        seconds *= max(1, requests)
    limited = ["sh", "-c", f'ulimit -S -t {seconds}; exec "$@"', "sh", *command]
    with _slots:
        proc = subprocess.run(limited, capture_output=True, text=True, timeout=20 * seconds)
    # The HE adapter propagates a signal as a shell exit status.
    if proc.returncode in (-signal.SIGXCPU, 128 + signal.SIGXCPU):
        raise subprocess.TimeoutExpired(command, seconds, proc.stdout, proc.stderr)
    return proc


def run_tcalc(tc_text: str, tail: str, work: Path, stem: str, profile: str = "budget=30000", timeout: int = 20) -> list[str]:
    p = work / f"{stem}.tcalc"
    p.write_text(tc_text + "\n" + tail + "\n")
    cmd = [str(get_cetta()), "--lang", "tcalc"]
    if profile:
        cmd.extend(["--profile", profile])
    cmd.append(str(p))
    try:
        proc = run_limited(cmd, timeout)
    except subprocess.TimeoutExpired:
        return ["ERR:timeout"]
    if proc.returncode != 0:
        err_src = proc.stderr.strip() or proc.stdout.strip()
        err = err_src.splitlines()[0] if err_src else f"rc={proc.returncode}"
        return [f"ERR:{err}"]
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def parse_successors(lines: list[str]) -> tuple[list[str], bool, str | None]:
    if lines and lines[0].startswith("ERR:"):
        return [], False, lines[0]
    succs, comp = [], False
    for line in lines:
        if line.startswith("(successor "):
            rest = line[len("(successor "):]
            d = 0
            for i, ch in enumerate(rest):
                if ch == "(": d += 1
                elif ch == ")": d -= 1
                elif ch == " " and d == 0:
                    succs.append(rest[:i].strip())
                    break
        elif line.startswith("(successors complete ") or line.startswith("(successors refused "):
            comp = True
        elif line.startswith("(successors undecided"):
            return succs, False, f"UNDECIDED_LAW_VIOLATION:{line}"
    return succs, comp, None


def parse_outcomes(lines: list[str]) -> tuple[list[str], bool, str | None]:
    if lines and lines[0].startswith("ERR:"):
        return [], False, lines[0]
    outs, fin = [], False
    for line in lines:
        if line.startswith("(outcome ") and line.endswith(")"):
            outs.append(line[len("(outcome "):-1].strip())
        elif "(finished true)" in line:
            fin = True
    return outs, fin, None


import re


def parse_proof_status_work(lines: list[str]) -> tuple[str, int | None]:
    if lines and lines[0].startswith("ERR:"):
        return lines[0], None
    for line in reversed(lines):
        m_w = re.search(r"\(work (\d+)\)", line)
        w = int(m_w.group(1)) if m_w else None
        if line.startswith("(proof proved "): return "proved", w
        if line.startswith("(proof refused "): return "refused", w
        if line.startswith("(proof unfinished "): return "unfinished", w
        if line.startswith("(proof undecided"): return f"UNDECIDED_LAW_VIOLATION:{line}", w
    return f"other:{lines[-1][:60] if lines else '<EMPTY>'}", None


def parse_proof_status(lines: list[str]) -> str:
    return parse_proof_status_work(lines)[0]


def parse_query_status(lines: list[str], pred: str) -> tuple[str, list[str]]:
    if lines and lines[0].startswith("ERR:"):
        return lines[0], []
    answers = [l for l in lines if l.startswith(f"(answer {pred} ") or l == f"(answer {pred})"]
    for line in reversed(lines):
        if line.startswith(f"(queried {pred} "):
            status = line[len(f"(queried {pred} "):-1].strip()
            if status == "undecided":
                return f"UNDECIDED_LAW_VIOLATION:{line}", answers
            return status, answers
    return f"other:{lines[-1][:60] if lines else '<EMPTY>'}", answers


def run_modal_batch(mod_p: Path, queries: list[tuple[str, str, str, str]], work: Path, stem: str, budget: int = 25000) -> dict[str, str]:
    if not queries:
        return {}
    cmds = [f'!(import! &self {json.dumps(str(LIB_MODAL))})']
    mp = json.dumps(str(mod_p))
    for qid, s_str, t_str, f_str in queries:
        cmds.append(
            f'!(RES "{qid}" (gslt:observe-transform-modal declared '
            f'(at (stage {mp} "") {s_str} {t_str}) {f_str} LNil {budget}))'
        )
    drv = work / f"{stem}_modal.metta"
    drv.write_text("\n".join(cmds) + "\n")
    try:
        proc = run_limited([str(get_cetta()), str(drv)], 45)
    except subprocess.TimeoutExpired:
        return {qid: "timeout" for qid, *_ in queries}
    out: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "') and s.endswith(")"):
            q2 = s.index('"', 6)
            qid = s[6:q2]
            val = s[q2 + 2 : -1].strip()
            if val.startswith("(modal yes "): out[qid] = "yes"
            elif val.startswith("(modal no "): out[qid] = "no"
            elif val.startswith("(modal pending "): out[qid] = "pending"
            else: out[qid] = f"other:{val[:50]}"
    return out


def _has_multi_coll_literal_risk(lang: LangSpec) -> bool:
    """True when lang exercises multi-collection ownership, extension ownership, or bare-to-named rules."""
    # Group collection constructors by (kind, elem_sort)
    by_ke: dict[tuple[str, Sort], list[CtorSpec]] = {}
    for c in lang.ctors:
        if c.is_coll_ctor:
            assert c.coll_kind is not None and c.coll_elem_sort is not None
            by_ke.setdefault((c.coll_kind, c.coll_elem_sort), []).append(c)
    if any(len(v) >= 2 for v in by_ke.values()):
        return True
    if lang.has_extension and any(c.is_coll_ctor for c in lang.ctors):
        return True
    # Bare-LHS to named-RHS rule (e.g. {K, K, ...r} ~> K0_0)
    for rw in lang.rewrites:
        if isinstance(rw.lhs, PCollLit) and not isinstance(rw.rhs, PCollLit):
            return True
    return False


def _pat_builds_bag_set(lang: LangSpec, p: Pat) -> bool:
    cmap = lang.ctor_map()
    if isinstance(p, PCollLit):
        return p.kind in ("bag", "set")
    if isinstance(p, PCon):
        c = cmap.get(p.name)
        if c is not None and c.is_coll_ctor and c.coll_kind in ("bag", "set"):
            return True
        return any(_pat_builds_bag_set(lang, a) for a in p.args)
    if isinstance(p, PLam):
        return _pat_builds_bag_set(lang, p.body)
    if isinstance(p, PSubst):
        return _pat_builds_bag_set(lang, p.body) or _pat_builds_bag_set(lang, p.arg)
    return False


def _has_bug3b_cond_built_risk(lang: LangSpec) -> bool:
    """True ONLY when a rewrite rule builds a HashBag/HashSet literal inside a JudgPrem (residual Bug #3b)."""
    def check_prems(ps: tuple[Premise, ...]) -> bool:
        for pr in ps:
            if isinstance(pr, JudgPrem):
                if any(_pat_builds_bag_set(lang, a) for a in pr.args):
                    return True
            elif isinstance(pr, ForAllPrem):
                if check_prems((pr.body,)):
                    return True
            elif isinstance(pr, FreshWithPrem):
                if check_prems(pr.hyps) or check_prems(pr.body):
                    return True
        return False
    return any(check_prems(rw.premises) for rw in lang.rewrites)


def compare_language(
    lang: LangSpec,
    test_terms: list[tuple[Sort, Term]],
    work: Path,
    stem: str,
    *,
    judg_queries: list[tuple[str, tuple[Term, ...]]] = (),
    cetta_mod_text: str | None = None,
    modes: tuple[InternalMode, ...] = ("presentation", "equational"),
    check_modal: bool = True,
    check_missed: bool = True,
    check_monotonicity: bool = True,
    budget: int = 30000,
    missed_budget: int = 200000,
) -> DiffReport:
    rep = DiffReport(lang.name)
    rc = RefCalc(lang)
    lit_risk = _has_multi_coll_literal_risk(lang) and (cetta_mod_text is None)
    bare_to_named_risk = (cetta_mod_text is None) and any(
        isinstance(rw.lhs, PCollLit) and not isinstance(rw.rhs, PCollLit) for rw in lang.rewrites
    )
    b3_risk = False  # Hard-check all bag/set collection judgments directly
    do_missed = check_missed and (cetta_mod_text is None)
    do_mono = check_monotonicity and (cetta_mod_text is None)

    def record_diff(msg: str, is_judg_related: bool = False):
        if lit_risk and (
            "UNSOUND succ(" in msg
            or "UNREACHABLE outcome(" in msg
            or "UNSOUND PROOF " in msg
            or "AMBIGUOUS literal" in msg
            or "[modal]" in msg
            or "MISSING succ(" in msg
            or "MISSING outcome(" in msg
            or "NON-NORMAL outcome(" in msg
            or "FALSE REFUSAL " in msg
            or (bare_to_named_risk and "TYPE VIOLATION" in msg)
        ):
            rep.literal_owners_diffs.append(msg)
        elif b3_risk and is_judg_related:
            rep.bug3_judg_diffs.append(msg)
        else:
            rep.wrongs.append(msg)

    mod_text = cetta_mod_text if cetta_mod_text is not None else print_module(lang)
    ok, mod_p, tc_or_err = compile_module_text(mod_text, work, stem)

    # Check Literal Owners Law 1c: ambiguous multi-unmarked rule MUST be refused!
    if rc.ambiguous_rules and cetta_mod_text is None:
        rep.checks += 1
        if ok:
            record_diff(f"AMBIGUOUS literal rules {rc.ambiguous_rules} should be refused, but CeTTa compiled OK")
        return rep

    if not ok:
        rep.wrongs.append(f"compile failed: {tc_or_err}")
        return rep

    # Check bare-LHS to named-RHS cross-sort clause directly on compiled .tcalc (Law 2 check!)
    if cetta_mod_text is None:
        for rw in lang.rewrites:
            if isinstance(rw.lhs, PCollLit) and not isinstance(rw.rhs, PCollLit):
                rep.checks += 1
                if f'(rewrite "{rw.name}" ' in tc_or_err and "(at (sorts (" in tc_or_err.split(f'(rewrite "{rw.name}" ')[1].splitlines()[0]:
                    record_diff(f"AMBIGUOUS literal / Law 2 cross-sort clause emitted on {rw.name}")

    proved_eqs: dict[tuple[Sort, str], set[str]] = {}  # (sort, t_sexpr) -> set of CeTTa-proved equal sexprs!

    for mode in modes:
        prof = f"internal={mode},budget={budget}"
        prof_hi = f"internal={mode},budget={missed_budget}"
        prof_lo = f"internal={mode},budget=1500"
        proved_steps: list[tuple[Sort, str, str]] = []
        proved_paths: list[tuple[Sort, str, str]] = []
        complete_succs: dict[tuple[Sort, str], list[str]] = {}
        # 0. STANDALONE JUDGMENT QUERIES (send raw un-sorted qargs to CeTTa!)
        for ji, (pred, qargs) in enumerate(judg_queries):
            rep.checks += 1
            jd = lang.judg_map()[pred]
            n_in = len(jd.in_sorts)
            norm_args = tuple(norm_term(lang, a) for a in qargs)
            ref_ans = rc.query_judgment_ground(pred, norm_args, internal=mode)
            if len(jd.out_sorts) == 0:
                q_str = f"(query {pred} " + " ".join(term_to_tcalc(lang, a) for a in qargs) + ")"
                tag_j = "judg"
            else:
                in_s = " ".join(term_to_tcalc(lang, a) for a in qargs[:n_in])
                out_s = " ".join(term_to_tcalc(lang, a) for a in qargs[n_in:])
                q_str = f"(query {pred} {in_s} (out {out_s}))"
                tag_j = "judg-fn"
            st, _ = parse_query_status(run_tcalc(tc_or_err, q_str, work, f"{stem}_{mode}_j{ji}", prof), pred)
            if st in ("incomplete", "unfinished") and ref_ans == "yes" and do_missed and rc.judg_short(pred, norm_args, internal=mode, max_uses=3):
                st2, _ = parse_query_status(run_tcalc(tc_or_err, q_str, work, f"{stem}_{mode}_j{ji}_hi", prof_hi, timeout=25), pred)
                if st2 in ("incomplete", "unfinished") or st2 == "ERR:timeout":
                    rep.missed.append(f"[{mode}] MISSED@{missed_budget} {tag_j} {q_str} (<=3 uses)")
                    continue
                st = st2
            if ref_ans == "yes" and st == "refused":
                record_diff(f"[{mode}] {tag_j} {q_str}: RefCalc=yes, CeTTa=refused")
            elif ref_ans == "no" and st == "answered":
                record_diff(f"[{mode}] {tag_j} {q_str}: RefCalc=no, CeTTa=answered")
            elif ref_ans == "unknown" or st in ("incomplete", "unfinished"):
                rep.unknowns += 1
            elif st.startswith("ERR:") or st.startswith("other:"):
                rep.wrongs.append(f"[{mode}] {tag_j} {q_str} error: {st}")

        # 1..3. TERMS: SUCCESSORS, OUTCOMES, EQUALITIES, 1-STEP, MULTI-STEP
        for ti, (sort, raw_term) in enumerate(test_terms):
            t = norm_term(lang, raw_term)
            assert infer_sort(lang, t) == sort, f"generator sort mismatch: {t} vs {sort}"
            s_sexpr = sort_to_tcalc(sort)
            t_sexpr = term_to_tcalc(lang, t)

            # 1. SUCCESSORS
            rep.checks += 1
            ref_succs, ref_s_comp = rc.successors(sort, t, internal=mode)
            c_succ_strs, c_s_comp, c_err = parse_successors(
                run_tcalc(tc_or_err, f"(successors {s_sexpr} {t_sexpr})", work, f"{stem}_{mode}_s{ti}", prof)
            )
            if c_err:
                rep.wrongs.append(f"[{mode}] succ({t_sexpr}) error: {c_err}")
                continue
            if c_s_comp:
                complete_succs[(sort, t_sexpr)] = list(c_succ_strs)
            for cs in c_succ_strs:
                proved_steps.append((sort, t_sexpr, cs))
                proved_paths.append((sort, t_sexpr, cs))
            c_succ_terms: list[Term] = []
            for cs in c_succ_strs:
                try:
                    ct = parse_tcalc_term(lang, cs)
                except Exception as exc:
                    rep.wrongs.append(f"[{mode}] succ({t_sexpr}) unparseable {cs!r}: {exc}")
                    continue
                ct_sort = infer_sort(lang, ct)
                if ct_sort != sort:
                    record_diff(f"[{mode}] TYPE VIOLATION in succ({t_sexpr}): {cs} has sort {ct_sort}, expected {sort}")
                    continue
                c_succ_terms.append(ct)
                if ref_s_comp:
                    matched, any_unk = False, False
                    for rsample in ref_succs.values():
                        eq = rc.are_equal(sort, ct, rsample)
                        if eq == "yes": matched = True; break
                        if eq == "unknown": any_unk = True
                    if not matched:
                        if any_unk: rep.unknowns += 1
                        else:
                            record_diff(
                                f"[{mode}] UNSOUND succ({t_sexpr}): CeTTa={cs}, "
                                f"RefCalc={[term_to_tcalc(lang, x) for x in ref_succs.values()]}",
                                is_judg_related=b3_risk,
                            )
                else:
                    rep.unknowns += 1

            if c_s_comp:
                for rsample in ref_succs.values():
                    matched, any_unk = False, False
                    for ct in c_succ_terms:
                        eq = rc.are_equal(sort, ct, rsample)
                        if eq == "yes": matched = True; break
                        if eq == "unknown": any_unk = True
                    if not matched:
                        if any_unk: rep.unknowns += 1
                        else:
                            record_diff(
                                f"[{mode}] MISSING succ({t_sexpr}): RefCalc={term_to_tcalc(lang, rsample)}, CeTTa={c_succ_strs}",
                                is_judg_related=b3_risk,
                            )
            else:
                # Check if CeTTa missed a short (<=3-use) successor even at budget=200k!
                if not c_s_comp and do_missed and ref_succs:
                    missing_short: list[Term] = []
                    for rsample in ref_succs.values():
                        if rc.step_short_cost(sort, t, rsample, internal=mode, max_uses=3) is not None:
                            if not any(rc.are_equal(sort, ct, rsample) == "yes" for ct in c_succ_terms):
                                missing_short.append(rsample)
                    if missing_short:
                        hi_strs, hi_comp, hi_err = parse_successors(
                            run_tcalc(tc_or_err, f"(successors {s_sexpr} {t_sexpr})", work, f"{stem}_{mode}_s{ti}_hi", prof_hi, timeout=25)
                        )
                        hi_terms: list[Term] = []
                        if not hi_err:
                            for hs in hi_strs:
                                try: hi_terms.append(parse_tcalc_term(lang, hs))
                                except Exception: pass
                        still_miss = [
                            rs for rs in missing_short
                            if not any(rc.are_equal(sort, ht, rs) == "yes" for ht in hi_terms)
                        ]
                        if still_miss:
                            if hi_comp:
                                record_diff(
                                    f"[{mode}] MISSING succ({t_sexpr})@{missed_budget}: RefCalc={term_to_tcalc(lang, still_miss[0])}, CeTTa={hi_strs}",
                                    is_judg_related=b3_risk,
                                )
                            else:
                                rep.missed.append(
                                    f"[{mode}] MISSED@{missed_budget} succ({t_sexpr}): missing short succ {term_to_tcalc(lang, still_miss[0])}"
                                )
                        else:
                            rep.unknowns += 1
                    else:
                        rep.unknowns += 1
                else:
                    rep.unknowns += 1

            # 1B. BUDGET MONOTONICITY on successors (bigger budget never finds less!)
            if do_mono and ti < 2 and (mode == modes[0] or bool(lang.equations)):
                rep.checks += 1
                lo_strs, lo_comp, lo_err = parse_successors(
                    run_tcalc(tc_or_err, f"(successors {s_sexpr} {t_sexpr})", work, f"{stem}_{mode}_s{ti}_lo", prof_lo)
                )
                if not lo_err:
                    if lo_comp and not c_s_comp:
                        rep.wrongs.append(f"[{mode}] [BUDGET-MONO] succ({t_sexpr}) complete at 1500 but incomplete at {budget}")
                    for ls in lo_strs:
                        try:
                            lt = parse_tcalc_term(lang, ls)
                        except Exception:
                            continue
                        if not any(rc.are_equal(sort, lt, ct) != "no" for ct in c_succ_terms):
                            rep.wrongs.append(f"[{mode}] [BUDGET-MONO] succ({t_sexpr}) found {ls} at 1500 but LOST at {budget} ({c_succ_strs})")

            # 2. OUTCOMES (plain & SortApp sorts; skip raw CollSort)
            if not isinstance(sort, CollSort):
                rep.checks += 1
                rg = rc.reach_graph(sort, t, internal=mode)
                c_out_strs, c_fin, c_oerr = parse_outcomes(
                    run_tcalc(tc_or_err, t_sexpr, work, f"{stem}_{mode}_o{ti}", prof)
                )
                if c_oerr:
                    rep.wrongs.append(f"[{mode}] outcomes({t_sexpr}) error: {c_oerr}")
                else:
                    c_out_terms: list[Term] = []
                    for co in c_out_strs:
                        try:
                            cot = parse_tcalc_term(lang, co)
                        except Exception as exc:
                            rep.wrongs.append(f"[{mode}] outcome({t_sexpr}) unparseable {co!r}: {exc}")
                            continue
                        co_sort = infer_sort(lang, cot)
                        if co_sort != sort:
                            record_diff(f"[{mode}] TYPE VIOLATION in outcome({t_sexpr}): {co} has sort {co_sort}, expected {sort}")
                            continue
                        c_out_terms.append(cot)
                        cot_succs, _ = rc.successors(sort, cot, internal=mode)
                        if cot_succs:
                            record_diff(f"[{mode}] NON-NORMAL outcome({t_sexpr}): CeTTa={co}", is_judg_related=b3_risk)
                        if rg["complete"]:
                            in_v, unk_v = False, False
                            for vrep in rg["visited"].keys():
                                eq = rc.are_equal(sort, cot, vrep)
                                if eq == "yes": in_v = True; break
                                if eq == "unknown": unk_v = True
                            if not in_v:
                                if unk_v: rep.unknowns += 1
                                else: record_diff(f"[{mode}] UNREACHABLE outcome({t_sexpr}): CeTTa={co}", is_judg_related=b3_risk)
                    if c_fin and rg["outcomes_complete"]:
                        for nrep in rg["normals"]:
                            found_o, unk_o = False, False
                            for cot in c_out_terms:
                                eq = rc.are_equal(sort, cot, nrep)
                                if eq == "yes": found_o = True; break
                                if eq == "unknown": unk_o = True
                            if not found_o:
                                if unk_o: rep.unknowns += 1
                                else:
                                    record_diff(
                                        f"[{mode}] MISSING outcome({t_sexpr}): RefCalc={term_to_tcalc(lang, nrep)}, CeTTa={c_out_strs}",
                                        is_judg_related=b3_risk,
                                    )

            # 3A. DIRECT EQUALITIES (=) in first mode: check ALL same-sort pairs with RefCalc.are_equal == yes + 1 no!
            if mode == modes[0]:
                eq_targets: list[Term] = []
                got_neg = False
                for tj in range(ti + 1, len(test_terms)):
                    osort, oterm = test_terms[tj]
                    if osort != sort:
                        continue
                    ont = norm_term(lang, oterm)
                    if ont == t or ont in eq_targets:
                        continue
                    ans = rc.are_equal(sort, t, ont)
                    if ans == "yes":
                        eq_targets.append(ont)
                    elif ans == "no" and not got_neg:
                        eq_targets.append(ont)
                        got_neg = True
                for ej, etgt in enumerate(eq_targets[:3]):
                    rep.checks += 1
                    et_s = term_to_tcalc(lang, etgt)
                    ref_eq = rc.are_equal(sort, t, etgt)
                    c_eq, c_eq_w = parse_proof_status_work(
                        run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} = {et_s})", work, f"{stem}_eq_{ti}_{ej}", prof)
                    )
                    if c_eq == "unfinished" and ref_eq == "yes" and c_eq_w is not None and c_eq_w < (budget // 2) and do_missed:
                        rep.missed.append(f"[eq] UNDER-BUDGET-UNFINISHED {t_sexpr} = {et_s} (work={c_eq_w} < {budget})")
                        continue
                    if c_eq == "unfinished" and ref_eq == "yes" and do_missed:
                        ed = rc.eq_short_dist(sort, t, etgt, max_d=3)
                        if ed is not None:
                            c_eq2, c_eq2_w = parse_proof_status_work(
                                run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} = {et_s})", work, f"{stem}_eq_{ti}_{ej}_hi", prof_hi, timeout=25)
                            )
                            if c_eq2 in ("unfinished", "ERR:timeout"):
                                rep.missed.append(f"[eq] MISSED@{missed_budget} {t_sexpr} = {et_s} ({ed} uses, work={c_eq2_w})")
                                continue
                            c_eq = c_eq2
                    if c_eq == "proved":
                        proved_eqs.setdefault((sort, t_sexpr), set()).add(et_s)
                        proved_eqs.setdefault((sort, et_s), set()).add(t_sexpr)
                        # Calculator-free Law: x = y gives x ~>* y BOTH WAYS!
                        if do_mono:
                            for dtag, lhs_e, rhs_e in (("f", t_sexpr, et_s), ("r", et_s, t_sexpr)):
                                rep.checks += 1
                                p_st, p_w = parse_proof_status_work(
                                    run_tcalc(tc_or_err, f"(prove {s_sexpr} {lhs_e} ~>* {rhs_e})", work, f"{stem}_eqpath_{ti}_{ej}_{dtag}", prof)
                                )
                                if p_st == "refused":
                                    rep.wrongs.append(f"[LAW:EQ-IS-PATH] proved {t_sexpr} = {et_s}, but REFUSED {lhs_e} ~>* {rhs_e}")
                                elif p_st == "unfinished" and p_w is not None and p_w < (budget // 2) and do_missed:
                                    rep.missed.append(f"[LAW:EQ-IS-PATH] UNDER-BUDGET-UNFINISHED {lhs_e} ~>* {rhs_e} (work={p_w} < {budget})")
                    if ref_eq == "yes" and c_eq == "refused":
                        record_diff(f"[eq] FALSE REFUSAL {t_sexpr} = {et_s}")
                    elif ref_eq == "no" and c_eq == "proved":
                        record_diff(f"[eq] UNSOUND PROOF {t_sexpr} = {et_s}")
                    elif ref_eq == "unknown" or c_eq == "unfinished":
                        rep.unknowns += 1
                    elif c_eq.startswith("ERR:") or c_eq.startswith("other:"):
                        rep.wrongs.append(f"[eq] prove = error: {c_eq}")

            # 3B. 1-STEP (~>) & MULTI-STEP (~>*)
            rw_targets: list[Term] = []
            if ref_succs:
                rw_targets.append(next(iter(ref_succs.values())))
            for osort, oterm in test_terms:
                ont = norm_term(lang, oterm)
                if osort == sort and ont != t and ont not in rw_targets:
                    rw_targets.append(ont)
                    break
            for kj, tgt in enumerate(rw_targets[:2]):
                tgt_s = term_to_tcalc(lang, tgt)
                st_by_op: dict[str, str] = {}
                for op, ref_ans, tag_op in (
                    ("~>", rc.step_check(sort, t, tgt, internal=mode), "p1"),
                    ("~>*", rc.reach_check(sort, t, tgt, internal=mode), "pm"),
                ):
                    rep.checks += 1
                    c_st, c_w = parse_proof_status_work(
                        run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} {op} {tgt_s})", work, f"{stem}_{mode}_{tag_op}_{ti}_{kj}", prof)
                    )
                    if c_st == "unfinished" and ref_ans == "yes" and c_w is not None and c_w < (budget // 2) and do_missed:
                        rep.missed.append(f"[{mode}] UNDER-BUDGET-UNFINISHED {t_sexpr} {op} {tgt_s} (work={c_w} < {budget})")
                        st_by_op[op] = c_st
                        continue
                    if c_st == "unfinished" and ref_ans == "yes" and do_missed:
                        scost = (
                            rc.step_short_cost(sort, t, tgt, internal=mode, max_uses=3)
                            if op == "~>"
                            else rc.reach_short_cost(sort, t, tgt, internal=mode, max_uses=3)
                        )
                        if scost is not None:
                            c_st2, c_w2 = parse_proof_status_work(
                                run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} {op} {tgt_s})", work, f"{stem}_{mode}_{tag_op}_{ti}_{kj}_hi", prof_hi, timeout=25)
                            )
                            if c_st2 in ("unfinished", "ERR:timeout"):
                                rep.missed.append(f"[{mode}] MISSED@{missed_budget} {t_sexpr} {op} {tgt_s} ({scost} uses, work={c_w2})")
                                st_by_op[op] = c_st2
                                continue
                            c_st = c_st2
                    st_by_op[op] = c_st
                    if ref_ans == "yes" and c_st == "refused":
                        record_diff(f"[{mode}] FALSE REFUSAL {t_sexpr} {op} {tgt_s}", is_judg_related=b3_risk)
                    elif ref_ans == "no" and c_st == "proved":
                        record_diff(f"[{mode}] UNSOUND PROOF {t_sexpr} {op} {tgt_s}", is_judg_related=b3_risk)
                    elif ref_ans == "unknown" or c_st == "unfinished":
                        rep.unknowns += 1
                    elif c_st.startswith("ERR:") or c_st.startswith("other:"):
                        rep.wrongs.append(f"[{mode}] prove {op} error: {c_st}")

                    # Calculator-free Law: a step or a path may end at any term equal to its target!
                    if do_mono and c_st == "proved":
                        for z_idx, z_s in enumerate(sorted(proved_eqs.get((sort, tgt_s), set()))[:1]):
                            if z_s == tgt_s:
                                continue
                            rep.checks += 1
                            z_st, z_w = parse_proof_status_work(
                                run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} {op} {z_s})", work, f"{stem}_{mode}_teq_{tag_op}_{ti}_{kj}_{z_idx}", prof)
                            )
                            if z_st == "refused":
                                rep.wrongs.append(f"[{mode}] [LAW:TARGET-EQ] proved {t_sexpr} {op} {tgt_s} and {tgt_s} = {z_s}, but REFUSED {t_sexpr} {op} {z_s}")
                            elif z_st == "unfinished" and z_w is not None and z_w < (budget // 2) and do_missed:
                                rep.missed.append(f"[{mode}] [LAW:TARGET-EQ] UNDER-BUDGET-UNFINISHED {t_sexpr} {op} {z_s} (work={z_w} < {budget})")

                    # Budget monotonicity on first 1-step prove ~> (bigger budget never loses a verdict!)
                    if do_mono and op == "~>" and ti < 2 and kj == 0 and (mode == modes[0] or bool(lang.equations)):
                        rep.checks += 1
                        lo_st = parse_proof_status(
                            run_tcalc(tc_or_err, f"(prove {s_sexpr} {t_sexpr} {op} {tgt_s})", work, f"{stem}_{mode}_{tag_op}_{ti}_{kj}_lo", prof_lo)
                        )
                        if lo_st in ("proved", "refused") and c_st != lo_st:
                            rep.wrongs.append(
                                f"[{mode}] [BUDGET-MONO] {t_sexpr} {op} {tgt_s}: budget=1500 gave {lo_st}, budget={budget} gave {c_st}"
                            )
                # Calculator-free Law: every step is a path (x ~> y gives x ~>* y)!
                if st_by_op.get("~>") == "proved":
                    proved_steps.append((sort, t_sexpr, tgt_s))
                    proved_paths.append((sort, t_sexpr, tgt_s))
                if st_by_op.get("~>*") == "proved":
                    proved_paths.append((sort, t_sexpr, tgt_s))
                if do_mono and st_by_op.get("~>") == "proved" and st_by_op.get("~>*") == "refused":
                    rep.wrongs.append(f"[{mode}] [LAW:STEP-IS-PATH] proved {t_sexpr} ~> {tgt_s}, but REFUSED {t_sexpr} ~>* {tgt_s}")

        # Calculator-free Laws: SOURCE-EQ (x = y & y ~> z => x ~> z & complete succs(x) contains z) & PATH-COMPOSE (x ~>* y & y ~>* z => x ~>* z)
        if do_mono:
            # Also seed proved_paths with symmetric proved equalities where x ~>* y was proved!
            for (esort, x_s), y_set in proved_eqs.items():
                for y_s in y_set:
                    proved_paths.append((esort, x_s, y_s))

            # 1. SOURCE-EQ: x = y and y ~> z => x ~> z (and complete successors(x) cannot omit z!)
            seen_seq: set[tuple[Sort, str, str]] = set()
            seq_idx = 0
            for psort, y_s, z_s in proved_steps:
                if seq_idx >= 4:
                    break
                for x_s in sorted(proved_eqs.get((psort, y_s), set())):
                    if x_s == y_s or (psort, x_s, z_s) in seen_seq:
                        continue
                    seen_seq.add((psort, x_s, z_s))
                    seq_idx += 1
                    ss = sort_to_tcalc(psort)
                    rep.checks += 1
                    se_st, se_w = parse_proof_status_work(
                        run_tcalc(tc_or_err, f"(prove {ss} {x_s} ~> {z_s})", work, f"{stem}_{mode}_seq_{seq_idx}", prof)
                    )
                    if se_st == "refused":
                        rep.wrongs.append(f"[{mode}] [LAW:SOURCE-EQ] proved {x_s} = {y_s} and {y_s} ~> {z_s}, but REFUSED {x_s} ~> {z_s}")
                    elif se_st == "unfinished" and se_w is not None and se_w < (budget // 2) and do_missed:
                        rep.missed.append(f"[{mode}] [LAW:SOURCE-EQ] UNDER-BUDGET-UNFINISHED {x_s} ~> {z_s} (work={se_w} < {budget})")
                    # Check complete successors(x) contains z (modulo proved equality)!
                    if (psort, x_s) in complete_succs:
                        x_succs = complete_succs[(psort, x_s)]
                        if z_s not in x_succs:
                            # Verify z_s is not equal to any s in x_succs
                            all_neq = True
                            for s_i, cand_s in enumerate(x_succs):
                                eq_chk, _ = parse_proof_status_work(
                                    run_tcalc(tc_or_err, f"(prove {ss} {z_s} = {cand_s})", work, f"{stem}_{mode}_seqc_{seq_idx}_{s_i}", prof)
                                )
                                if eq_chk != "refused":
                                    all_neq = False
                                    break
                            if all_neq:
                                rep.wrongs.append(
                                    f"[{mode}] [LAW:EQ-SAME-SUCCS] proved {x_s} = {y_s} and {y_s} ~> {z_s}, "
                                    f"yet complete successors({x_s})={x_succs} omitted {z_s}"
                                )
                    if seq_idx >= 4:
                        break

            # 2. PATH-COMPOSE: x ~>* y and y ~>* z => x ~>* z!
            by_src: dict[tuple[Sort, str], set[str]] = {}
            for psort, a_s, b_s in proved_paths:
                if a_s != b_s:
                    by_src.setdefault((psort, a_s), set()).add(b_s)
            seen_pc: set[tuple[Sort, str, str]] = set()
            pc_idx = 0
            for (psort, x_s), ys in by_src.items():
                if pc_idx >= 4:
                    break
                for y_s in sorted(ys):
                    for z_s in sorted(by_src.get((psort, y_s), set())):
                        if z_s == x_s or z_s in ys or (psort, x_s, z_s) in seen_pc:
                            continue
                        seen_pc.add((psort, x_s, z_s))
                        pc_idx += 1
                        ss = sort_to_tcalc(psort)
                        rep.checks += 1
                        pc_st, pc_w = parse_proof_status_work(
                            run_tcalc(tc_or_err, f"(prove {ss} {x_s} ~>* {z_s})", work, f"{stem}_{mode}_pcomp_{pc_idx}", prof)
                        )
                        if pc_st == "refused":
                            rep.wrongs.append(
                                f"[{mode}] [LAW:PATH-COMPOSE] proved {x_s} ~>* {y_s} and {y_s} ~>* {z_s}, but REFUSED {x_s} ~>* {z_s}"
                            )
                        elif pc_st == "unfinished" and pc_w is not None and pc_w < (budget // 2) and do_missed:
                            rep.missed.append(
                                f"[{mode}] [LAW:PATH-COMPOSE] UNDER-BUDGET-UNFINISHED {x_s} ~>* {z_s} (work={pc_w} < {budget})"
                            )
                        if pc_idx >= 4:
                            break
                    if pc_idx >= 4:
                        break

    # 4. MODAL ANSWERS (presentation mode, plain sorts only)
    if check_modal:
        m_queries: list[tuple[str, str, str, str]] = []
        m_expected: dict[str, tuple[str, str]] = {}
        for ti, (sort, raw_term) in enumerate(test_terms[:3]):
            if not isinstance(sort, str):
                continue
            t = norm_term(lang, raw_term)
            s_s = sort_to_tcalc(sort)
            t_s = term_to_tcalc(lang, t)
            ref_succs, _ = rc.successors(sort, t, internal="presentation")
            tgt = next(iter(ref_succs.values())) if ref_succs else t
            tgt_s = term_to_tcalc(lang, tgt)
            m_queries.append((f"dia_{ti}", s_s, t_s, f"(dia (is (point {s_s} {tgt_s})))"))
            m_queries.append((f"box_{ti}", s_s, t_s, f"(box (is (point {s_s} {tgt_s})))"))
            m_expected[f"dia_{ti}"] = (rc.modal_dia_point(sort, t, tgt, internal="presentation"), f"dia({t_s} -> {tgt_s})")
            m_expected[f"box_{ti}"] = (rc.modal_box_point(sort, t, tgt, internal="presentation"), f"box({t_s} -> {tgt_s})")
        if m_queries:
            got_m = run_modal_batch(mod_p, m_queries, work, stem, budget=budget)
            for qid, (ref_a, desc) in m_expected.items():
                rep.checks += 1
                ca = got_m.get(qid, "missing")
                if ref_a == "yes" and ca == "no":
                    record_diff(f"[modal] {desc}: RefCalc=yes, CeTTa=no", is_judg_related=b3_risk)
                elif ref_a == "no" and ca == "yes":
                    record_diff(f"[modal] {desc}: RefCalc=no, CeTTa=yes", is_judg_related=b3_risk)
                elif ref_a == "unknown" or ca in ("pending", "timeout"):
                    rep.unknowns += 1
                elif ca not in ("yes", "no"):
                    rep.wrongs.append(f"[modal] {desc}: unexpected {ca!r}")

    # 5. CALCULATOR-FREE MACHINERY LAWS (7: NO-UNDECIDED, 8: RULE-ORDER-INVARIANCE, 9: UNRELATED-RULE-INVARIANCE)
    #    PLUS BIG-TERM SIZE STRESS (bags/sets/vecs up to 57 elems, nested unary terms depth 50)
    if do_mono:
        from calculator.printer import _is_wrapped_in_tcalc, _coll_head
        big_probes: list[tuple[str, str, str]] = []  # (tag, sort_sexpr, term_sexpr)
        consts_by_sort: dict[str, list[str]] = {}
        for c in lang.ctors:
            if not c.params and not c.type_params and isinstance(c.result_sort, str):
                consts_by_sort.setdefault(c.result_sort, []).append(c.name)
        # 5a. Big collection terms (size 13 and size 57!)
        for c in lang.ctors:
            if c.is_coll_ctor and isinstance(c.coll_elem_sort, str) and isinstance(c.result_sort, str):
                cs = consts_by_sort.get(c.coll_elem_sort, [])
                if not cs:
                    continue
                k0 = f'("{cs[0]}")'
                k1 = f'("{cs[-1]}")'
                wrapped = _is_wrapped_in_tcalc(lang, c)
                chead = _coll_head(c.coll_kind)
                for sz in (13, 57):
                    elems = " ".join([k0] + [k1] * (sz - 1))
                    if wrapped:
                        tm_s = f'("{c.name}" (({chead} "{c.coll_elem_sort}") {elems}))'
                    else:
                        tm_s = f'("{c.name}" {elems})'
                    big_probes.append((f"big_{c.name}_{sz}", f'"{c.result_sort}"', tm_s))
                break  # 1 collection ctor x 2 big sizes per language keeps runtime crisp
        # 5b. Deep nested term (depth 50!)
        for c in lang.ctors:
            if len(c.params) == 1 and isinstance(c.params[0], PlainParam) and not c.type_params:
                if isinstance(c.result_sort, str) and c.params[0].sort == c.result_sort:
                    cs = consts_by_sort.get(c.result_sort, [])
                    if cs:
                        tm_s = f'("{cs[-1]}")'
                        for _ in range(50):
                            tm_s = f'("{c.name}" {tm_s})'
                        big_probes.append((f"deep_{c.name}_50", f'"{c.result_sort}"', tm_s))
                        break

        # Build reordered (reversed rewrites) and unrelated-rule-augmented .tcalc variants
        tc_lines = tc_or_err.splitlines()
        rw_lines = [l for l in tc_lines if l.startswith("(rewrite ")]
        non_rw_lines = [l for l in tc_lines if not l.startswith("(rewrite ")]
        tc_rev = "\n".join(non_rw_lines + list(reversed(rw_lines))) if len(rw_lines) >= 2 else None

        s0_name = lang.sorts[0] if lang.sorts else "S0"
        unrel_decls = [
            f'(result-sort "__UnrelK0" "{s0_name}")',
            f'(result-sort "__UnrelK1" "{s0_name}")',
        ]
        unrel_rws = [
            f'(rewrite "__UnrelD{k}" (at "{s0_name}" ("__UnrelK0") ~> ("__UnrelK1")))'
            for k in range(4)
        ]
        tc_unrel = "\n".join(non_rw_lines + unrel_decls + unrel_rws + rw_lines)

        # Combine up to 2 small plain-sort probes + all big probes (2-3 total)
        law_probes: list[tuple[str, str, str, bool]] = []  # (tag, s_sexpr, t_sexpr, is_big)
        for ti, (sort, raw_term) in enumerate(test_terms[:2]):
            if isinstance(sort, str):
                t = norm_term(lang, raw_term)
                law_probes.append((f"sm{ti}", sort_to_tcalc(sort), term_to_tcalc(lang, t), False))
        for tag, s_s, t_s in big_probes:
            law_probes.append((tag, s_s, t_s, True))

        law_prof = "budget=200000"
        for tag, s_s, t_s, is_big in law_probes:
            goal = f"(successors {s_s} {t_s})"
            # Baseline on big terms (small terms were already checked above, still re-check at 200k for exact apples-to-apples)
            rep.checks += 1
            b_succs, b_comp, b_err = parse_successors(run_tcalc(tc_or_err, goal, work, f"{stem}_m_{tag}_base", law_prof, timeout=25))
            if b_err:
                if "UNDECIDED_LAW_VIOLATION" in b_err:
                    rep.wrongs.append(f"[LAW:NO-UNDECIDED] {tag} base: {b_err}")
                else:
                    rep.wrongs.append(f"[machinery] {tag} base error: {b_err}")
                continue
            # Law 8: Rule-order invariance (reversed rewrites)
            if tc_rev is not None:
                rep.checks += 1
                r_succs, r_comp, r_err = parse_successors(run_tcalc(tc_rev, goal, work, f"{stem}_m_{tag}_rev", law_prof, timeout=25))
                if r_err:
                    if "UNDECIDED_LAW_VIOLATION" in r_err:
                        rep.wrongs.append(f"[LAW:NO-UNDECIDED] {tag} reversed-rules: {r_err}")
                    else:
                        rep.wrongs.append(f"[LAW:RULE-ORDER] {tag} reversed-rules error: {r_err}")
                elif b_comp and r_comp:
                    if not lang.equations and set(b_succs) != set(r_succs):
                        rep.wrongs.append(f"[LAW:RULE-ORDER] {tag}: base={len(b_succs)} succs vs reversed={len(r_succs)} succs")
                    elif lang.equations and len(b_succs) != len(r_succs):
                        rep.wrongs.append(f"[LAW:RULE-ORDER] {tag} (eq): base={len(b_succs)} succs vs reversed={len(r_succs)} succs")
            # Law 9: Unrelated-rule invariance (4 unreachable dummy prefix rewrites on S0)
            rep.checks += 1
            u_succs, u_comp, u_err = parse_successors(run_tcalc(tc_unrel, goal, work, f"{stem}_m_{tag}_unrel", law_prof, timeout=25))
            if u_err:
                if "UNDECIDED_LAW_VIOLATION" in u_err:
                    rep.wrongs.append(f"[LAW:NO-UNDECIDED] {tag} +unrelated-rules: {u_err}")
                else:
                    rep.wrongs.append(f"[LAW:UNRELATED-RULE] {tag} +unrelated-rules error: {u_err}")
            elif b_comp and u_comp:
                if not lang.equations and set(b_succs) != set(u_succs):
                    rep.wrongs.append(f"[LAW:UNRELATED-RULE] {tag}: base={len(b_succs)} succs vs +unrelated={len(u_succs)} succs")
                elif lang.equations and len(b_succs) != len(u_succs):
                    rep.wrongs.append(f"[LAW:UNRELATED-RULE] {tag} (eq): base={len(b_succs)} succs vs +unrelated={len(u_succs)} succs")

    return rep


# =============================================================================
# 18 HAND-CRAFTED REFERENCE-CALCULATOR SELF-TESTS
# =============================================================================

def run_selftests(work: Path | None = None) -> int:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_calc_selftest_") if work is None else None
    try:
        w = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work)
        w.mkdir(parents=True, exist_ok=True)
        return _run_selftests_in(w)
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def _run_selftests_in(work: Path) -> int:
    t0 = time.perf_counter()

    # 1. HashSet idempotent algebra + bare+flatten join-semilattice congruence
    l_set = LangSpec(
        name="Calc_SetAlgebra",
        sorts=("E", "Ans"),
        ctors=(
            CtorSpec("A", (), "E"),
            CtorSpec("B", (), "E"),
            CtorSpec("C", (), "E"),
            CtorSpec("D", (), "E"),
            CtorSpec("Pair", (PlainParam("x", "E"), PlainParam("y", "E")), "Ans"),
            CtorSpec("S", (CollParam("xs", "set", "E"),), "E", coll_mode="bare", flatten=True),
            CtorSpec("Run", (PlainParam("s", "E"),), "Ans"),
        ),
        rewrites=(
            RwSpec("FlipSet", (("r", CollSort("set", "E")),), (),
                   PCollLit("set", (PCon("A", ()), PCon("B", ())), "r"),
                   PCollLit("set", (PCon("C", ()),), "r")),
            RwSpec("TwoNoRest", (("x", "E"), ("y", "E")), (),
                   PCon("Run", (PCollLit("set", (PVar("x"), PVar("y"))),)),
                   PCon("Pair", (PVar("x"), PVar("y")))),
        ),
        congruences=(CongSpec("CgS", "S", 0, bare_coll_syntax=True),),
    )
    t_set = [
        ("E", Con("S", (CollTerm("set", "E", (Con("A", ()), Con("B", ()), Con("D", ()))),))),
        ("Ans", Con("Run", (Con("S", (CollTerm("set", "E", (Con("A", ()),)),)),))),
        ("Ans", Con("Run", (Con("S", (CollTerm("set", "E", (Con("A", ()), Con("B", ()))),)),))),
    ]

    # 2. Vec ordered prefix + bare+flatten+unit + head congruence
    l_vec = LangSpec(
        name="P2_VecAlgebra",
        sorts=("T",),
        ctors=(
            CtorSpec("U", (), "T"),
            CtorSpec("A", (), "T"),
            CtorSpec("B", (), "T"),
            CtorSpec("C", (), "T"),
            CtorSpec("V", (CollParam("xs", "vec", "T"),), "T", coll_mode="bare", flatten=True, unit="U"),
        ),
        rewrites=(
            RwSpec("StepAB", (("r", CollSort("vec", "T")),), (),
                   PCollLit("vec", (PCon("A", ()), PCon("B", ())), "r"),
                   PCollLit("vec", (PCon("C", ()),), "r")),
            RwSpec("StepC", (), (), PCon("C", ()), PCon("B", ())),
        ),
        congruences=(CongSpec("CgV", "V", 0, bare_coll_syntax=True),),
    )
    t_vec = [
        ("T", Con("V", (CollTerm("vec", "T", (Con("A", ()), Con("B", ()), Con("C", ()))),))),
        ("T", Con("V", (CollTerm("vec", "T", (Con("B", ()), Con("A", ()), Con("C", ()))),))),
        ("T", Con("V", (CollTerm("vec", "T", (Con("C", ()), Con("A", ()))),))),
    ]

    # 3. SortParams + Polymorphic ctors & rules (incl. poly collection!)
    l_poly = LangSpec(
        name="P2_SortParams",
        sorts=("T", "U", "Ans"),
        param_sorts=(("BoxP", 1),),
        ctors=(
            CtorSpec("A", (), "T"),
            CtorSpec("B", (), "U"),
            CtorSpec("Done", (), "Ans"),
            CtorSpec("MkP", (PlainParam("x", SortVar("X")),), SortApp("BoxP", (SortVar("X"),)), type_params=("X",)),
            CtorSpec("UnP", (PlainParam("b", SortApp("BoxP", (SortVar("X"),))),), SortVar("X"), type_params=("X",)),
            CtorSpec("ChkB", (CollParam("xs", "bag", SortVar("X")),), "Ans", type_params=("X",)),
        ),
        rewrites=(
            RwSpec("BetaP", (("x", SortVar("X")),), (),
                   PCon("UnP", (PCon("MkP", (PVar("x"),)),)), PVar("x"), type_params=("X",)),
            RwSpec("RunT", (("xs", CollSort("bag", "T")),), (),
                   PCon("ChkB", (PCollLit("bag", (PCon("A", ()),), "xs"),)), PCon("Done", ())),
        ),
    )
    t_poly = [
        ("T", Con("UnP", (Con("MkP", (Con("A", ()),), type_args=("T",)),), type_args=("T",))),
        ("U", Con("UnP", (Con("MkP", (Con("B", ()),), type_args=("U",)),), type_args=("U",))),
        ("Ans", Con("ChkB", (CollTerm("bag", "T", (Con("A", ()),)),), type_args=("T",))),
    ]

    # 4. forAll over HashBag & HashSet with Judgments + step premises!
    l_forall = LangSpec(
        name="P2_ForAll",
        sorts=("T", "Ans"),
        ctors=(
            CtorSpec("A", (), "T"),
            CtorSpec("B", (), "T"),
            CtorSpec("Ok", (), "T"),
            CtorSpec("Done", (), "Ans"),
            CtorSpec("ChkB", (CollParam("xs", "bag", "T"),), "Ans"),
            CtorSpec("ChkS", (CollParam("xs", "set", "T"),), "Ans"),
        ),
        judgments=(JudgDecl("good", ("T",)),),
        inferences=(InferSpec("GA", (), (), "good", (PCon("A", ()),)),),
        rewrites=(
            RwSpec("AOk", (), (), PCon("A", ()), PCon("Ok", ())),
            RwSpec("AllGoodB", (("xs", CollSort("bag", "T")),), (ForAllPrem("xs", "x", JudgPrem("good", (PVar("x"),))),),
                   PCon("ChkB", (PCollLit("bag", (), "xs"),)), PCon("Done", ())),
            RwSpec("AllStepS", (("xs", CollSort("set", "T")),), (ForAllPrem("xs", "x", StepPrem(PVar("x"), PCon("Ok", ()))),),
                   PCon("ChkS", (PCollLit("set", (), "xs"),)), PCon("Done", ())),
        ),
    )
    t_forall = [
        ("Ans", Con("ChkB", (CollTerm("bag", "T", (Con("A", ()), Con("A", ()))),))),
        ("Ans", Con("ChkB", (CollTerm("bag", "T", (Con("A", ()), Con("B", ()))),))),
        ("Ans", Con("ChkS", (CollTerm("set", "T", (Con("A", ()),)),))),
        ("Ans", Con("ChkS", (CollTerm("set", "T", (Con("A", ()), Con("B", ()))),))),
    ]

    # 5. Judgments with `fresh x:S with h in { b }` (HOAS STLC typing!)
    l_stlc = LangSpec(
        name="P2_STLC_FreshWith",
        sorts=("Exp", "Ty", "Ans"),
        ctors=(
            CtorSpec("Base", (), "Ty"),
            CtorSpec("Arr", (PlainParam("a", "Ty"), PlainParam("b", "Ty")), "Ty"),
            CtorSpec("C0", (), "Exp"),
            CtorSpec("Lam", (PlainParam("a", "Ty"), BinderParam("body", ("Exp",), "Exp")), "Exp"),
            CtorSpec("App", (PlainParam("f", "Exp"), PlainParam("v", "Exp")), "Exp"),
            CtorSpec("Check", (PlainParam("e", "Exp"),), "Ans"),
            CtorSpec("Valid", (), "Ans"),
        ),
        judgments=(JudgDecl("ty", ("Exp",), ("Ty",)),),
        inferences=(
            InferSpec("TyC", (), (), "ty", (PCon("C0", ()), PCon("Base", ()))),
            InferSpec("TyApp", (("f", "Exp"), ("v", "Exp"), ("a", "Ty"), ("b", "Ty")),
                      (JudgPrem("ty", (PVar("f"), PCon("Arr", (PVar("a"), PVar("b"))))), JudgPrem("ty", (PVar("v"), PVar("a")))),
                      "ty", (PCon("App", (PVar("f"), PVar("v"))), PVar("b"))),
            InferSpec("TyLam", (("body", ("Exp", "Exp")), ("a", "Ty"), ("b", "Ty")),
                      (FreshWithPrem("x", "Exp", (JudgPrem("ty", (PVar("x"), PVar("a"))),), (JudgPrem("ty", (PHoasApp("body", "x"), PVar("b"))),)),),
                      "ty", (PCon("Lam", (PVar("a"), PLam("x", PHoasApp("body", "x")))), PCon("Arr", (PVar("a"), PVar("b"))))),
        ),
        rewrites=(
            RwSpec("RunCheck", (("e", "Exp"), ("t", "Ty")), (JudgPrem("ty", (PVar("e"), PVar("t"))),),
                   PCon("Check", (PVar("e"),)), PCon("Valid", ())),
        ),
    )
    base_ty = Con("Base", ())
    arr_bb = Con("Arr", (base_ty, base_ty))
    id_exp = Con("Lam", (base_ty, Lam(BV(0))))
    k_exp = Con("Lam", (base_ty, Lam(Con("Lam", (base_ty, Lam(BV(1)))))))
    bad_exp = Con("App", (Con("C0", ()), Con("C0", ())))
    t_stlc = [
        ("Ans", Con("Check", (Con("App", (id_exp, Con("C0", ()))),))),
        ("Ans", Con("Check", (bad_exp,))),
    ]
    j_stlc = [
        ("ty", (Con("C0", ()), base_ty)),
        ("ty", (id_exp, arr_bb)),
        ("ty", (Con("App", (id_exp, Con("C0", ()))), base_ty)),
        ("ty", (k_exp, Con("Arr", (base_ty, arr_bb)))),
        ("ty", (bad_exp, base_ty)),  # negative: ill-typed!
    ]

    # 6. Literal Owners Law 1: 1 bare + 1 unmarked -> ONLY bare owns {...}!
    l_lo1 = LangSpec(
        name="P2_LO_BareVsUnmarked",
        sorts=("Item",),
        ctors=(
            CtorSpec("A", (), "Item"),
            CtorSpec("B", (), "Item"),
            CtorSpec("Owner", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="bare"),
            CtorSpec("Data", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="default"),
        ),
        rewrites=(
            RwSpec("Flip", (("r", CollSort("bag", "Item")),), (),
                   PCollLit("bag", (PCon("A", ()),), "r"), PCollLit("bag", (PCon("B", ()),), "r")),
        ),
    )
    t_lo1 = [
        ("Item", Con("Owner", (CollTerm("bag", "Item", (Con("A", ()),)),))),
        ("Item", Con("Data", (CollTerm("bag", "Item", (Con("A", ()),)),))),  # Must NOT react under Law 1!
    ]

    # 7. Literal Owners Law 1c: 2 unmarked ctors + bare rule -> AMBIGUOUS (must be refused!)
    l_lo2 = LangSpec(
        name="P2_LO_TwoUnmarked",
        sorts=("Item",),
        ctors=(
            CtorSpec("A", (), "Item"),
            CtorSpec("B", (), "Item"),
            CtorSpec("G1", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="default"),
            CtorSpec("G2", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="default"),
        ),
        rewrites=(
            RwSpec("Flip", (("r", CollSort("bag", "Item")),), (),
                   PCollLit("bag", (PCon("A", ()),), "r"), PCollLit("bag", (PCon("B", ()),), "r")),
        ),
    )
    t_lo2 = [("Item", Con("G1", (CollTerm("bag", "Item", (Con("A", ()),)),)))]

    # 8. Literal Owners Law 3: Base() has B0 + bare rule; Ext() adds bare B1 -> old rule MUST NOT apply to B1!
    l_lo3 = LangSpec(
        name="P2_LO_Extension",
        sorts=("Item",),
        ctors=(
            CtorSpec("A", (), "Item", owner_stage=0),
            CtorSpec("B", (), "Item", owner_stage=0),
            CtorSpec("B0", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="bare", owner_stage=0),
            CtorSpec("B1", (CollParam("xs", "bag", "Item"),), "Item", coll_mode="bare", owner_stage=1),
        ),
        rewrites=(
            RwSpec("Flip", (("r", CollSort("bag", "Item")),), (),
                   PCollLit("bag", (PCon("A", ()),), "r"), PCollLit("bag", (PCon("B", ()),), "r"), decl_stage=0),
        ),
        has_extension=True,
    )
    t_lo3 = [
        ("Item", Con("B0", (CollTerm("bag", "Item", (Con("A", ()),)),))),
        ("Item", Con("B1", (CollTerm("bag", "Item", (Con("A", ()),)),))),
    ]

    # 9. Bug #3 FIXED verification: outer judgment over HashBag (permuted query) -> MUST be 0 diffs!
    l_b3 = LangSpec(
        name="P2_Bug3_BagJudg",
        sorts=("T", "G"),
        ctors=(
            CtorSpec("A", (), "T"),
            CtorSpec("B", (), "T"),
            CtorSpec("Bag", (CollParam("xs", "bag", "T"),), "G"),
        ),
        judgments=(JudgDecl("good", ("G",)),),
        inferences=(InferSpec("GB", (), (), "good", (PCon("Bag", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)),)),),
    )
    j_b3 = [("good", (Con("Bag", (CollTerm("bag", "T", (Con("B", ()), Con("A", ()))),)),))]

    # 10. Bug #3b OPEN bucket test: rewrite premise building non-canonical HashBag/HashSet
    l_b3b = LangSpec(
        name="P2_Bug3b_CondBuilt",
        sorts=("T", "G", "Ans"),
        ctors=(
            CtorSpec("A", (), "T"),
            CtorSpec("B", (), "T"),
            CtorSpec("Done", (), "Ans"),
            CtorSpec("Bag", (CollParam("xs", "bag", "T"),), "G"),
            CtorSpec("ChkRev", (PlainParam("x", "T"),), "Ans"),
        ),
        judgments=(JudgDecl("good", ("G",)),),
        inferences=(InferSpec("GB", (), (), "good", (PCon("Bag", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)),)),),
        rewrites=(
            RwSpec("RRev", (("x", "T"),), (JudgPrem("good", (PCon("Bag", (PCollLit("bag", (PCon("B", ()), PVar("x"))),)),)),),
                   PCon("ChkRev", (PVar("x"),)), PCon("Done", ())),
        ),
    )
    t_b3b = [("Ans", Con("ChkRev", (Con("A", ()),)))]

    # 11. Functional judgment under internal=presentation vs internal=equational (output presentation vs syntactic query!)
    l_eqf = LangSpec(
        name="P2_EqFuncJudg",
        sorts=("S0",),
        ctors=(
            CtorSpec("A", (), "S0"),
            CtorSpec("B", (), "S0"),
            CtorSpec("C", (), "S0"),
            CtorSpec("D", (), "S0"),
            CtorSpec("GoOut", (), "S0"),
            CtorSpec("GoIn", (), "S0"),
            CtorSpec("Done", (), "S0"),
        ),
        judgments=(JudgDecl("f", ("S0",), ("S0",)),),
        inferences=(InferSpec("FA", (), (), "f", (PCon("A", ()), PCon("C", ()))),),
        equations=(
            EqSpec("EqAB", (), (), PCon("A", ()), PCon("B", ())),
            EqSpec("EqCD", (), (), PCon("C", ()), PCon("D", ())),
        ),
        rewrites=(
            RwSpec("UseOut", (), (JudgPrem("f", (PCon("A", ()), PCon("D", ()))),), PCon("GoOut", ()), PCon("Done", ())),
            RwSpec("UseIn", (), (JudgPrem("f", (PCon("B", ()), PCon("C", ()))),), PCon("GoIn", ()), PCon("Done", ())),
        ),
    )
    t_eqf = [("S0", Con("GoOut", ())), ("S0", Con("GoIn", ()))]
    j_eqf = [("f", (Con("A", ()), Con("C", ()))), ("f", (Con("A", ()), Con("D", ()))), ("f", (Con("B", ()), Con("C", ())))]

    # 12-14. Cross-sort / unmarked / left-literal owner checks
    l_own_same = LangSpec(
        name="Calc_Own_DataSame",
        sorts=("P", "D"),
        ctors=(
            CtorSpec("A", (), "P"), CtorSpec("B", (), "P"), CtorSpec("C", (), "P"),
            CtorSpec("Par", (CollParam("xs", "bag", "P"),), "P", coll_mode="bare"),
            CtorSpec("Store", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
        ),
        rewrites=(
            RwSpec("Comm", (("r", CollSort("bag", "P")),), (),
                   PCollLit("bag", (PCon("A", ()), PCon("B", ())), "r"),
                   PCollLit("bag", (PCon("C", ()),), "r")),
        ),
    )
    t_own_same = [
        ("P", Con("Par", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),))),
        ("D", Con("Store", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),))),
    ]
    l_own_unmarked = LangSpec(
        name="Calc_Own_Unmarked",
        sorts=("P", "D"),
        ctors=(
            CtorSpec("A", (), "P"), CtorSpec("B", (), "P"), CtorSpec("C", (), "P"),
            CtorSpec("Par", (CollParam("xs", "bag", "P"),), "P", coll_mode="default"),
            CtorSpec("Store", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
        ),
        rewrites=(
            RwSpec("Comm", (("r", CollSort("bag", "P")),), (),
                   PCollLit("bag", (PCon("A", ()), PCon("B", ())), "r"),
                   PCollLit("bag", (PCon("C", ()),), "r")),
        ),
    )
    t_own_unmarked = [("P", Con("Par", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)))]
    l_own_left = LangSpec(
        name="Calc_Own_LeftLit",
        sorts=("S", "D"),
        ctors=(
            CtorSpec("K", (), "S"), CtorSpec("N", (), "S"),
            CtorSpec("Bz", (CollParam("xs", "bag", "S"),), "S", coll_mode="bare"),
            CtorSpec("Box", (CollParam("xs", "bag", "S"),), "D", coll_mode="default"),
        ),
        rewrites=(
            RwSpec("R", (("r", CollSort("bag", "S")),), (),
                   PCollLit("bag", (PCon("K", ()), PCon("K", ())), "r"),
                   PCon("N", ())),
        ),
    )
    t_own_left = [
        ("S", Con("Bz", (CollTerm("bag", "S", (Con("K", ()), Con("K", ()))),))),
        ("D", Con("Box", (CollTerm("bag", "S", (Con("K", ()), Con("K", ()))),))),
    ]

    # 15. Fairness / starvation reproducer with conditional equation and judgment
    l_fair = LangSpec(
        name="Calc_FairnessCondEq",
        sorts=("T",),
        ctors=(
            CtorSpec("A", (), "T"), CtorSpec("B", (), "T"),
            CtorSpec("Go", (PlainParam("x", "T"),), "T"),
            CtorSpec("Ge", (PlainParam("x", "T"),), "T"),
            CtorSpec("Done", (), "T"), CtorSpec("Other", (), "T"),
        ),
        judgments=(JudgDecl("good", ("T",)),),
        inferences=(InferSpec("GB", (), (), "good", (PCon("A", ()),)),),
        equations=(
            EqSpec("E1", (("x", "T"),), (JudgPrem("good", (PVar("x"),)),), PCon("Ge", (PVar("x"),)), PCon("Done", ())),
        ),
        rewrites=(
            RwSpec("R1", (("x", "T"),), (JudgPrem("good", (PVar("x"),)),), PCon("Go", (PVar("x"),)), PCon("Done", ())),
            RwSpec("Ins", (), (), PCon("A", ()), PCon("B", ())),
        ),
    )
    t_fair = [("T", Con("Go", (Con("A", ()),))), ("T", Con("Ge", (Con("A", ()),))), ("T", Con("Done", ()))]

    # 16. Type-first Literal Owners: ChkD({A,B})->Store, ChkP({A,B})->Par, ChkRaw->raw, {A,B,...r}~>DoneD->Store, ~>DoneP->Par, ~>{C,...r}->Par+raw
    l_tf = LangSpec(
        name="Calc_Own_TypeFirst",
        sorts=("P", "D"),
        ctors=(
            CtorSpec("A", (), "P"), CtorSpec("B", (), "P"), CtorSpec("C", (), "P"),
            CtorSpec("DoneP", (), "P"), CtorSpec("DoneD", (), "D"),
            CtorSpec("Par", (CollParam("xs", "bag", "P"),), "P", coll_mode="bare"),
            CtorSpec("Store", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
            CtorSpec("ChkD", (PlainParam("d", "D"),), "D"),
            CtorSpec("ChkP", (PlainParam("p", "P"),), "P"),
            CtorSpec("ChkRaw", (CollParam("xs", "bag", "P"),), "P"),
        ),
        rewrites=(
            RwSpec("R_ChkD", (), (), PCon("ChkD", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)), PCon("DoneD", ())),
            RwSpec("R_ChkP", (), (), PCon("ChkP", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)), PCon("DoneP", ())),
            RwSpec("R_ChkR", (), (), PCon("ChkRaw", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)), PCon("DoneP", ())),
            RwSpec("R_LitD", (("r", CollSort("bag", "P")),), (),
                   PCollLit("bag", (PCon("A", ()), PCon("B", ())), "r"), PCon("DoneD", ())),
            RwSpec("R_LitP", (("r", CollSort("bag", "P")),), (),
                   PCollLit("bag", (PCon("A", ()), PCon("B", ())), "r"), PCon("DoneP", ())),
            RwSpec("R_Both", (("r", CollSort("bag", "P")),), (),
                   PCollLit("bag", (PCon("A", ()), PCon("B", ())), "r"), PCollLit("bag", (PCon("C", ()),), "r")),
        ),
    )
    t_tf = [
        ("D", Con("ChkD", (Con("Store", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)),))),
        ("P", Con("ChkP", (Con("Par", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)),))),
        ("P", Con("ChkRaw", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),))),
        ("D", Con("Store", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),))),
        ("P", Con("Par", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),))),
    ]

    # 17. Bare Store2 on D wins over unmarked Store on D
    l_bare2 = LangSpec(
        name="Calc_Own_BareStore2",
        sorts=("P", "D"),
        ctors=(
            CtorSpec("A", (), "P"), CtorSpec("B", (), "P"), CtorSpec("DoneD", (), "D"),
            CtorSpec("Par", (CollParam("xs", "bag", "P"),), "P", coll_mode="bare"),
            CtorSpec("Store", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
            CtorSpec("Store2", (CollParam("xs", "bag", "P"),), "D", coll_mode="bare"),
            CtorSpec("ChkD", (PlainParam("d", "D"),), "D"),
        ),
        rewrites=(
            RwSpec("R_ChkD", (), (), PCon("ChkD", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)), PCon("DoneD", ())),
        ),
    )
    t_bare2 = [
        ("D", Con("ChkD", (Con("Store", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)),))),
        ("D", Con("ChkD", (Con("Store2", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)),))),
    ]

    # 18. Two unmarked Store & Store2 on D -> ChkD({A,B}) must be refused naming Store & Store2
    l_ambig2 = LangSpec(
        name="Calc_Own_AmbigStore2",
        sorts=("P", "D"),
        ctors=(
            CtorSpec("A", (), "P"), CtorSpec("B", (), "P"), CtorSpec("DoneD", (), "D"),
            CtorSpec("Par", (CollParam("xs", "bag", "P"),), "P", coll_mode="bare"),
            CtorSpec("Store", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
            CtorSpec("Store2", (CollParam("xs", "bag", "P"),), "D", coll_mode="default"),
            CtorSpec("ChkD", (PlainParam("d", "D"),), "D"),
        ),
        rewrites=(
            RwSpec("R_ChkD", (), (), PCon("ChkD", (PCollLit("bag", (PCon("A", ()), PCon("B", ()))),)), PCon("DoneD", ())),
        ),
    )
    t_ambig2 = [("D", Con("ChkD", (Con("Store", (CollTerm("bag", "P", (Con("A", ()), Con("B", ()))),)),)))]

    suites = [
        (l_set, t_set, ()),
        (l_vec, t_vec, ()),
        (l_poly, t_poly, ()),
        (l_forall, t_forall, ()),
        (l_stlc, t_stlc, j_stlc),
        (l_lo1, t_lo1, ()),
        (l_lo2, t_lo2, ()),
        (l_lo3, t_lo3, ()),
        (l_b3, [], j_b3),
        (l_b3b, t_b3b, ()),
        (l_eqf, t_eqf, j_eqf),
        (l_own_same, t_own_same, ()),
        (l_own_unmarked, t_own_unmarked, ()),
        (l_own_left, t_own_left, ()),
        (l_fair, t_fair, ()),
        (l_tf, t_tf, ()),
        (l_bare2, t_bare2, ()),
        (l_ambig2, t_ambig2, ()),
    ]
    tot_c = tot_u = tot_w = tot_m = tot_lo = tot_b3 = 0
    for lang, terms, jq in suites:
        rep = compare_language(lang, terms, work, f"st_{lang.name}", judg_queries=jq)
        tot_c += rep.checks; tot_u += rep.unknowns; tot_w += len(rep.wrongs)
        tot_m += len(rep.missed); tot_lo += len(rep.literal_owners_diffs); tot_b3 += len(rep.bug3_judg_diffs)
        print(
            f"  {rep.lang_name:22s}: checks={rep.checks:3d}, unk={rep.unknowns:2d}, "
            f"WRONG={len(rep.wrongs):2d}, MISSED={len(rep.missed):2d}, lit_owners={len(rep.literal_owners_diffs):2d}"
        )
        for w in rep.wrongs:
            print(f"    [WRONG] {w}")
        for m in rep.missed[:2]:
            print(f"    [MISSED] {m}")
    print(f"CALCULATOR SELF-TEST ({time.perf_counter()-t0:.1f}s): checks={tot_c}, unk={tot_u}, WRONG={tot_w}, MISSED={tot_m}, lit_owners={tot_lo}, judg={tot_b3}")
    return 1 if (tot_w or tot_m or tot_lo or tot_b3) else 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Run the 18 reference-calculator self-tests.")
    ap.add_argument("--cetta", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("--work", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    args = ap.parse_args()
    if args.cetta is not None:
        set_cetta(args.cetta)
    return run_selftests(work=args.work)


if __name__ == "__main__":
    raise SystemExit(main())
