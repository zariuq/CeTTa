#!/usr/bin/env python3
"""Under-a-minute fixed-seed regression gate for the independent GSLT reference calculator.

Runs five focused slices against CeTTa using zero shared compiler or semantic code:
  1. shrunk_fixtures   : all 12 minimal shrunk .module reproducers under
                         tests/tcalc/calculator/fixtures/ (fairness/starvation,
                         declaration-scoped literal owners, premature undecided
                         big-bag rewrites, binders, bag/set judgments, inductives
                         with sort parameters, bare/wrapped witnesses, polymorphic
                         collections).
  2. random_languages  : 10 fixed-seed random languages checked against the
                         independent reference calculator plus all 9 calculator-free
                         laws (including 13/57-element collections, depth-50 nesting,
                         NO-UNDECIDED, rule-order invariance, unrelated-rule
                         invariance, and MISSED@200k).
  3. random_layers     : 4 fixed-seed extended-layer languages (1 indexed inductive,
                         1 theory join, 1 exports/replacements, 1 combined stack).
  4. random_maps       : 14 fixed-seed random theory maps (28 approvals, one from
                         each of the 14 families including adversarial traps,
                         carried modals, and growth survival) plus 5 event-map
                         cases (unary, binary swap, binder, multi-reading bare
                         collection, conditional) checking explicit target-rule
                         selection, proof transport, mergers, unarrowed swaps,
                         and composition.
  5. random_families   : 2 fixed-seed Ind(GSLT) families (1 chain + 1 fork/join
                         covering fixed/open search with 2 unseen future extensions,
                         forged receipts, cofinality, strong bisimulation, and maps).

Usage:
  python3 tests/tcalc/check_calculator.py [cetta-binary] [work-dir] [--jobs N]

Long developer sweeps live directly in tests/tcalc/calculator/ (see
tests/tcalc/calculator/__init__.py for commands).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import shutil
import sys
import tempfile
import time

TESTS_TCALC = Path(__file__).resolve().parent
if str(TESTS_TCALC) not in sys.path:
    sys.path.insert(0, str(TESTS_TCALC))

from calculator import compare
from calculator.random_families import run_families_fuzz
from calculator.random_languages import run_fuzz_languages
from calculator.random_layers import run_layers_fuzz
from calculator.random_maps import eval_map_case, gen_random_map_case, run_event_maps_fuzz

FIXTURES = TESTS_TCALC / "calculator" / "fixtures"

MAP_FAMILIES = (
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
)


def _run_metta_tagged(cmds: list[str], work: Path, stem: str, timeout: int = 90) -> dict[str, str]:
    drv = work / f"{stem}.metta"
    drv.write_text("\n".join(cmds) + "\n")
    proc = compare.run_limited([str(compare.get_cetta()), str(drv)], timeout)
    if proc.returncode != 0:
        raise RuntimeError(f"cetta exited {proc.returncode} on {stem}: {(proc.stderr or proc.stdout)[:240]}")
    out: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "') and s.endswith(")"):
            q2 = s.index('"', 6)
            out[s[6:q2]] = s[q2 + 2 : -1].strip()
    return out


def _compile_fixture(name: str, work: Path, theory: str = "") -> tuple[bool, Path, str]:
    mp = FIXTURES / name
    if not mp.exists():
        return False, mp, f"missing fixture {name}"
    stem = mp.stem + (f"_{theory}" if theory else "")
    tc_p = work / f"{stem}.tcalc"
    drv_p = work / f"{stem}.compile.metta"
    drv_p.write_text(
        f'!(import! &self {json.dumps(str(compare.LIB_TRANSFORM))})\n'
        f'!(let $c (gslt:compile-inferences {json.dumps(str(mp))} {json.dumps(theory)} LNil)\n'
        f'  (case $c (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(tc_p))} $t) (println! (OK $r $f))))\n'
        f'            ($e (println! (ERR $e))))))\n'
    )
    proc = compare.run_limited([str(compare.get_cetta()), str(drv_p)], 60)
    if proc.returncode != 0 or "(OK " not in proc.stdout or not tc_p.exists():
        return False, mp, (proc.stdout + proc.stderr).strip()[:240]
    return True, mp, tc_p.read_text()


def run_shrunk_fixtures(work: Path, jobs: int = 4) -> tuple[int, list[str]]:
    fw = work / "fixtures"
    fw.mkdir(parents=True, exist_ok=True)

    def fx_1() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("fairness_path_starvation.module", fw)
        c += 1
        if not ok:
            return c, [f"fairness_path_starvation compile failed: {tc}"]
        st, w = compare.parse_proof_status_work(
            compare.run_tcalc(tc, '(prove "S0" ("K0_0") ~>* ("C0" ("K0_0") ("K0_1")))', fw, "f1", "budget=200000")
        )
        c += 1
        if st != "proved":
            f.append(f"fairness_path_starvation expected proved, got {st} (work={w})")
        return c, f

    def fx_2() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("fairness_empty_judgment_starvation.module", fw)
        c += 1
        if not ok:
            return c, [f"fairness_empty_judgment_starvation compile failed: {tc}"]
        st, w = compare.parse_proof_status_work(
            compare.run_tcalc(tc, '(prove "S0" ("K0_0") = ("C0" ("K0_0") ("K0_1")))', fw, "f2", "budget=200000")
        )
        c += 1
        if st != "proved":
            f.append(f"fairness_empty_judgment_starvation expected proved, got {st} (work={w})")
        return c, f

    def fx_3() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("fairness_step_and_successors_starvation.module", fw)
        c += 1
        if not ok:
            return c, [f"fairness_step_and_successors_starvation compile failed: {tc}"]
        st, w = compare.parse_proof_status_work(
            compare.run_tcalc(tc, '(prove "S0" ("U0" ("C0" ("K0_0") ("K0_1"))) ~> ("K0_0"))', fw, "f3p", "budget=200000")
        )
        c += 1
        if st != "proved":
            f.append(f"fairness_step_and_successors_starvation prove expected proved, got {st} (work={w})")
        succs, _, err = compare.parse_successors(
            compare.run_tcalc(tc, '(successors "S0" ("U0" ("C0" ("K0_0") ("K0_1"))))', fw, "f3s", "budget=200000")
        )
        c += 1
        if err is not None or '("K0_0")' not in succs:
            f.append(f"fairness_step_and_successors_starvation successors missing K0_0: err={err} succs={succs}")
        return c, f

    def fx_4() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("declaration_scoped_extension_owners.module", fw)
        c += 1
        if not ok:
            return c, [f"declaration_scoped_extension_owners compile failed: {tc}"]
        s0, c0, e0 = compare.parse_successors(
            compare.run_tcalc(tc, '(successors "S0" ("C0" ("K0_1")))', fw, "f4_c0", "budget=30000")
        )
        s1, c1, e1 = compare.parse_successors(
            compare.run_tcalc(tc, '(successors "S0" ("C1" ("K0_1")))', fw, "f4_c1", "budget=30000")
        )
        c += 2
        if e0 is not None or not c0 or len(s0) != 1:
            f.append(f"declaration_scoped_extension_owners C0 expected 1 succ, got c={c0} e={e0} s={s0}")
        if e1 is not None or not c1 or len(s1) != 0:
            f.append(f"declaration_scoped_extension_owners C1 stole Base rule: c={c1} e={e1} s={s1}")
        return c, f

    def fx_5() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("premature_undecided_bag_rewrite.module", fw)
        c += 1
        if not ok:
            return c, [f"premature_undecided_bag_rewrite compile failed: {tc}"]
        for sz in (3, 13):
            elems = " ".join(['("K1_0")'] + ['("K1_1")'] * (sz - 1))
            goal = f'(successors "S0" ("C0" ((HashBag "S1") {elems})))'
            succs, comp, err = compare.parse_successors(compare.run_tcalc(tc, goal, fw, f"f5_{sz}", "budget=200000"))
            c += 1
            if err is not None or not comp or len(succs) != 1:
                f.append(f"premature_undecided_bag_rewrite size={sz}: err={err} comp={comp} succs={len(succs)}")
        return c, f

    def fx_6() -> tuple[int, list[str]]:
        c, f = 0, []
        mp6 = json.dumps(str(FIXTURES / "multi_anon_binder_order.module"))
        got6 = _run_metta_tagged([
            f'!(import! &self {json.dumps(str(compare.LIB_MODAL))})',
            '(= (id:m) (interpret (sorts) (operators) (judgments)))',
            f'!(RES "n2m" (gslt:check-transform-map-in steps ({mp6} "Named") ({mp6} "NamelessMulti") LNil (id:m) ""))',
            f'!(RES "m2c" (gslt:check-transform-map-in steps ({mp6} "NamelessMulti") ({mp6} "NamelessCurried") LNil (id:m) ""))',
            f'!(RES "c2n" (gslt:check-transform-map-in steps ({mp6} "NamelessCurried") ({mp6} "Named") LNil (id:m) ""))',
        ], fw, "f6_maps")
        for k in ("n2m", "m2c", "c2n"):
            c += 1
            if not got6.get(k, "").startswith("(TheoryMapWitnesses "):
                f.append(f"multi_anon_binder_order {k} refused: {got6.get(k, '')[:120]}")
        return c, f

    def fx_7() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("flat_to_wrapped_collection_transport.module", fw, "ExplicitAddUnmarked")
        c += 1
        if not ok:
            return c, [f"flat_to_wrapped_collection_transport compile failed: {tc}"]
        succs, comp, err = compare.parse_successors(
            compare.run_tcalc(tc, '(successors "Item" ("Group" ("A")))', fw, "f7", "budget=30000")
        )
        c += 1
        if err is not None or not comp or '("B")' not in succs:
            f.append(f"flat_to_wrapped_collection_transport expected B: err={err} comp={comp} succs={succs}")
        return c, f

    def fx_8() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("bag_set_judgment_normalization.module", fw)
        c += 1
        if not ok:
            return c, [f"bag_set_judgment_normalization compile failed: {tc}"]
        sb, _ = compare.parse_query_status(
            compare.run_tcalc(tc, '(query goodBag ("Bag" ("B") ("A")))', fw, "f8b", "budget=30000"), "goodBag"
        )
        ss, _ = compare.parse_query_status(
            compare.run_tcalc(tc, '(query goodSet ("Set" ("A")))', fw, "f8s", "budget=30000"), "goodSet"
        )
        c += 1
        if sb != "answered" or ss != "answered":
            f.append(f"bag_set_judgment_normalization expected answered/answered, got {sb}/{ss}")
        return c, f

    def fx_9() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("cond_built_bag_judgment.module", fw)
        c += 1
        if not ok:
            return c, [f"cond_built_bag_judgment compile failed: {tc}"]
        for op in ("ChkBagRev", "ChkBagOrd", "ChkSetDup", "ChkSetOne"):
            succs, comp, err = compare.parse_successors(
                compare.run_tcalc(tc, f'(successors "Ans" ("{op}" ("A")))', fw, f"f9_{op}", "budget=30000")
            )
            c += 1
            if err is not None or not comp or '("Done")' not in succs:
                f.append(f"cond_built_bag_judgment {op}: err={err} comp={comp} succs={succs}")
        return c, f

    def fx_10() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("inductives_with_sort_params.module", fw)
        c += 1
        if not ok:
            return c, [f"inductives_with_sort_params compile failed: {tc}"]
        nat = '"Nat_"' if '(telescope "Nat_"' in tc else '"Nat"'
        s_p, c_p, e_p = compare.parse_successors(
            compare.run_tcalc(tc, f'(successors {nat} ("Pred" ("Succ" ("Zero"))))', fw, "f10p", "budget=30000")
        )
        s_b, c_b, e_b = compare.parse_successors(
            compare.run_tcalc(tc, f'(successors {nat} ("UnP" {nat} ("MkP" {nat} ("Zero"))))', fw, "f10b", "budget=30000")
        )
        c += 2
        if e_p is not None or not c_p or '("Zero")' not in s_p:
            f.append(f"inductives_with_sort_params Pred: err={e_p} comp={c_p} succs={s_p}")
        if e_b is not None or not c_b or '("Zero")' not in s_b:
            f.append(f"inductives_with_sort_params BetaP: err={e_b} comp={c_b} succs={s_b}")
        return c, f

    def fx_11() -> tuple[int, list[str]]:
        c, f = 0, []
        mp11 = json.dumps(str(FIXTURES / "bare_to_wrapped_rule_witness.module"))
        got11 = _run_metta_tagged([
            f'!(import! &self {json.dumps(str(compare.LIB_MODAL))})',
            '(= (id:m) (interpret (sorts) (operators) (judgments)))',
            f'!(RES "b2t" (gslt:check-transform-map-in steps ({mp11} "Bare") ({mp11} "HandTwo_Wrap") LNil (id:m) ""))',
            f'!(RES "t2b" (gslt:check-transform-map-in steps ({mp11} "HandTwo_Wrap") ({mp11} "Bare") LNil (id:m) ""))',
            f'!(RES "b2r" (gslt:check-transform-map-in steps ({mp11} "Bare") ({mp11} "HandOnlyRaw") LNil (id:m) ""))',
            f'!(RES "b2g" (gslt:check-transform-map-in steps ({mp11} "Bare") ({mp11} "HandOnlyGroup") LNil (id:m) ""))',
        ], fw, "f11_maps")
        c += 4
        if not got11.get("b2t", "").startswith("(TheoryMapWitnesses "):
            f.append(f"bare_to_wrapped b2t refused: {got11.get('b2t', '')[:120]}")
        if not got11.get("t2b", "").startswith("(TheoryMapWitnesses "):
            f.append(f"bare_to_wrapped t2b refused: {got11.get('t2b', '')[:120]}")
        if got11.get("b2r", "").startswith("(TheoryMapWitnesses "):
            f.append(f"bare_to_wrapped b2r falsely approved: {got11.get('b2r', '')[:120]}")
        if got11.get("b2g", "").startswith("(TheoryMapWitnesses "):
            f.append(f"bare_to_wrapped b2g falsely approved: {got11.get('b2g', '')[:120]}")
        return c, f

    def fx_12() -> tuple[int, list[str]]:
        c, f = 0, []
        ok, _, tc = _compile_fixture("poly_collection_sort_param.module", fw)
        c += 1
        if not ok:
            return c, [f"poly_collection_sort_param compile failed: {tc}"]
        succs, comp, err = compare.parse_successors(
            compare.run_tcalc(tc, '(successors "Ans" ("ChkB" ("T") ((HashBag "T") ("A"))))', fw, "f12", "budget=30000")
        )
        c += 1
        if err is not None or not comp or '("Done")' not in succs:
            f.append(f"poly_collection_sort_param expected Done: err={err} comp={comp} succs={succs}")
        return c, f

    fns = (fx_1, fx_2, fx_3, fx_4, fx_5, fx_6, fx_7, fx_8, fx_9, fx_10, fx_11, fx_12)
    checks = 0
    fails: list[str] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for c, f in pool.map(lambda fn: fn(), fns):
            checks += c
            fails.extend(f)
    shutil.rmtree(fw, ignore_errors=True)
    return checks, fails


def run_sampled_maps(work: Path, seed: int, jobs: int) -> tuple[int, dict[str, int], list[str]]:
    mw = work / "maps_sample"
    mw.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    cases = [gen_random_map_case(rng, i, family=fam) for i, fam in enumerate(MAP_FAMILIES)]

    def worker(item):
        i, c = item
        sw = mw / c.case_id
        sw.mkdir(parents=True, exist_ok=True)
        r = eval_map_case(c, sw, rng_seed=seed * 100 + i)
        shutil.rmtree(sw, ignore_errors=True)
        return r

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(worker, enumerate(cases)))

    fails: list[str] = []
    for r in results:
        if r.steps_status.startswith("ERR:"):
            fails.append(f"{r.case.case_id}: {r.steps_status}")
        fails.extend(r.false_approvals)
        fails.extend(r.carried_mismatches)
        fails.extend(r.growth_broken)
        for tag, reason in r.held_backs:
            fails.append(f"HELD_BACK {tag}: {reason}")

    stats = {
        "maps": len(cases),
        "approvals": 2 * len(cases),
        "judge_checks": sum(r.judge_checks for r in results),
        "carried_checks": sum(r.carried_checks for r in results),
        "growth_checks": sum(r.growth_checks for r in results),
    }
    shutil.rmtree(mw, ignore_errors=True)
    return (0 if not fails else 1), stats, fails


def main() -> int:
    ap = argparse.ArgumentParser(description="Under-a-minute fixed-seed regression gate for the reference calculator.")
    ap.add_argument("cetta", nargs="?", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("work", nargs="?", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    ap.add_argument("--jobs", type=int, default=6, help="Maximum concurrent engine processes")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")

    if args.cetta is not None:
        compare.set_cetta(args.cetta)

    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_check_calc_") if args.work is None else None
    t0 = time.perf_counter()
    try:
        compare.set_jobs(args.jobs)
        work = Path(tmp_ctx.name) if tmp_ctx is not None else args.work
        work.mkdir(parents=True, exist_ok=True)
        all_fails: list[str] = []

        # All slices acquire a shared slot when invoking the engine.
        fam_jobs = min(2, max(1, args.jobs // 3))
        ev_jobs = min(5, max(1, args.jobs // 2))
        fast_jobs = max(1, args.jobs - fam_jobs)

        def run_fam_slice():
            ts = time.perf_counter()
            rc_fam, fam_st = run_families_fuzz(
                chains=1, forks=1, seed=2036, jobs=fam_jobs, work_root=work, quiet=True
            )
            return rc_fam, fam_st, time.perf_counter() - ts

        def run_ev_slice():
            ts = time.perf_counter()
            rc_ev, ev_st, ev_fails = run_event_maps_fuzz(
                count=5, seed=2030, jobs=ev_jobs, work_root=work, quiet=True
            )
            return rc_ev, ev_st, ev_fails, time.perf_counter() - ts

        with ThreadPoolExecutor(max_workers=2) as bg_pool:
            fam_fut = bg_pool.submit(run_fam_slice)
            ev_fut = bg_pool.submit(run_ev_slice)

            t_s = time.perf_counter()
            f_chks, f_fails = run_shrunk_fixtures(work, jobs=fast_jobs)
            dt_f = time.perf_counter() - t_s
            all_fails.extend(f_fails)

            t_s = time.perf_counter()
            rc_l, l_st = run_fuzz_languages(
                n_langs=10, seed=2030, jobs=fast_jobs, modal_every=3, work_root=work, quiet=True
            )
            dt_l = time.perf_counter() - t_s
            if rc_l != 0:
                all_fails.append(
                    f"random_languages failed: wrong={l_st['wrong']} missed={l_st['missed']} lit_owners={l_st['lit_owners']} judg={l_st['judg']}"
                )

            t_s = time.perf_counter()
            rc_y, y_st = run_layers_fuzz(
                ind=1, join=1, er=1, comb=1, seed=2030, jobs=fast_jobs, work_root=work, quiet=True
            )
            dt_y = time.perf_counter() - t_s
            if rc_y != 0:
                all_fails.append(
                    f"random_layers failed: wrong={y_st['wrong']} missed={y_st['missed']} lit_owners={y_st['lit_owners']}"
                )

            t_s = time.perf_counter()
            rc_m, m_st, m_fails = run_sampled_maps(work, seed=2030, jobs=fast_jobs)
            dt_m = time.perf_counter() - t_s
            all_fails.extend(m_fails)

            rc_ev, ev_st, ev_fails, dt_ev = ev_fut.result()
            all_fails.extend(ev_fails)

            rc_fam, fam_st, dt_fam = fam_fut.result()
            if rc_fam != 0:
                all_fails.append(
                    f"random_families failed: err={fam_st['errors']} wrong={fam_st['wrongs']} "
                    f"false_app={fam_st['false_approvals']} held_back={fam_st['held_back']} "
                    f"cofinal={fam_st['cofinal_diffs']} open_viol={fam_st['open_violations']} forged={fam_st['forged_accepted']}"
                )

        tot_dt = time.perf_counter() - t0
        tot_checks = (
            f_chks + l_st["checks"] + y_st["checks"]
            + m_st["judge_checks"] + m_st["carried_checks"] + m_st["growth_checks"]
            + ev_st["checks"] + fam_st["checks"]
        )
        print(f"GSLT reference calculator check ({tot_dt:.1f}s):")
        print(f"  shrunk_fixtures   : 12 fixtures, checks={f_chks:4d}, fail={len(f_fails)} ({dt_f:.1f}s)")
        print(f"  random_languages  : {l_st['clean']:2d}/{l_st['langs']:2d} clean, checks={l_st['checks']:4d}, fail={l_st['wrong']+l_st['missed']+l_st['lit_owners']+l_st['judg']} ({dt_l:.1f}s)")
        print(f"  random_layers     :  {y_st['langs']:1d} langs, checks={y_st['checks']:4d}, fail={y_st['wrong']+y_st['missed']+y_st['lit_owners']} ({dt_y:.1f}s)")
        print(f"  random_maps       : {m_st['maps']:2d} maps ({m_st['approvals']} approvals), judge={m_st['judge_checks']:3d}, modal={m_st['carried_checks']:2d}, grow={m_st['growth_checks']:2d}, fail={len(m_fails)} ({dt_m:.1f}s)")
        print(f"  event_maps        :  {ev_st['cases']:1d} cases, checks={ev_st['checks']:3d}, fail={ev_st['failures']} ({dt_ev:.1f}s)")
        print(f"  random_families   :  {fam_st['chains']} chains + {fam_st['forks']} forks, checks={fam_st['checks']:3d}, fail={0 if rc_fam == 0 else 1} ({dt_fam:.1f}s)")
        print(f"  Total: checks={tot_checks}, failures={len(all_fails)}")

        if all_fails:
            print(f"\nFAILED ({len(all_fails)} issue(s)):")
            for msg in all_fails[:12]:
                print(f"  - {msg}")
            return 1
        print("All reference-calculator checks passed.")
        return 0
    finally:
        compare.set_jobs(None)
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
