#!/usr/bin/env python3
"""Verify the length-indexed branching Itinerary family, proofs, and controls."""

from __future__ import annotations

import argparse
from pathlib import Path
import resource
import time

from transport_support import ROOT, S, check, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/math/itinerary.metta"
DISALLOWED_FORMS = frozenset({"add-atom", "remove-atom", "add-reduct"})


def example_parts() -> tuple[str, str]:
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains_symbol(expr, names: set[str]) -> str | None:
    if isinstance(expr, S):
        return expr.text if expr.text in names else None
    if isinstance(expr, tuple):
        for part in expr:
            hit = contains_symbol(part, names)
            if hit is not None:
                return hit
    return None


def contains_head(expr, target: str) -> bool:
    if isinstance(expr, tuple) and expr:
        if expr[0] == S(target):
            return True
        return any(contains_head(part, target) for part in expr)
    return False


def replace_symbol(expr, old: str, new: str):
    if isinstance(expr, S):
        return S(new) if expr.text == old else expr
    if isinstance(expr, tuple):
        return tuple(replace_symbol(part, old, new) for part in expr)
    return expr


def peel_binders(expr, head: str):
    binders, cur = [], expr
    while isinstance(cur, tuple) and len(cur) == 4 and cur[0] == S(head) and isinstance(cur[1], S):
        binders.append((cur[1].text, cur[2]))
        cur = cur[3]
    return binders, cur


def verify_surface_contract() -> None:
    header_text, summary_text = example_parts()
    forms = parse_sexprs(header_text + "\n" + summary_text, source=str(EXAMPLE))
    for form in forms:
        hit = contains_symbol(form, set(DISALLOWED_FORMS))
        check(hit is None, f"disallowed form {hit!r} in {EXAMPLE}")

    decls = {
        f[1].text: f[2]
        for f in forms
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S(":") and isinstance(f[1], S)
    }
    expected_decls = {"Side", "Itinerary", "add", "steps", "cost", "steady", "contingent"}
    check(set(decls) == expected_decls, f"unexpected declarations: {sorted(decls)}")

    expected_itinerary, = parse_sexprs(
        "(Inductive 2 (Pi W (Sort 0) (Pi C (Sort 0) (Pi n Nat (Sort 0)))) "
        "(Constructors "
        "(arrive (Pi W (Sort 0) (Pi C (Sort 0) (Itinerary W C zero)))) "
        "(leg (Pi W (Sort 0) (Pi C (Sort 0) "
        "(Pi n Nat (Pi w W (Pi rest (Itinerary W C n) (Itinerary W C (succ n)))))))) "
        "(branch (Pi W (Sort 0) (Pi C (Sort 0) "
        "(Pi n Nat (Pi w W (Pi next (Pi c C (Itinerary W C n)) (Itinerary W C (succ n))))))))))"
    )
    check(decls["Itinerary"] == expected_itinerary,
          f"Itinerary declaration mismatch: {decls['Itinerary']!r}")

    # Confirm both actual witnesses share the exact same type & length index succ (succ zero),
    # contingent uses branch with a function-valued child, and steps/cost genuinely induct on Itinerary.
    idx2 = (S("Itinerary"), S("Nat"), S("Side"), (S("succ"), (S("succ"), S("zero"))))
    check(decls["steps"][0] == S("Definition") and contains_head(decls["steps"][2], "IndG")
          and contains_symbol(decls["steps"][2], {"pol"}) == "pol",
          f"steps must be a Definition inducting over Itinerary with policy pol: {decls['steps']!r}")
    check(decls["cost"][0] == S("Definition") and contains_head(decls["cost"][2], "IndG")
          and contains_symbol(decls["cost"][2], {"add"}) == "add",
          f"cost must be a Definition inducting over Itinerary with add: {decls['cost']!r}")
    check(decls["steady"][0] == S("Definition") and decls["steady"][1] == idx2,
          f"steady must be a Definition at index 2: {decls['steady']!r}")
    check(decls["contingent"][0] == S("Definition") and decls["contingent"][1] == idx2,
          f"contingent must be a Definition at index 2: {decls['contingent']!r}")
    check(contains_head(decls["contingent"][2], "branch") and contains_head(decls["contingent"][2], "fn"),
          "contingent must use branch with a function-valued child")

    wanted_binds = {
        "&law-branch-dfold", "&thm-steps", "&law-sunny-agree", "&thm-witness-neq",
        "&false-rainy-agree", "&bad-branch-index", "&bad-elim-index",
    }
    bindings = {}
    for f in forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("bind!") and isinstance(f[1], S):
            name = f[1].text
            if name in wanted_binds:
                check(isinstance(f[2], tuple) and len(f[2]) == 2 and f[2][0] == S("quote"),
                      f"{name} must be quoted")
                pair = f[2][1]
                check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Has"),
                      f"{name} must bind (Has term type)")
                check(name not in bindings, f"duplicate binding {name}")
                bindings[name] = pair
    check(set(bindings) == wanted_binds, f"missing bindings: {sorted(wanted_binds - set(bindings))}")

    # 1. &law-branch-dfold: dependent fold step on open function-valued child nxt.
    _, df_t, df_ty = bindings["&law-branch-dfold"]
    df_bs, df_body = peel_binders(df_t, "fn")
    dfy_bs, df_id = peel_binders(df_ty, "Pi")
    check(df_bs == dfy_bs and [b[0] for b in df_bs] == ["W", "C", "P", "step", "base", "pol", "n", "w", "nxt"],
          f"&law-branch-dfold binder mismatch: {df_bs}")
    check(isinstance(df_body, tuple) and df_body[0] == S("Refl")
          and isinstance(df_id, tuple) and len(df_id) == 4 and df_id[0] == S("Id")
          and df_id[1] == (S("App"), S("P"), (S("succ"), S("n")))
          and df_id[3] == df_body[1], "&law-branch-dfold must be Refl of Id at (App P (succ n))")
    check(isinstance(df_id[2], tuple) and df_id[2][:2] == (S("IndG"), S("Itinerary"))
          and contains_head(df_id[2], "branch") and contains_symbol(df_id[2], {"nxt"}) == "nxt"
          and contains_head(df_id[3], "IndG") and contains_symbol(df_id[3], {"nxt"}) == "nxt",
          "&law-branch-dfold must unfold IndG Itinerary branch over open nxt to neutral IndG on (App nxt (App pol n))")

    # 2. &thm-steps: universal induction on it : Itinerary W C n with J and higher-order IH.
    _, st_t, st_ty = bindings["&thm-steps"]
    st_bs, st_body = peel_binders(st_t, "fn")
    sty_bs, sty_id = peel_binders(st_ty, "Pi")
    expected_steps_lhs, = parse_sexprs("(Ref steps W C pol n it)")
    check(st_bs == sty_bs and [b[0] for b in st_bs] == ["W", "C", "pol", "n", "it"],
          f"&thm-steps binder mismatch: {st_bs}")
    check(contains_head(st_body, "IndG") and contains_head(st_body, "J")
          and contains_symbol(st_body, {"ih"}) == "ih" and contains_symbol(st_body, {"pol"}) == "pol",
          "&thm-steps must induct with J and apply higher-order ih at pol")
    check(isinstance(sty_id, tuple) and sty_id == (S("Id"), S("Nat"), expected_steps_lhs, S("n")),
          f"&thm-steps conclusion mismatch: {sty_id!r}")

    # 3. &law-sunny-agree equates sunny costs of steady and contingent, and &false-rainy-agree
    #    is literally &law-sunny-agree with sunny -> rainy.
    expected_sunny_agree, = parse_sexprs(
        "(Has (Refl (succ zero)) "
        "(Id Nat (Ref cost sunny (succ (succ zero)) (Ref steady)) "
        "(Ref cost sunny (succ (succ zero)) (Ref contingent))))"
    )
    check(bindings["&law-sunny-agree"] == expected_sunny_agree,
          f"&law-sunny-agree mismatch: {bindings['&law-sunny-agree']!r}")
    check(bindings["&false-rainy-agree"] == replace_symbol(bindings["&law-sunny-agree"], "sunny", "rainy"),
          "&false-rainy-agree must match &law-sunny-agree with sunny replaced by rainy")

    # 4. &thm-witness-neq separates steady and contingent into (Pi P (Sort 0) P) via J + large elim.
    _, neq_t, neq_ty = bindings["&thm-witness-neq"]
    neq_bs, neq_body = peel_binders(neq_t, "fn")
    expected_eq_ty, = parse_sexprs(
        "(Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref contingent))"
    )
    void_ty, = parse_sexprs("(Pi P (Sort 0) P)")
    check(neq_bs == [("q", expected_eq_ty)] and neq_ty == (S("Pi"), S("q"), expected_eq_ty, void_ty),
          f"&thm-witness-neq signature mismatch: {neq_ty!r}")
    check(contains_head(neq_body, "J") and contains_head(neq_body, "Sort")
          and contains_symbol(neq_body, {"steady"}) == "steady"
          and contains_symbol(neq_body, {"contingent"}) == "contingent",
          "&thm-witness-neq must separate steady and contingent via J + large elimination")

    # 5. Wrong-index refusal bindings must genuinely test length-index mismatches on branch and cost.
    expected_bad_branch, = parse_sexprs(
        "(Has (branch Nat Side (succ zero) (succ zero) "
        "(fn s Side (IndG Side (Params) (fn u (Itinerary Nat Side (succ zero))) "
        "(Cases (Case sunny (leg Nat Side zero zero (arrive Nat Side))) "
        "(Case rainy (arrive Nat Side))) (Indices) s))) "
        "(Itinerary Nat Side (succ (succ zero))))"
    )
    expected_bad_elim, = parse_sexprs("(Has (Ref cost sunny (succ zero) (Ref steady)) Nat)")
    check(bindings["&bad-branch-index"] == expected_bad_branch,
          f"&bad-branch-index mismatch: {bindings['&bad-branch-index']!r}")
    check(bindings["&bad-elim-index"] == expected_bad_elim,
          f"&bad-elim-index mismatch: {bindings['&bad-elim-index']!r}")

    # 6. Summary must actively invoke derivation, translation, runner, and inspection.
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    for req in ("principle:derive", "principle:equations", "interface:translate-one",
                "interface:runner", "inspect-trans", "inspect-route"):
        check(any(contains_symbol(sf, {req}) == req for sf in summary_forms),
              f"summary must invoke {req!r}")


def verify_example(binary: Path) -> float:
    t0 = time.monotonic()
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    dt = time.monotonic() - t0
    check(len(rows) == 5, f"expected 5 summary rows, got {len(rows)}: {rows}")

    one = (S("succ"), S("zero"))
    two = (S("succ"), one)
    ok_under = (S("Ok"), S("Checked"), S("Under"), (S("Replayed"), S("True")), (S("Unchanged"), S("True")))

    check(rows[0] == (
        S("ItineraryPrinciple"),
        (S("Derived"), (S("Layout"), 2, (S("arrive"), S("leg"), S("branch")), 1, 0), S("Checked")),
        (S("Equations"), ((S("arrive"), S("Equal")), (S("leg"), S("Equal")), (S("branch"), S("Equal")))),
        (S("BranchDFold"), ok_under),
    ), f"unexpected ItineraryPrinciple row: {rows[0]}")

    check(rows[1] == (
        S("StepsTheorem"),
        (S("Length"), ok_under),
        (S("StepsProofs"), (S("Refl"), two), (S("Refl"), two)),
    ), f"unexpected StepsTheorem row: {rows[1]}")

    check(rows[2] == (
        S("WitnessAgreement"),
        (S("SunnyAgree"), ok_under),
        (S("SunnyCosts"), one, one),
    ), f"unexpected WitnessAgreement row: {rows[2]}")

    check(rows[3] == (
        S("WitnessSeparation"),
        (S("WitnessNeq"), ok_under),
        (S("RainyCosts"), one, two),
    ), f"unexpected WitnessSeparation row: {rows[3]}")

    check(rows[4] == (
        S("Refusals"),
        (S("FalseRainy"), (S("Stopped"), (S("Rejected"), S("endpoints")), S("SourceRefused"),
                           (S("SourceRefused"), (S("Rejected"), S("endpoints"))))),
        (S("BadBranchIndex"), (S("Stopped"), (S("Rejected"), S("type-mismatch")), S("SourceRefused"),
                               (S("SourceRefused"), (S("Rejected"), S("type-mismatch"))))),
        (S("BadElimIndex"), (S("Stopped"), (S("Rejected"), S("type-mismatch")), S("SourceRefused"),
                             (S("SourceRefused"), (S("Rejected"), S("type-mismatch"))))),
    ), f"unexpected Refusals row: {rows[4]}")
    return dt


def verify_controls(binary: Path) -> float:
    header, _ = example_parts()
    probe = header + """
; 1. Exact GSLT descriptor (confirming Each Child on branch), level-1 principle, and positive/negative
;    wrong-index pairs proving index mismatch is the sole reason for refusal.
!(let* (((Principle Itinerary $lay1 (Has $r1 $T1)) (principle:derive &m Itinerary 1))
        ((Has $_ft $false-T) &false-rainy-agree)
        ((Has $bad-bt $bad-bT) &bad-branch-index)
        ((Has $bad-et $bad-eT) &bad-elim-index)
        ($good-branch (quote
          (branch Nat Side (succ zero) (succ zero)
            (fn s Side
              (IndG Side (Params) (fn u (Itinerary Nat Side (succ zero)))
                (Cases
                  (Case sunny (leg Nat Side zero zero (arrive Nat Side)))
                  (Case rainy (leg Nat Side zero (succ zero) (arrive Nat Side))))
                (Indices) s)))))
        ($idx2-ty (quote (Itinerary Nat Side (succ (succ zero)))))
        ($eq-same (quote (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref steady))))
        ($eq-diff (quote (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref contingent))))
        ($pos-elim (quote (Ref cost sunny (succ (succ zero)) (Ref steady))))
        ($neg-indg (quote (IndG Itinerary (Params Nat Side) (fn k (fn p Nat))
          (Cases (Case arrive zero)
                 (Case leg (fn k (fn w (fn r (fn ih (succ ih))))))
                 (Case branch (fn k (fn w (fn f (fn ih (succ (App ih sunny))))))))
          (Indices (succ zero)) (Ref steady))))
        ($pos-indg (quote (IndG Itinerary (Params Nat Side) (fn k (fn p Nat))
          (Cases (Case arrive zero)
                 (Case leg (fn k (fn w (fn r (fn ih (succ ih))))))
                 (Case branch (fn k (fn w (fn f (fn ih (succ (App ih sunny))))))))
          (Indices (succ (succ zero))) (Ref steady))))
        ; Non-vacuity control: applying the exact &thm-witness-neq motive to steady == steady must fail for Void.
        ($bad-self-neq (quote
          (fn q (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref steady))
            (J (Itinerary Nat Side (succ (succ zero))) (Ref steady)
               (fn it (fn e
                 (IndG Nat (Params) (fn k (Sort 1))
                   (Cases
                     (Case zero (Pi P (Sort 0) P))
                     (Case succ (fn k1 (fn ih1
                       (IndG Nat (Params) (fn k (Sort 1))
                         (Cases
                           (Case zero (Pi P (Sort 0) (Pi x P P)))
                           (Case succ (fn k2 (fn ih2 (Pi P (Sort 0) P)))))
                         (Indices) k1)))))
                   (Indices) (Ref cost rainy (succ (succ zero)) it))))
               (fn P (Sort 0) (fn x P x))
               (Ref steady) q))))
        ($self-neq-ty (quote (Pi q (Id (Itinerary Nat Side (succ (succ zero))) (Ref steady) (Ref steady))
                                (Pi P (Sort 0) P))))
        ; Reuse Itinerary with a non-commutative route-trace fold recording ordered leg weights as a Pair.
        ($trace-fn (quote (fn s Side (fn it (Itinerary Nat Side (succ (succ zero)))
          (IndG Itinerary (Params Nat Side) (fn k (fn p (Sigma u Nat Nat)))
            (Cases
              (Case arrive (Pair zero zero))
              (Case leg (fn k (fn w (fn r (fn ih (Pair w (Fst ih)))))))
              (Case branch (fn k (fn w (fn f (fn ih (Pair w (Fst (App ih s)))))))))
            (Indices (succ (succ zero))) it))))))
   (StructuralControls
     (FullInduction (type:induction Itinerary))
     (DerivedLevel1 $lay1 (verdict (type:check $r1 $T1)))
     (FalseRainyType (type:infer $false-T))
     (ReflSameWitness (verdict (type:check (Refl (Ref steady)) $eq-same)))
     (ReflDiffWitness (verdict (type:check (Refl (Ref steady)) $eq-diff)))
     (SelfNeqRefused  (verdict (type:check $bad-self-neq $self-neq-ty)))
     (BranchIndexPair (verdict (type:check $bad-bt $bad-bT))
                      (verdict (type:check $good-branch $idx2-ty)))
     (ElimIndexPair   (verdict (type:check $bad-et $bad-eT))
                      (verdict (type:check $pos-elim Nat)))
     (IndGIndexPair   (verdict (type:check $neg-indg Nat))
                      (verdict (type:check $pos-indg Nat)))
     (OrderedTrace
       (type:normal (App (App $trace-fn sunny) (Ref steady)))
       (type:normal (App (App $trace-fn sunny) (Ref contingent)))
       (type:normal (App (App $trace-fn rainy) (Ref steady)))
       (type:normal (App (App $trace-fn rainy) (Ref contingent))))))

; 2. Check the focused and full views in separate episodes.
!(let* (($p (interface:translate-one &m &thm-steps 5000000))
        ((Translation $k $ss $src $dst (Focused $proof)) $p))
    (FocusedSteps (interface:visible $ss) (== $src $dst)
       (== $p (interface:replay &m &thm-steps $p 5000000))))
!(let $p-steps-all (interface:translate-one &m &thm-steps All 5000000)
   (StepsControls
     (AllReplayed (== $p-steps-all (interface:replay &m &thm-steps $p-steps-all 5000000)))
     (CrossSource (interface:replay &m &law-sunny-agree $p-steps-all 5000000))
     (ZeroBudget  (interface:replay &m &thm-steps $p-steps-all 0))))

!(let* (($p-agree (interface:translate-one &m &law-sunny-agree 5000000))
        ($p-neq   (interface:translate-one &m &thm-witness-neq 5000000))
        ((Translation $nk $nsl $ns $nd $na) $p-neq)
        ((Translation $_ak $_asl $_as $_ad $aa) $p-agree))
   (NeqReplayControls
     (WrongSource (interface:replay &m &law-sunny-agree $p-neq 5000000))
     (WrongArticle (interface:replay &m &thm-witness-neq (Translation $nk $nsl $ns $nd $aa) 5000000))
     (WrongSig     (interface:replay &m &thm-witness-neq (Translation "0000" $nsl $ns $nd $na) 5000000))
     (WrongTarget  (interface:replay &m &thm-witness-neq (Translation $nk $nsl $ns (quote (Has zero Nat)) $na) 5000000))
     (ZeroBudget   (interface:replay &m &thm-witness-neq $p-neq 0))))
"""
    t0 = time.monotonic()
    rows = [parse_row(r) for r in run(binary, probe)]
    dt = time.monotonic() - t0
    check(len(rows) == 4, f"expected 4 control rows, got {len(rows)}: {rows}")

    expected_ind, = parse_sexprs(
        "(Induction Itinerary (Inductive 2 (Pi (Sort 0) (Pi (Sort 0) (Pi Nat (Sort 0)))) "
        "(Constructors "
        "(arrive (Pi (Sort 0) (Pi (Sort 0) (Itinerary (idx 1) (idx 0) zero))) (Fields)) "
        "(leg (Pi (Sort 0) (Pi (Sort 0) (Pi Nat (Pi (idx 2) (Pi (Itinerary (idx 3) (idx 2) (idx 1)) "
        "(Itinerary (idx 4) (idx 3) (succ (idx 2)))))))) (Fields Data Data Child)) "
        "(branch (Pi (Sort 0) (Pi (Sort 0) (Pi Nat (Pi (idx 2) (Pi (Pi (idx 2) (Itinerary (idx 4) (idx 3) (idx 2))) "
        "(Itinerary (idx 4) (idx 3) (succ (idx 2)))))))) (Fields Data Data (Each Child))))))"
    )
    zero = S("zero")
    one = (S("succ"), zero)
    sigma_nat = (S("Sigma"), S("Nat"), S("Nat"))
    pair_10 = (S("Pair"), one, zero)
    pair_11 = (S("Pair"), one, one)

    check(rows[0] == (
        S("StructuralControls"),
        (S("FullInduction"), expected_ind),
        (S("DerivedLevel1"), (S("Layout"), 2, (S("arrive"), S("leg"), S("branch")), 1, 1), S("Checked")),
        (S("FalseRainyType"), (S("Typed"), (S("Sort"), 0))),
        (S("ReflSameWitness"), S("Checked")),
        (S("ReflDiffWitness"), (S("Rejected"), S("endpoints"))),
        (S("SelfNeqRefused"), (S("Rejected"), S("type-mismatch"))),
        (S("BranchIndexPair"), (S("Rejected"), S("type-mismatch")), S("Checked")),
        (S("ElimIndexPair"), (S("Rejected"), S("type-mismatch")), S("Checked")),
        (S("IndGIndexPair"), (S("Rejected"), S("type-mismatch")), S("Checked")),
        (S("OrderedTrace"),
         (S("Normal"), sigma_nat, pair_10),
         (S("Normal"), sigma_nat, pair_10),
         (S("Normal"), sigma_nat, pair_10),
         (S("Normal"), sigma_nat, pair_11)),
    ), f"unexpected StructuralControls row: {rows[0]}")

    check(rows[1] == (S("FocusedSteps"), (S("steps"),), S("True"), S("True")),
          f"unexpected focused equation selection: {rows[1]}")
    check(rows[2] == (
        S("StepsControls"),
        (S("AllReplayed"), S("True")),
        (S("CrossSource"), (S("Rejected"), S("source"))),
        (S("ZeroBudget"), (S("Pending"), S("budget"))),
    ), f"unexpected StepsControls row: {rows[2]}")

    check(rows[3] == (
        S("NeqReplayControls"),
        (S("WrongSource"), (S("Rejected"), S("source"))),
        (S("WrongArticle"), (S("Rejected"), S("article"))),
        (S("WrongSig"), S("ChangedSignature")),
        (S("WrongTarget"), (S("Rejected"), S("article"))),
        (S("ZeroBudget"), (S("Pending"), S("budget"))),
    ), f"unexpected NeqReplayControls row: {rows[3]}")
    return dt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    verify_surface_contract()
    dt_ex = verify_example(binary)
    dt_ctrl = verify_controls(binary)
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    ex_loc = len(EXAMPLE.read_text().splitlines())
    print(
        f"PASS: itinerary (itinerary.metta={ex_loc}L ({dt_ex:.2f}s), "
        f"controls={dt_ctrl:.2f}s, total={elapsed:.2f}s, peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
