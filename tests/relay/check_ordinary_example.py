"""Check the mixed demonstration, including native fields and guest replay evidence."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any

import ordinary_checks as checks
from ordinary_checks import (
    ROOT, CheckFailure, check, check_eq, multiset, nat_sexp, run_relay_file, tagged_dict,
)
from ordinary_guest import frontier_answers


RELAY_MODULE = ROOT / "langdef" / "definitions" / "Relay.module"
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "ordinary_programs.metta"


def verify_example_file(binary: Path) -> None:
    rows = run_relay_file(
        binary,
        EXAMPLE,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=101,
    )
    check_eq(len(rows), 10, "ordinary_programs.metta should emit exactly 10 sections")

    def obs(ans: Any) -> tuple[Any, ...]:
        return ("Observed", ans, True, ("Rejected", "article"))

    # 1. ComposedSection
    sec1 = tagged_dict(rows[0], "ComposedSection")
    exp_mul = nat_sexp(2 * (2 * 2))
    exp_part = nat_sexp(2 * (1 + 2))
    exp_cbv = ("Both", ("Answer", nat_sexp(0), "Start"), ("Answer", nat_sexp(2), "Start"))
    check_eq(sec1["NativeMul"], (exp_mul,), "NativeMul = 8")
    check_eq(sec1["MulOrd"], (obs(("Answer", exp_mul, "Start")),), "MulOrd = 8")
    check_eq(sec1["MulArg"], (obs(("Answer", exp_mul, "Start")),), "MulArg = 8")
    check_eq(sec1["MulFromSelfEq"], (True,), "Space &arith and selective &self compile identically")
    check_eq(sec1["PartialOrd"], (obs(("Answer", exp_part, "Start")),), "PartialOrd = 6")
    check_eq(sec1["PartialArg"], (obs(("Answer", exp_part, "Start")),), "PartialArg = 6")
    check_eq(sec1["CbvNative"], ((nat_sexp(0), nat_sexp(2)),), "CbvNative = (0 2)")
    check_eq(sec1["CbvOrd"], (obs(exp_cbv),), "CbvOrd preserves CBV sharing (0, 2)")
    check_eq(sec1["CbvArg"], (obs(exp_cbv),), "CbvArg preserves CBV sharing (0, 2)")
    check_eq(sec1["UnaryInvokeOrd"], (obs(("Answer", nat_sexp(2 * 2), "Start")),), "Unary invoke twice(2) = 4")
    check_eq(sec1["MultiInvokeOrd"], (obs(("Answer", nat_sexp(2 + 3), "Start")),), "Multi invoke Ordinary add(2, 3) = 5")
    check_eq(sec1["MultiInvokeArg"], (obs(("Answer", nat_sexp(2 + 3), "Start")),), "Multi invoke ArgumentFirst add(2, 3) = 5")

    # 2. OrderSection
    sec2 = tagged_dict(rows[1], "OrderSection")
    check_eq(sec2["DemandOrd"], (("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), True), "Ordinary: amb before empty")
    check_eq(sec2["DemandArg"], (("NoneLeft", "Start"), True), "ArgumentFirst: empty before amb")
    check_eq(sec2["CrossOrderRefused"], (("Rejected", "article"), ("Rejected", "article")), "Cross-order replay refused")
    check_eq(sec2["WaitKeyOrd"], (nat_sexp(0),), "Ordinary waits on first argument key zero")
    check_eq(sec2["WaitKeyArg"], (nat_sexp(1),), "ArgumentFirst waits on second argument key (succ zero)")
    check_eq(sec2["CrossWaitRefused"], (("Rejected", "article"),), "Cross-order Wait replay refused")
    ord_reads = ("Read", nat_sexp(1), nat_sexp(2), ("Read", nat_sexp(0), nat_sexp(1), "Start"))
    arg_reads = ("Read", nat_sexp(0), nat_sexp(1), ("Read", nat_sexp(1), nat_sexp(2), "Start"))
    check_eq(sec2["RevisitOrd"], (("Answer", nat_sexp(1 + 2), ord_reads), True), "Ordinary revisit answer + read log")
    check_eq(sec2["RevisitArg"], (("Answer", nat_sexp(1 + 2), arg_reads), True), "ArgumentFirst revisit answer + read log")
    check_eq(sec2["StaleWorldRefused"], (("Rejected", "article"),), "Stale world revisit replay refused")

    # 3. StaleReplaySection
    sec3 = tagged_dict(rows[2], "StaleReplaySection")
    check_eq(sec3["V1Answer"], (("Answer", exp_mul, "Start"), True), "V1 multiply answer")
    check_eq(sec3["V2Native"], (nat_sexp(0),), "V2 revised add makes multiply = 0 natively")
    check_eq(sec3["V2Answer"], (("Answer", nat_sexp(0), "Start"), True), "V2 guest multiply = 0")
    check_eq(sec3["StaleAtOld"], (("Rejected", "article"),), "V1 proof rejected on V2 program at old answer")
    check_eq(sec3["StaleAtNew"], (("Rejected", "article"),), "V1 proof rejected on V2 program at new answer")
    check_eq(sec3["WrongAnswer"], (("Rejected", "article"), ("Rejected", "article")), "Wrong answers rejected")

    # 4. ShadowSection
    sec4 = tagged_dict(rows[3], "ShadowSection")
    check_eq(sec4["FnShadow"], (nat_sexp(1), obs(("Answer", nat_sexp(1), "Start")), obs(("Answer", nat_sexp(1), "Start"))), "FnShadow")
    let_exp = ("Pair", nat_sexp(1), nat_sexp(2))
    check_eq(sec4["LetShadow"], (let_exp, obs(("Answer", let_exp, "Start")), obs(("Answer", let_exp, "Start"))), "LetShadow")
    check_eq(sec4["CaseZeroShadow"], (nat_sexp(2), obs(("Answer", nat_sexp(2), "Start"))), "CaseZeroShadow")
    cs_exp = ("Pair", nat_sexp(2), nat_sexp(1))
    check_eq(sec4["CaseSuccShadow"], (cs_exp, obs(("Answer", cs_exp, "Start")), obs(("Answer", cs_exp, "Start"))), "CaseSuccShadow")
    check_eq(sec4["NoFalseCycle"], (nat_sexp(2), obs(("Answer", nat_sexp(2), "Start"))), "NoFalseCycle")

    # 5. MutualSection
    sec5 = tagged_dict(rows[4], "MutualSection")
    eo_exp = ("Pair", 4 % 2 == 0, 3 % 2 == 1)
    m3_exp = ("Pair", 3 % 3 == 0, 2 % 3 == 0)
    mix_exp = nat_sexp(4 + 1)
    amb_exp = ("Both", ("Answer", 1 % 2 == 0, "Start"), ("Answer", 2 % 2 == 0, "Start"))
    check_eq(sec5["EvenOdd"], (eo_exp, obs(("Answer", eo_exp, "Start")), obs(("Answer", eo_exp, "Start"))), "EvenOdd")
    check_eq(sec5["Mod3"], (m3_exp, obs(("Answer", m3_exp, "Start")), obs(("Answer", m3_exp, "Start"))), "Mod3")
    check_eq(sec5["MixedMultiArg"], (mix_exp, obs(("Answer", mix_exp, "Start")), obs(("Answer", mix_exp, "Start"))), "MixedMultiArg")
    check_eq(sec5["MutualAmb"], (obs(amb_exp), obs(amb_exp)), "MutualAmb")

    # 6. RefusalsSection
    sec6 = tagged_dict(rows[5], "RefusalsSection")
    expected_refusals = {
        "DuplicateWantedName": ("Untranslated",),
        "DuplicateParam": ("Untranslated",),
        "NonlinearPattern": ("Untranslated", "Untranslated", "Untranslated"),
        "ArityMismatch": ("Untranslated", "Untranslated"),
        "UnsupportedPattern": ("Untranslated", "Untranslated", "Untranslated", "Untranslated"),
        "MalformedCase": ("Untranslated", "Untranslated", "Untranslated"),
        "CrossClauseVar": ("Untranslated",),
        "ZeroArgEq": ("Untranslated",),
        "ZeroArgLeafConflict": ("Untranslated",),
        "ReservedName": ("Untranslated", "Untranslated", "Untranslated"),
        "OpenRhs": ("Untranslated",),
        "OpenGoal": ("Untranslated",),
        "OpenSource": ("Untranslated", "Untranslated", "Untranslated"),
        "NonSpace": ("Untranslated", "Untranslated", "Untranslated"),
        "MissingNamedEq": ("Untranslated",),
        "UnknownCallee": ("Untranslated",),
        "DeadBrokenEqInSpace": ("Untranslated",),
        "EmptyInvokeArgs": ("Untranslated",),
        "BadSourceTag": ("Untranslated",),
        "ForgedContextual": ("Untranslated", "Untranslated", "Untranslated", "Untranslated", "Untranslated"),
    }
    check_eq(set(sec6.keys()), set(expected_refusals.keys()), "RefusalsSection fields")
    for k, exp_v in expected_refusals.items():
        check_eq(sec6[k], exp_v, f"Refusal {k}")

    # 7. MultiClauseSection
    sec7 = tagged_dict(rows[6], "MultiClauseSection")
    expected_s7_keys = {
        "NativeMul", "MulOrd", "MulArg", "CaseMulOrd",
        "MatchesRenamedAST", "MatchesSwappedSemantic", "CaseUsesDistinctEliminator",
        "NativeAlt3", "Alt3Ord", "Alt3Arg", "CaseAlt3Ord",
        "DemandOrd", "DemandArg",
        "EditV2Native", "EditV2Ans", "EditStaleOld", "EditStaleNew",
        "MutualNative", "MutualOrd", "MutualArg",
        "ShadowNative", "ShadowOrd", "ShadowArg",
    }
    check_eq(set(sec7.keys()), expected_s7_keys, "MultiClauseSection exact keys")
    mc_mul = nat_sexp(2 * 3)
    check_eq(sec7["NativeMul"], (mc_mul,), "MultiClause NativeMul = 6")
    check_eq(sec7["MulOrd"], (obs(("Answer", mc_mul, "Start")),), "MultiClause MulOrd = 6")
    check_eq(sec7["MulArg"], (obs(("Answer", mc_mul, "Start")),), "MultiClause MulArg = 6")
    check_eq(sec7["CaseMulOrd"], (obs(("Answer", mc_mul, "Start")),), "Explicit case MulOrd = 6")
    check_eq(sec7["MatchesRenamedAST"], (True,), "MultiClause renamed vars + reordered functions compile identically")
    check_eq(sec7["MatchesSwappedSemantic"], (True, True, True, True), "Swapped disjoint clauses & selective Space agree semantically")
    check_eq(sec7["CaseUsesDistinctEliminator"], (True,), "MultiClause Held fallback AST != explicit case Fail fallback AST")
    mc_alt = nat_sexp(3)
    check_eq(sec7["NativeAlt3"], (mc_alt,), "MultiClause NativeAlt3(1, 3, 3) = 3")
    check_eq(sec7["Alt3Ord"], (obs(("Answer", mc_alt, "Start")),), "MultiClause Alt3Ord = 3")
    check_eq(sec7["Alt3Arg"], (obs(("Answer", mc_alt, "Start")),), "MultiClause Alt3Arg = 3")
    check_eq(sec7["CaseAlt3Ord"], (obs(("Answer", mc_alt, "Start")),), "Explicit case Alt3Ord = 3")
    check_eq(sec7["DemandOrd"], (obs(("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start"))),), "MultiClause Ordinary demand")
    check_eq(sec7["DemandArg"], (obs(("NoneLeft", "Start")),), "MultiClause ArgumentFirst demand")
    mc_v2 = nat_sexp(8)
    check_eq(sec7["EditV2Native"], (mc_v2,), "MultiClause edited add-r makes mul-mc(2, 3) = 8 natively")
    check_eq(sec7["EditV2Ans"], (("Answer", mc_v2, "Start"), True), "MultiClause edited guest answer = 8")
    check_eq(sec7["EditStaleOld"], (("Rejected", "article"),), "MultiClause stale proof rejected at old answer")
    check_eq(sec7["EditStaleNew"], (("Rejected", "article"),), "MultiClause stale proof rejected at new answer")
    check_eq(sec7["MutualNative"], (("Pair", True, True),), "MultiClause MutualNative")
    check_eq(sec7["MutualOrd"], (obs(("Answer", ("Pair", True, True), "Start")),), "MultiClause MutualOrd")
    check_eq(sec7["MutualArg"], (obs(("Answer", ("Pair", True, True), "Start")),), "MultiClause MutualArg")
    sh_exp = ("Pair", nat_sexp(0), nat_sexp(2))
    check_eq(sec7["ShadowNative"], (sh_exp,), "MultiClause ShadowNative")
    check_eq(sec7["ShadowOrd"], (obs(("Answer", sh_exp, "Start")),), "MultiClause ShadowOrd")
    check_eq(sec7["ShadowArg"], (obs(("Answer", sh_exp, "Start")),), "MultiClause ShadowArg")

    # 8. UnmatchedCallSection
    sec8 = tagged_dict(rows[7], "UnmatchedCallSection")
    expected_s8_keys = {
        "DirectMcMiss", "DirectCaseMiss", "CaseMissGuest",
        "McMissRecover", "Slot0MissRecover", "Slot2MissRecover",
        "LazySkip", "LazyTake", "DupMissNative", "DupMissGuest",
        "SuspendMissOrd", "SuspendMissArg", "SuspendCaseMiss",
        "EditHeldDistinct", "EditMissReplay",
        "PartialDirectInert", "PartialCurriedOk", "PartialCurriedMiss",
        "Slot0PartialMiss", "Slot0MissEmpty",
    }
    check_eq(set(sec8.keys()), expected_s8_keys, "UnmatchedCallSection exact keys")
    check_eq(sec8["DirectMcMiss"], (("add-r", nat_sexp(1), True),), "Direct Relay multi-clause miss stays inert")
    check_eq(sec8["DirectCaseMiss"], ((),), "Direct Relay explicit case miss is empty")
    check_eq(sec8["CaseMissGuest"], (obs(("NoneLeft", "Start")), obs(("NoneLeft", "Start"))), "Guest explicit case miss is NoneLeft")
    check_eq(
        sec8["McMissRecover"],
        (True, nat_sexp(1), True, True, True, True, True, True, True, True),
        "Slot-1 miss recovers exact callable, args, and idempotent re-run in both policies",
    )
    check_eq(sec8["Slot0MissRecover"], (True, True, True, nat_sexp(1)), "Slot-0 miss recovers callable + args")
    check_eq(sec8["Slot2MissRecover"], (True, True, nat_sexp(1), ("Pair", "zero", True), False), "Slot-2 miss recovers callable + args")
    check_eq(sec8["LazySkip"], ("zero", obs(("Answer", "zero", "Start"))), "Lazy untaken miss branch skipped")
    check_eq(sec8["LazyTake"], (("add-r", nat_sexp(1), True), ("Pair", True, True)), "Lazy taken miss branch skips empty")
    check_eq(sec8["DupMissNative"], ((("add-r", "zero", True), ("add-r", "zero", True)),), "Direct Relay keeps duplicate misses")
    check_eq(sec8["DupMissGuest"], (("Pair", True, True),), "Guest keeps duplicate held-call occurrences")
    ord_miss_reads = ("Read", nat_sexp(1), True, ("Read", "zero", nat_sexp(1), "Start"))
    arg_miss_reads = ("Read", "zero", nat_sexp(1), ("Read", nat_sexp(1), True, "Start"))
    check_eq(sec8["SuspendMissOrd"], ("zero", True, ord_miss_reads), "Ordinary suspended non-Nat resumes to held call")
    check_eq(sec8["SuspendMissArg"], (nat_sexp(1), True, arg_miss_reads), "ArgumentFirst suspended non-Nat resumes to held call")
    check_eq(sec8["SuspendCaseMiss"], (("NoneLeft", ord_miss_reads),), "Suspended explicit case resumes to NoneLeft")
    check_eq(sec8["EditHeldDistinct"], (True, True, True), "Edited equation changes held callable and answer")
    check_eq(sec8["EditMissReplay"], (("Rejected", "article"),) * 4, "Edited/tampered/NoneLeft held-call replays all rejected")
    check_eq(sec8["PartialDirectInert"], ((("add-r", nat_sexp(1)), "zero"),), "Direct Relay partial application is inert")
    check_eq(sec8["PartialCurriedOk"], (obs(("Answer", nat_sexp(3), "Start")),), "Curried partial application succeeds on Nat")
    check_eq(sec8["PartialCurriedMiss"], (("Pair", True, True),), "Curried partial application holds on non-Nat")
    check_eq(sec8["Slot0PartialMiss"], (("Pair", True, ("Pair", True, ("Pair", nat_sexp(1), True))),), "Slot-0 partial holds once saturated")
    check_eq(sec8["Slot0MissEmpty"], ((), obs(("NoneLeft", "Start")), obs(("NoneLeft", "Start"))), "(mul-mc True (empty)) -> NoneLeft")

    # 9. GeneralPatternsSection
    sec9 = tagged_dict(rows[8], "GeneralPatternsSection")
    expected_s9_keys = {
        "BoolNot", "OnlyTrueHit", "OnlyTrueMiss", "FstInvoke",
        "NestedHits", "NestedPartialMiss", "DeepNested",
        "MultiSlotCombine", "MultiSlotMiss", "Route3Arg",
        "MutualPat", "ShadowNested", "CombineOrder", "CombineSuspend",
        "GeneralCase",
    }
    check_eq(set(sec9.keys()), expected_s9_keys, "GeneralPatternsSection exact keys")
    check_eq(sec9["BoolNot"], (("Pair", False, True), obs(("Answer", ("Pair", False, True), "Start")), obs(("Answer", ("Pair", False, True), "Start"))), "BoolNot")
    check_eq(sec9["OnlyTrueHit"], ("zero", obs(("Answer", "zero", "Start"))), "OnlyTrueHit")
    check_eq(sec9["OnlyTrueMiss"], (("only-true", False), ("Pair", False, True)), "OnlyTrueMiss holds False")
    check_eq(sec9["FstInvoke"], (obs(("Answer", True, "Start")), ("Pair", "zero", True)), "Single-clause pattern guest:invoke hit & held miss")
    nest_exp = ("Pair", nat_sexp(1), ("Pair", True, "zero"))
    check_eq(sec9["NestedHits"], (nest_exp, obs(("Answer", nest_exp, "Start")), obs(("Answer", nest_exp, "Start"))), "NestedHits")
    check_eq(sec9["NestedPartialMiss"], (("nested", ("Pair", True, "zero")), True, ("Pair", True, "zero"), True), "Nested partial miss recovers full outer call")
    deep_exp = ("Pair", "zero", ("Pair", True, nat_sexp(1)))
    check_eq(sec9["DeepNested"], (deep_exp, obs(("Answer", deep_exp, "Start")), obs(("Answer", deep_exp, "Start"))), "DeepNested")
    comb_exp = ("Pair", "zero", ("Pair", True, "zero"))
    check_eq(sec9["MultiSlotCombine"], (comb_exp, obs(("Answer", comb_exp, "Start")), obs(("Answer", comb_exp, "Start"))), "MultiSlotCombine")
    check_eq(sec9["MultiSlotMiss"], (("combine", False, True), True, False, True, True), "MultiSlotMiss recovers full args")
    check_eq(sec9["Route3Arg"], (("Pair", True, True), obs(("Answer", ("Pair", True, True), "Start")), obs(("Answer", ("Pair", True, True), "Start"))), "Route3Arg")
    check_eq(sec9["MutualPat"], (("Pair", True, False), obs(("Answer", ("Pair", True, False), "Start")), obs(("Answer", ("Pair", True, False), "Start"))), "MutualPat")
    sh_nest_exp = ("Pair", nat_sexp(1), "zero")
    check_eq(sec9["ShadowNested"], (sh_nest_exp, obs(("Answer", sh_nest_exp, "Start")), obs(("Answer", sh_nest_exp, "Start"))), "ShadowNested")
    check_eq(sec9["CombineOrder"], (obs(("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start"))), obs(("NoneLeft", "Start"))), "CombineOrder separates Ordinary vs ArgumentFirst")
    comb_o_reads = ("Read", nat_sexp(1), ("Pair", "zero", True), ("Read", "zero", False, "Start"))
    comb_a_reads = ("Read", "zero", False, ("Read", nat_sexp(1), ("Pair", "zero", True), "Start"))
    comb_m_reads = ("Read", nat_sexp(1), True, ("Read", "zero", False, "Start"))
    check_eq(
        sec9["CombineSuspend"],
        ("zero", nat_sexp(1), ("Answer", ("Pair", True, "zero"), comb_o_reads), ("Answer", ("Pair", True, "zero"), comb_a_reads), True, False, True, comb_m_reads),
        "CombineSuspend: both evaluation orders + held miss on resume",
    )
    check_eq(
        sec9["GeneralCase"],
        (
            obs(("Answer", "zero", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("Answer", "zero", "Start")),
            obs(("Answer", ("Pair", nat_sexp(1), nat_sexp(1)), "Start")),
        ),
        "GeneralCase: nested hit, misses, commit-on-empty, let/fn shadowing",
    )

    # 10. OverlapAndRevisionSection
    sec10 = tagged_dict(rows[9], "OverlapAndRevisionSection")
    expected_s10_keys = {
        "OvDirectBoth", "OvEqsOrd", "OvEqsArg", "OvSwapped",
        "OvSingleRoutes", "OvMiss", "OvCatchall",
        "DupMultiplicity", "SplitMultiplicity",
        "EmptyVsHeld", "EmptyOverlap",
        "ReviseNested", "ReviseAddOverlap",
    }
    check_eq(set(sec10.keys()), expected_s10_keys, "OverlapAndRevisionSection exact keys")
    ov_a, ov_b = ("Pair", "zero", "zero"), ("Pair", nat_sexp(1), True)
    ov_both = ("Both", ("Answer", ov_a, "Start"), ("Answer", ov_b, "Start"))
    ov_swap = ("Both", ("Answer", ov_b, "Start"), ("Answer", ov_a, "Start"))
    check_eq(multiset(sec10["OvDirectBoth"][0]), multiset([ov_a, ov_b]), "OvDirectBoth multiset")
    check_eq(sec10["OvEqsOrd"], (ov_both, True), "OvEqsOrd preserves exact order & multiplicity")
    check_eq(sec10["OvEqsArg"], (obs(ov_both),), "OvEqsArg agrees on exact order & multiplicity")
    check_eq(sec10["OvSwapped"], (ov_swap, True, ("Rejected", "article")), "OvSwapped flips Both order & refuses old proof")
    check_eq(
        sec10["OvSingleRoutes"],
        (obs(("Answer", ("Pair", "zero", nat_sexp(1)), "Start")), obs(("Answer", ("Pair", nat_sexp(1), False), "Start"))),
        "OvSingleRoutes",
    )
    check_eq(sec10["OvMiss"], (("ov", nat_sexp(1), False), nat_sexp(1), False, True), "OvMiss holds unmatched overlap call")
    ov2_dir, ov2_z_obs, ov2_t_obs = sec10["OvCatchall"]
    check_eq(multiset(ov2_dir), multiset(["zero", nat_sexp(1)]), "OvCatchall direct Relay multiset")
    check(ov2_z_obs[0] == "Observed" and ov2_z_obs[2] is True and ov2_z_obs[3] == ("Rejected", "article"), "OvCatchall guest proof")
    check_eq(multiset(frontier_answers(ov2_z_obs[1])), multiset(["zero", nat_sexp(1)]), "OvCatchall guest preserves both occurrences")
    check_eq(ov2_t_obs, obs(("Answer", ("succ", True), "Start")), "OvCatchall non-zero single route")
    dup_front = ("Both", ("Answer", "zero", "Start"), ("Answer", "zero", "Start"))
    check_eq(sec10["DupMultiplicity"], (("zero", "zero"), obs(dup_front), obs(dup_front)), "DupMultiplicity preserves exact multiplicity 2")
    sp_dir, sp_ord, sp_arg = sec10["SplitMultiplicity"]
    exp_split_ms = multiset(["zero", nat_sexp(1), nat_sexp(1), nat_sexp(2)])
    check_eq(multiset(sp_dir), exp_split_ms, "SplitMultiplicity direct Relay multiset [0,1,1,2]")
    check(sp_ord[0] == "Observed" and sp_ord[2] is True and sp_arg[0] == "Observed" and sp_arg[2] is True, "SplitMultiplicity guest replays")
    check_eq(multiset(frontier_answers(sp_ord[1])), exp_split_ms, "SplitMultiplicity Ordinary preserves [0,1,1,2]")
    check_eq(multiset(frontier_answers(sp_arg[1])), exp_split_ms, "SplitMultiplicity ArgumentFirst preserves [0,1,1,2]")
    check_eq(sec10["EmptyVsHeld"], ((), obs(("NoneLeft", "Start")), ("f-empty", True), True, True), "EmptyVsHeld separates matched-empty from held miss")
    eo_dir, eo_obs = sec10["EmptyOverlap"]
    check_eq(eo_dir, (nat_sexp(1),), "EmptyOverlap direct Relay = [1]")
    check(eo_obs[0] == "Observed" and eo_obs[2] is True and eo_obs[3] == ("Rejected", "article"), "EmptyOverlap guest replay")
    check_eq(frontier_answers(eo_obs[1]), [nat_sexp(1)], "EmptyOverlap guest frontier answers = [1] alongside NoneLeft")
    check_eq(
        sec10["ReviseNested"],
        (("Pair", "zero", True), ("Answer", ("Pair", True, "zero"), "Start"), True, ("Answer", ("Pair", "zero", True), "Start"), True, ("Rejected", "article"), ("Rejected", "article")),
        "ReviseNested invalidates V1 proof at both old and new answers",
    )
    ra_dir, ra_v1, ra_v1_ok, ra_v2, ra_v2_ok, ra_bad1, ra_bad2 = sec10["ReviseAddOverlap"]
    check_eq(multiset(ra_dir), multiset(["zero", nat_sexp(1)]), "ReviseAddOverlap direct Relay multiset")
    check_eq(ra_v1, ("Answer", "zero", "Start"), "ReviseAddOverlap V1 single answer")
    check_eq((ra_v1_ok, ra_v2_ok), (True, True), "ReviseAddOverlap proofs valid")
    check_eq(multiset(frontier_answers(ra_v2)), multiset(["zero", nat_sexp(1)]), "ReviseAddOverlap V2 multiplicity 2")
    check_eq((ra_bad1, ra_bad2), (("Rejected", "article"), ("Rejected", "article")), "ReviseAddOverlap invalidates V1 proof")



def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    check(EXAMPLE.is_file(), f"missing ordinary_programs.metta at {EXAMPLE}")
    verify_example_file(args.binary.resolve(strict=True))
    print(f"PASS: {checks.CHECKS} checks of the mixed ordinary_programs.metta demonstration")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
