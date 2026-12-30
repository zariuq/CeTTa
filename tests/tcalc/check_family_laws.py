#!/usr/bin/env python3
r"""Differential verification suite for Ind(GSLT) family laws (Laws 1-4).

Covers all 10 authored declaration kinds across the four Ind(GSLT) laws:
  1. GROWTH:          Approved S -> T stays approved on S+R -> T+F(R) with
                      commuting naturality square; concrete proofs and modal
                      answers carry iff mapped conditions still hold (split
                      non-injective dual law + closed-world traps + uniform
                      path-premise reading).
  2. JOIN:            Pushout joins E1 \/ E2 & E2 \/ E1 compile, commute,
                      are order-independent, preserve branch and cross-branch
                      witnesses; referable-name clashes refuse naming the
                      collision; declaration labels disambiguate by origin
                      with exact proof provenance.
  3. STAGES:          Along chains S0 -> S1 -> S2 -> S3 and open chains,
                      monotone queries and (dia ..) hold iff some stage has
                      them; non-monotone behavior, cover, and (box ..) never
                      report an early "yes" as final and stay pending on open
                      chains; forged early receipts are refused.
  4. CHOICE OF STAGE: Maps between families agree across alternative landing
                      representatives, non-contiguous renumbering/permutation,
                      and cofinal stage skipping (including cross-family
                      derived-template maps and non-monotone breaks at
                      skipped stages).

Default run (< 60s) tests representative coverage of all 10 declaration kinds,
all shrunk cases by name, and tracks known open defects as named XFAILs.
Pass --full for the complete 10-kind x 4-law matrix; pass --strict-xfail to
require all named XFAILs to pass.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from check_contextual_gslt import run as run_cetta

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB_IND = ROOT / "lib/tcalc_gslt_ind.metta"
LIB_MODAL = ROOT / "lib/tcalc_gslt_modal_maps.metta"
LIB_MAPS = ROOT / "lib/tcalc_gslt_theory_maps.metta"


def parse_tagged(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("(RES ") and s.endswith(")"):
            rest = s[5:-1]
            if rest.startswith('"'):
                q = rest.find('"', 1)
                if q > 0:
                    out[rest[1:q]] = rest[q + 1 :].strip()
    return out


def split_top_sexps(s: str) -> list[str]:
    items: list[str] = []
    i, n = 0, len(s)
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            break
        start = i
        if s[i] == "(":
            depth = 0
            in_str = False
            while i < n:
                ch = s[i]
                if in_str:
                    if ch == "\\" and i + 1 < n:
                        i += 2
                        continue
                    if ch == '"':
                        in_str = False
                else:
                    if ch == '"':
                        in_str = True
                    elif ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            i += 1
                            break
                i += 1
            items.append(s[start:i])
        elif s[i] == '"':
            i += 1
            while i < n:
                if s[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if s[i] == '"':
                    i += 1
                    break
                i += 1
            items.append(s[start:i])
        else:
            while i < n and not s[i].isspace() and s[i] not in "()":
                i += 1
            items.append(s[start:i])
    return items


def unpack_triple(payload: str) -> tuple[str, str, str]:
    if not (payload.startswith("(TRIPLE ") and payload.endswith(")")):
        raise ValueError(f"Expected (TRIPLE ...), got: {payload[:180]}")
    parts = split_top_sexps(payload[len("(TRIPLE ") : -1])
    if len(parts) != 3:
        raise ValueError(f"Expected 3 items in TRIPLE, got {len(parts)}")
    return parts[0], parts[1], parts[2]


def is_approved(v: str) -> bool:
    return v.startswith("(TheoryMapWitnesses ") or v.startswith("(CompiledRoute ")


def is_cone_ok(v: str) -> bool:
    return v.startswith("(Ok (syntax-action ") or v.startswith("(Ok (index-cone ")


def is_same_action(v: str) -> bool:
    return v.startswith("(Ok (same-syntax-action ")


def modal_verdict(v: str) -> str:
    if v.startswith("(modal yes "):
        return "yes"
    if v.startswith("(modal no "):
        return "no"
    if v.startswith("(modal pending "):
        return "pending"
    if v.startswith("(gslt:invalid ") or v.startswith("(gslt:bad "):
        return "refused"
    return f"other:{v[:50]}"


@dataclass
class SectionResult:
    name: str
    carried: int = 0
    pending: int = 0
    failures: list[str] = None
    xfails: list[tuple[str, str]] = None   # (bug_name, "XFAIL" | "XPASS")

    def __post_init__(self):
        if self.failures is None:
            self.failures = []
        if self.xfails is None:
            self.xfails = []


# =============================================================================
# LAW 1: GROWTH (Base maps x 10 declaration kinds, closed-world traps,
#                non-injective dual law, uniform path-premise reading, 3 xfails)
# =============================================================================

@dataclass(frozen=True)
class BaseSpec:
    name: str
    src_body: str
    tgt_body: str
    modes_ok: tuple[str, ...]
    modes_no: tuple[str, ...]
    s_term: str
    op_a: str
    op_b: str
    op_c: str
    op_done: str
    tag_x: str
    ok_name: str
    interpret: str
    is_path_only: bool = False
    merged: str | None = None  # an operator that gets the image of "A"


S_BASE = """    Types { Term; }
    Terms {
      A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Done . |- "done" : Term;
      Tag . x:Term |- "tag" x : Term;
    }
    Judgments { ok(Term); }
    Inferences { OkA . |- ok("A"()); }
    Rewrites { StepAB . |- "A"() ~> "B"(); }"""

T_REN = """    Types { Val; }
    Terms {
      P . |- "p" : Val; Q . |- "q" : Val; R . |- "r" : Val; Fin . |- "fin" : Val;
      Lbl . x:Val |- "lbl" x : Val;
    }
    Judgments { good(Val); }
    Inferences { GoodP . |- good("P"()); }
    Rewrites { StepPQ . |- "P"() ~> "Q"(); }"""

T_DER = """    Types { Val; }
    Terms {
      P . |- "p" : Val; Q . |- "q" : Val; R . |- "r" : Val; Fin . |- "fin" : Val;
      Box . x:Val |- "box" x : Val; Wrap . x:Val |- "wrap" x : Val;
    }
    Judgments { good(Val); }
    Inferences { GoodP . |- good("P"()); }
    Rewrites { StepPQ . |- "P"() ~> "Q"(); }"""

T_NONINJ = """    Types { Term; }
    Terms {
      Q . |- "q" : Term; P . |- "p" : Term; Done . |- "done" : Term;
      Tag . x:Term |- "tag" x : Term;
    }
    Judgments { ok(Term); }
    Inferences { OkQ . |- ok("Q"()); }
    Rewrites { StepQQ . |- "Q"() ~> "Q"(); }"""

T_PATH = """    Types { Term; }
    Terms {
      A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Mid . |- "mid" : Term; Done . |- "done" : Term;
      Tag . x:Term |- "tag" x : Term;
    }
    Judgments { ok(Term); }
    Inferences { OkA . |- ok("A"()); }
    Rewrites { StepAM . |- "A"() ~> "Mid"(); StepMB . |- "Mid"() ~> "B"(); }"""

S_HYP = """    Types { Term; }
    Terms {
      A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Done . |- "done" : Term;
      Tag . x:Term |- "tag" x : Term;
    }
    Judgments { ok(Term); outer(Term); inner(Term); finished(); }
    Inferences {
      OkA . |- ok("A"());
      Finish . | fresh x:Term in { with outer(x) in { inner(x) } } |- finished();
    }
    Rewrites { StepAB . |- "A"() ~> "B"(); }"""

T_HYP = """    Types { Term; }
    Terms {
      A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Done . |- "done" : Term;
      Tag . x:Term |- "tag" x : Term;
    }
    Judgments { ok(Term); guard(Term); inner(Term); extra(Term); finished(); }
    Inferences {
      OkA . |- ok("A"());
      FinishWrap . | fresh u:Term in { with guard(u) in { with extra(u) in { inner(u) } } } |- finished();
    }
    Rewrites { StepAB . |- "A"() ~> "B"(); }"""

LAW1_BASES = (
    BaseSpec("Id", S_BASE, S_BASE, ("steps", "paths"), (), "Term", '"A"()', '"B"()', '"C"()', '"Done"()', '"Tag"(x)', "ok",
             "(interpret (sorts) (operators) (judgments))"),
    BaseSpec("Rename", S_BASE, T_REN, ("steps", "paths"), (), "Val", '"P"()', '"Q"()', '"R"()', '"Fin"()', '"Lbl"(x)', "good",
             '(interpret (sorts ("Term" "Val")) (operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()") ("C" "\\"R\\"()") ("Done" "\\"Fin\\"()") ("Tag" "\\"Lbl\\"(x)")) (judgments ("ok" "good")))'),
    BaseSpec("Derived", S_BASE, T_DER, ("steps", "paths"), (), "Val", '"P"()', '"Q"()', '"R"()', '"Fin"()', '"Wrap"("Box"(x))', "good",
             '(interpret (sorts ("Term" "Val")) (operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()") ("C" "\\"R\\"()") ("Done" "\\"Fin\\"()") ("Tag" "\\"Wrap\\"(\\"Box\\"(x))")) (judgments ("ok" "good")))'),
    BaseSpec("NonInj", S_BASE, T_NONINJ, ("steps", "paths"), (), "Term", '"Q"()', '"Q"()', '"P"()', '"Done"()', '"Tag"(x)', "ok",
             '(interpret (sorts) (operators ("A" "\\"Q\\"()") ("B" "\\"Q\\"()") ("C" "\\"P\\"()")) (judgments))', merged="B"),
    BaseSpec("StepToPath", S_BASE, T_PATH, ("paths",), ("steps",), "Term", '"A"()', '"B"()', '"C"()', '"Done"()', '"Tag"(x)', "ok",
             "(interpret (sorts) (operators) (judgments))", is_path_only=True),
    BaseSpec("ScopedHyp", S_HYP, T_HYP, ("steps", "paths"), (), "Term", '"A"()', '"B"()', '"C"()', '"Done"()', '"Tag"(x)', "ok",
             '(interpret (sorts) (operators) (judgments ("outer" "guard")))'),
)


def ext_decl(name: str, bm: BaseSpec, tgt: bool) -> str:
    T = bm.s_term if tgt else "Term"
    A = bm.op_a if tgt else '"A"()'
    B = bm.op_b if tgt else '"B"()'
    C = bm.op_c if tgt else '"C"()'
    Done = bm.op_done if tgt else '"Done"()'
    Tag_x = bm.tag_x if tgt else '"Tag"(x)'
    ok = bm.ok_name if tgt else "ok"

    if name == "K1_Plain":
        return f'    Types {{ Aux; }} Terms {{ U . |- "u" : Aux; PairAux . x:{T}, y:Aux |- "paux" x y : Aux; }}'
    if name == "K2_HOBinder":
        return (
            f'    Terms {{ Lam . ^x.body:[{T} -> {T}] |- "lam" body : {T}; App . f:{T}, v:{T} |- "app" f v : {T}; '
            f'BiLam . ^[x,y].body:[{T} -> {T} -> {T}] |- "bilam" body : {T}; BiApp . f:{T}, u:{T}, v:{T} |- "biapp" f u v : {T}; }}\n'
            f'    Rewrites {{ Beta . f:{T} -> {T}, v:{T} |- "App"("Lam"(^x.?f[x]), v) ~> ?f[v]; '
            f'BiBeta . f:{T} -> {T} -> {T}, u:{T}, v:{T} |- "BiApp"("BiLam"(^x.^y.?f[x,y]), u, v) ~> ?f[u,v]; }}'
        )
    if name == "K3_EqForm":
        return (
            f'    Types {{ Aux; Idx; }} Terms {{ LA . |- "la" : Aux; RA . |- "ra" : Aux; Here . |- "here" : Idx; }}\n'
            f'    Judgments {{ auxEq(Aux, Aux) -> (Idx); }} Formation {{ Aux : auxEq; }}\n'
            f'    Inferences {{ LForm . |- auxEq("LA"(), "LA"(), "Here"()); RForm . |- auxEq("RA"(), "RA"(), "Here"()); }}\n'
            f'    Equations {{ EqCB . |- {C} = {B}; CondEq . x:{T} | {ok}(x) |- {Tag_x} = {Done}; EqAux . |- "LA"() = "RA"(); }}'
        )
    if name == "K4_Rewrites":
        return (
            f'    Terms {{ Hold . x:{T} |- "hold" x : {T}; Run . x:{T} |- "run" x : {T}; }}\n'
            f'    Rewrites {{ StepCD . |- {C} ~> {Done}; HoldCong . x:{T}, y:{T} | x ~> y |- "Hold"(x) ~> "Hold"(y); '
            f'RunOk . x:{T} | {ok}(x) |- "Run"(x) ~> {Tag_x}; }}'
        )
    if name == "K5_FreshApart":
        return (
            f'    Terms {{ LamF . ^x.body:[{T} -> {T}] |- "lamf" body : {T}; Close . a:{T}, p:{T} |- "close" a p : {T}; '
            f'CheckA . x:{T} |- "chka" x : {T}; }}\n'
            f'    Judgments {{ marked({T}); underA({T}); }}\n'
            f'    Inferences {{ Mark . x:{T} | [{T}] x /= {A} |- marked(x); Under . v:{T} | fresh x:{T} in {{ [{T}] x /= v }} |- underA(v); }}\n'
            f'    Rewrites {{ CloseF . a:{T}, p:{T} | a # p |- "Close"(a, "LamF"(^x.p)) ~> {Done}; '
            f'RunM . x:{T} | marked(x) |- "CheckA"(x) ~> {Done}; }}'
        )
    if name == "K6_Collections":
        if bm.is_path_only:
            rw_col = (
                f'BagPathCong : if Xlhs ~>* Yrhs then "Bag"({{Xlhs, ...rest}}) ~> "Bag"({{Yrhs, ...rest}}); '
                f'GroupStep . rest:HashBag({T}) |- "Group"({{{A}, ...rest}}) ~> "Group"({{{B}, ...rest}}); '
            )
        else:
            rw_col = (
                f'BagCong : if Xlhs ~> Yrhs then "Bag"({{Xlhs, ...rest}}) ~> "Bag"({{Yrhs, ...rest}}); '
                f'GroupCong : if Xlhs ~> Yrhs then {{Xlhs, ...rest}} ~> {{Yrhs, ...rest}}; '
            )
        return (
            f'    Types {{ ColAns; }} Terms {{ ColDone . |- "cdone" : ColAns; '
            f'Bag . xs:HashBag({T}) |- "{{" xs sep(",") "}}" : ColAns; '
            f'ChkOk . xs:HashSet({T}) |- "chkok" "#{{" xs sep(",") "}}" : ColAns; '
            f'Group . xs:HashBag({T}) |- "[" xs sep(",") "]" : {T} ![bare]; }}\n'
            f'    Rewrites {{ {rw_col}'
            f'AllOk . xs:HashSet({T}) | forAll(xs, x, {ok}(x)) |- "ChkOk"(#{{...xs}}) ~> "ColDone"(); }}'
        )
    if name == "K7_ScopedHyp":
        return (
            f'    Judgments {{ hyp({T}); goal({T}); doneS(); proj({T}) -> ({T}); }}\n'
            f'    Inferences {{ UseH . x:{T} | hyp(x) |- goal(x); '
            f'ScopedU . | fresh n:{T} in {{ with hyp(n) in {{ goal(n) }} }} |- doneS(); '
            f'ProjT . x:{T} | {ok}(x) |- proj(x, {Tag_x}); }}'
        )
    if name == "K8_Inductives":
        return (
            f'    Inductives {{ Nat parameters () indices () : Type {{ Zero () : Nat; Succ (n : Nat) : Nat; }} '
            f'TagV parameters () indices (n : Nat) : Type {{ MkT (n : Nat) : TagV n; }} }}\n'
            f'    Judgments {{ view[n : Nat] -> [tv : TagV n]; scopedV(); }}\n'
            f'    Inferences {{ VZ[n : Nat] |- view(n, "MkT"(n)); '
            f'VF . | fresh n:Nat in {{ with view(n, "MkT"(n)) in {{ view(n, "MkT"(n)) }} }} |- scopedV(); }}'
        )
    if name == "K9_SortParams":
        return (
            f'    Types {{ BoxP(X); }} Terms {{ MkP[X] . x:X |- "mkp" x : BoxP(X); UnP[X] . b:BoxP(X) |- "unp" b : X; }}\n'
            f'    Rewrites {{ BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x; }}'
        )
    if name == "K10_ModuleExports":
        return (
            f'    Types {{ Port; }} Terms {{ Plug . x:{T} |- "plug" x : Port; EndP . |- "endp" : Port; }}\n'
            f'    Rewrites {{ PlugStep . x:{T} | {ok}(x) |- "Plug"(x) ~> "EndP"(); }}'
        )
    raise ValueError(name)


LAW1_EXTS = (
    "K1_Plain", "K2_HOBinder", "K3_EqForm", "K4_Rewrites", "K5_FreshApart",
    "K6_Collections", "K7_ScopedHyp", "K8_Inductives", "K9_SortParams", "K10_ModuleExports",
)


def run_law1_growth_base(binary: Path, work: Path, bm: BaseSpec, exts: tuple[str, ...]) -> SectionResult:
    res = SectionResult(f"law1_growth_{bm.name}")
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        f'(= (g:m) {bm.interpret})',
        '(= (g:id) (interpret (sorts) (operators) (judgments)))',
    ]
    for ext in exts:
        sd = ext_decl(ext, bm, False)
        td = ext_decl(ext, bm, True)
        if ext == "K10_ModuleExports":
            mod_text = f"""Module L1_{bm.name}_{ext} {{
  Theory S() {{\n{bm.src_body}\n  }}
  Theory T() {{\n{bm.tgt_body}\n  }}
  Theory ExtS(s:S) {{ s\n{sd}\n  }}
  Theory ExtT(t:T) {{ t\n{td}\n  }}
  Theory JS(s:S) {{ (s \\/ ExtS(s)) }}
  Theory JT(t:T) {{ (t \\/ ExtT(t)) }}
  Theory SR_Pre() {{ JS(S()) }}
  Theory TFR_Pre() {{ JT(T()) }}
  Theory SR() {{ SR_Pre() Exports {{ Port => Socket; }} Replacements {{ EndP => ClosedP . |- "closedp" : Socket; }} }}
  Theory TFR() {{ TFR_Pre() Exports {{ Port => Socket; }} Replacements {{ EndP => ClosedP . |- "closedp" : Socket; }} }}
  theory S()
}}
"""
        else:
            mod_text = f"""Module L1_{bm.name}_{ext} {{
  Theory S() {{\n{bm.src_body}\n  }}
  Theory T() {{\n{bm.tgt_body}\n  }}
  Theory SR() {{ S()\n{sd}\n  }}
  Theory TFR() {{ T()\n{td}\n  }}
  theory S()
}}
"""
        mp = work / f"L1_{bm.name}_{ext}.module"
        mp.write_text(mod_text)
        mf = json.dumps(str(mp))
        for mode in ("steps", "paths"):
            cmds.append(f'!(RES "{ext}:{mode}" (gslt:check-transform-map-in {mode} ({mf} "SR") ({mf} "TFR") LNil (g:m) ""))')
        cmds.append(
            f'!(RES "{ext}:cone" (gslt:check-transform-cone '
            f'(diagram (stages (stage {mf} "S") (stage {mf} "T") (stage {mf} "SR") (stage {mf} "TFR")) '
            f'(arrows (arrow (stage {mf} "S") (to (stage {mf} "T") (g:m))) '
            f'(arrow (stage {mf} "S") (to (stage {mf} "SR") (g:id))) '
            f'(arrow (stage {mf} "T") (to (stage {mf} "TFR") (g:id))) '
            f'(arrow (stage {mf} "SR") (to (stage {mf} "TFR") (g:m)))) '
            f'(cone (stage {mf} "TFR") (routes (word 0 2) (word 2) (word 3) (word)))) LNil 12000))'
        )
    drv = work / f"run_law1_{bm.name}.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))
    for ext in exts:
        for mode in bm.modes_ok:
            v = got.get(f"{ext}:{mode}", "<MISSING>")
            if is_approved(v):
                res.carried += 1
            else:
                res.failures.append(f"law1 {bm.name}+{ext} ({mode}): expected APPROVED, got {v[:180]}")
        for mode in bm.modes_no:
            v = got.get(f"{ext}:{mode}", "<MISSING>")
            if not is_approved(v):
                res.carried += 1
            else:
                res.failures.append(f"law1 {bm.name}+{ext} ({mode}): expected REFUSED, got APPROVED")
        cv = got.get(f"{ext}:cone", "<MISSING>")
        # An arrow of a diagram carries every proof of its source. Mark
        # asks for x /= A, which no longer holds of the merged operator.
        # The map can still carry the proofs that compare other values.
        if bm.merged and ext == "K5_FreshApart":
            expected = f'(TransportPending apartness-map ("Mark" "{bm.merged}"))'
            if cv.strip() == expected:
                res.pending += 1
            else:
                res.failures.append(f"law1 {bm.name}+{ext} (cone): expected {expected}, got {cv[:180]}")
        elif is_cone_ok(cv):
            res.carried += 1
        else:
            res.failures.append(f"law1 {bm.name}+{ext} (cone): expected cone-ok, got {cv[:180]}")
    return res


def run_law1_traps_noninj_and_xfails(binary: Path, work: Path, strict_xfail: bool) -> SectionResult:
    res = SectionResult("law1_traps_noninj_xfails")

    # 1. Closed-world traps (generalizing GenSrc -> GenAtA across with, fresh-in, forAll, fresh, /=, step)
    traps_mod = work / "L1_Traps.module"
    traps_mod.write_text('''Module L1Traps {
  Theory S1() { Types { T; } Terms { A . |- "a" : T; B . |- "b" : T; } Judgments { ok(T); body(T); done(T); }
    Inferences { OkA . |- ok("A"()); BodyA . |- body("A"()); Use . x:T | with ok(x) in { body(x) } |- done(x); } }
  Theory T1() { Types { T; } Terms { A . |- "a" : T; B . |- "b" : T; } Judgments { ok(T); body(T); done(T); }
    Inferences { OkA . |- ok("A"()); BodyA . |- body("A"()); UseA . | with ok("A"()) in { body("A"()) } |- done("A"()); } }
  Theory S2() { Types { T; } Terms { A . |- "a" : T; } Judgments { ok(T); body(T, T); done(T); }
    Inferences { Use . k:T | fresh n:T in { with ok(n) in { body(k, n) } } |- done(k); } }
  Theory T2() { Types { T; } Terms { A . |- "a" : T; } Judgments { ok(T); body(T, T); done(T); }
    Inferences { UseA . k:T | with ok("A"()) in { body(k, "A"()) } |- done(k); } }
  Theory S3() { Types { T; Ans; } Terms { A . |- "a" : T; B . |- "b" : T; Done . |- "done" : Ans; Chk . xs:HashSet(T) |- "chk" "#{" xs sep(",") "}" : Ans; }
    Judgments { ok[x : T]; } Inferences { OkA . |- ok("A"()); }
    Rewrites { Each . xs:HashSet(T) | forAll(xs, x, ok(x)) |- "Chk"(#{...xs}) ~> "Done"(); } }
  Theory T3() { Types { T; Ans; } Terms { A . |- "a" : T; B . |- "b" : T; Done . |- "done" : Ans; Chk . xs:HashSet(T) |- "chk" "#{" xs sep(",") "}" : Ans; }
    Judgments { ok[x : T]; notB[x : T]; } Inferences { OkA . |- ok("A"()); NotB . x:T | [T] x /= "B"() |- notB(x); }
    Rewrites { Each . xs:HashSet(T) | forAll(xs, x, notB(x)) |- "Chk"(#{...xs}) ~> "Done"(); } }
  Theory S4() { Types { T; } Terms { A . |- "a" : T; B . |- "b" : T; } Judgments { ok1(T); ok2(T); rel(T, T); }
    Inferences { O1A . |- ok1("A"()); O2B . |- ok2("B"()); Pair . x:T, y:T | ok1(x), ok2(y) |- rel(x, y); } }
  Theory T4() { Types { T; } Terms { A . |- "a" : T; B . |- "b" : T; } Judgments { ok1(T); ok2(T); rel(T, T); }
    Inferences { O1A . |- ok1("A"()); O2B . |- ok2("B"()); PairD . x:T, y:T | ok1(x), ok2(y), [T] x /= y |- rel(x, y); } }
  Theory S5() { Types { T; } Terms { A . |- "a" : T; } Judgments { h(T); k(T); body(T, T); res(); }
    Inferences { Use . | fresh x:T in { with h(x) in { fresh y:T in { with k(y) in { body(x, y) } } } } |- res(); } }
  Theory T5() { Types { T; } Terms { A . |- "a" : T; } Judgments { h(T); k(T); body(T, T); res(); }
    Inferences { UseBad . | fresh u:T in { fresh v:T in { with h(v) in { with k(v) in { body(u, v) } } } } |- res(); } }
  theory S1()
}
''')

    # 2. Non-injective dual law (approval survives growth; retained carries, collapsed pends/drops)
    ni_mod = work / "L1_NonInjDual.module"
    ni_mod.write_text('''Module L1NonInjDual {
  Theory S() { Types { Point; Ans; }
    Terms { A . |- "a" : Point; B . |- "b" : Point; C . |- "c" : Point; Left . |- "l" : Ans; Right . |- "r" : Ans; End . |- "e" : Ans; Done . |- "d" : Ans; }
    Rewrites { LeftCont . |- "Left"() ~> "End"(); } }
  Theory T() { Types { Point; Ans; }
    Terms { Q . |- "q" : Point; P . |- "p" : Point; Left . |- "l" : Ans; Right . |- "r" : Ans; End . |- "e" : Ans; Done . |- "d" : Ans; }
    Rewrites { LeftCont . |- "Left"() ~> "End"(); } }
  Theory SR() { S()
    Terms { CheckA . x:Point |- "chka" x : Ans; Fork . x:Point |- "fork" x : Ans; Wrap . ^a.body:[Point -> Ans] |- "wrap" body : Ans; Close . a:Point, p:Point |- "close" a p : Ans; }
    Judgments { marked(Point); under(Point); }
    Inferences { Mark . x:Point | [Point] x /= "A"() |- marked(x); Under . v:Point | fresh x:Point in { [Point] x /= v } |- under(v); }
    Rewrites {
      Beneath : if Xlhs ~> Yrhs then "Wrap"(^.Xlhs) ~> "Wrap"(^.Yrhs);
      RunMark . x:Point | marked(x) |- "CheckA"(x) ~> "Done"();
      ForkMarked . x:Point | marked(x) |- "Fork"(x) ~> "Left"();
      ForkAlways . x:Point |- "Fork"(x) ~> "Right"();
      RunFresh . a:Point, p:Point | a # p |- "Close"(a, p) ~> "Done"();
    } }
  Theory TFR() { T()
    Terms { CheckA . x:Point |- "chka" x : Ans; Fork . x:Point |- "fork" x : Ans; Wrap . ^a.body:[Point -> Ans] |- "wrap" body : Ans; Close . a:Point, p:Point |- "close" a p : Ans; }
    Judgments { marked(Point); under(Point); }
    Inferences { Mark . x:Point | [Point] x /= "Q"() |- marked(x); Under . v:Point | fresh x:Point in { [Point] x /= v } |- under(v); }
    Rewrites {
      Beneath : if Xlhs ~> Yrhs then "Wrap"(^.Xlhs) ~> "Wrap"(^.Yrhs);
      RunMark . x:Point | marked(x) |- "CheckA"(x) ~> "Done"();
      ForkMarked . x:Point | marked(x) |- "Fork"(x) ~> "Left"();
      ForkAlways . x:Point |- "Fork"(x) ~> "Right"();
      RunFresh . a:Point, p:Point | a # p |- "Close"(a, p) ~> "Done"();
    } }
  theory S()
}
''')

    # 3. Uniform path-premise module (StepToPath positive ~>* controls + inference negatives + Bug #3 xfails)
    pp_mod = work / "L1_PathPremises.module"
    pp_mod.write_text('''Module L1PathPremises {
  Theory BaseS() {
    Types { Term; Ans; }
    Terms { A . |- "a" : Term; B . |- "b" : Term; Done . |- "d" : Ans; Chk1 . x:Term |- "c1" x : Ans;
      ChkSet . xs:HashSet(Term) |- "cs" "#{" xs sep(",") "}" : Ans; EqL . x:Term |- "el" x : Ans; EqR . x:Term |- "er" x : Ans; }
    Rewrites { StepAB . |- "A"() ~> "B"(); } }
  Theory BaseT() {
    Types { Term; Ans; }
    Terms { A . |- "a" : Term; B . |- "b" : Term; Mid . |- "m" : Term; Done . |- "d" : Ans; Chk1 . x:Term |- "c1" x : Ans;
      ChkSet . xs:HashSet(Term) |- "cs" "#{" xs sep(",") "}" : Ans; EqL . x:Term |- "el" x : Ans; EqR . x:Term |- "er" x : Ans; }
    Rewrites { StepAM . |- "A"() ~> "Mid"(); StepMB . |- "Mid"() ~> "B"(); } }
  Theory S_Rw()      { BaseS() Rewrites { R1 . x:Term | x ~> "B"() |- "Chk1"(x) ~> "Done"(); } }
  Theory T_RwStep()  { BaseT() Rewrites { R1 . x:Term | x ~> "B"() |- "Chk1"(x) ~> "Done"(); } }
  Theory T_RwPath()  { BaseT() Rewrites { R1 . x:Term | x ~>* "B"() |- "Chk1"(x) ~> "Done"(); } }
  Theory S_FA()      { BaseS() Rewrites { R2 . xs:HashSet(Term) | forAll(xs, x, x ~> "B"()) |- "ChkSet"(#{...xs}) ~> "Done"(); } }
  Theory T_FAStep()  { BaseT() Rewrites { R2 . xs:HashSet(Term) | forAll(xs, x, x ~> "B"()) |- "ChkSet"(#{...xs}) ~> "Done"(); } }
  Theory T_FAPath()  { BaseT() Rewrites { R2 . xs:HashSet(Term) | forAll(xs, x, x ~>* "B"()) |- "ChkSet"(#{...xs}) ~> "Done"(); } }
  Theory S_Eq()      { BaseS() Equations { E1 . x:Term | x ~> "B"() |- "EqL"(x) = "EqR"(x); } }
  Theory T_EqStep()  { BaseT() Equations { E1 . x:Term | x ~> "B"() |- "EqL"(x) = "EqR"(x); } }
  Theory T_EqPath()  { BaseT() Equations { E1 . x:Term | x ~>* "B"() |- "EqL"(x) = "EqR"(x); } }
  Theory S_Inf()     { BaseS() Judgments { r(Term); } Inferences { I1 . x:Term | [Term] x ~> "B"() |- r(x); } }
  Theory T_InfStep() { BaseT() Judgments { r(Term); } Inferences { I1 . x:Term | [Term] x ~> "B"() |- r(x); } }
  Theory T_InfPath() { BaseT() Judgments { r(Term); } Inferences { I1 . x:Term | [Term] x ~>* "B"() |- r(x); } }
  theory BaseS()
}
''')

    # 4. Bug #1 (SortParams + bracket judgment ok[x : Term] -> silent empty)
    b1_mod = work / "L1_Bug1_SortParamsBracketJudg.module"
    b1_mod.write_text('''Module Bug1SortParamsBracketJudg {
  Theory WithBracketJudg() {
    Types { Term; BoxP(X); }
    Terms { A . |- "a" : Term; MkP[X] . x:X |- "mkp" x : BoxP(X); }
    Judgments { ok[x : Term]; }
    Inferences { OkA . |- ok("A"()); }
  }
  theory WithBracketJudg()
}
''')

    # 5. Bug #2 (Under-binder judgment-premise rewrite transport -> judgment-proof invalid)
    b2_mod = work / "L1_Bug2_UnderBinderJudg.module"
    b2_mod.write_text('''Module Bug2UnderBinderJudg {
  Theory S() {
    Types { T; }
    Terms { B . |- "b" : T; Done . |- "done" : T; Lam . ^x.body:[T -> T] |- "lam" body : T; Run . x:T |- "run" x : T; }
    Judgments { ok[x : T]; }
    Inferences { OkB . |- ok("B"()); }
    Rewrites { Beneath : if Xlhs ~> Yrhs then "Lam"(^.Xlhs) ~> "Lam"(^.Yrhs); Fire . x:T | ok(x) |- "Run"(x) ~> "Done"(); }
  }
  Theory T() {
    Types { T; }
    Terms { Q . |- "q" : T; Fin . |- "fin" : T; Lam . ^x.body:[T -> T] |- "lam" body : T; Run . x:T |- "run" x : T; }
    Judgments { good[x : T]; }
    Inferences { GoodQ . |- good("Q"()); }
    Rewrites { Beneath : if Xlhs ~> Yrhs then "Lam"(^.Xlhs) ~> "Lam"(^.Yrhs); Fire . x:T | good(x) |- "Run"(x) ~> "Fin"(); }
  }
  theory S()
}
''')

    tf, nf, pf, b1f, b2f = map(lambda p: json.dumps(str(p)), (traps_mod, ni_mod, pp_mod, b1_mod, b2_mod))
    ni_map = '(interpret (sorts) (operators ("A" "\\"Q\\"()") ("B" "\\"Q\\"()") ("C" "\\"P\\"()")) (judgments))'
    b2_map = '(interpret (sorts) (operators ("B" "\\"Q\\"()") ("Done" "\\"Fin\\"()")) (judgments ("ok" "good")))'
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        '(= (id:m) (interpret (sorts) (operators) (judgments)))',
    ]
    for i in range(1, 6):
        for mode in ("steps", "paths"):
            cmds.append(f'!(RES "trap:{i}:{mode}" (gslt:check-transform-map-in {mode} ({tf} "S{i}") ({tf} "T{i}") LNil (id:m) ""))')
    # NonInj approval + modals
    cmds.append(f'!(RES "ni:app:steps" (gslt:check-transform-map-in steps ({nf} "SR") ({nf} "TFR") LNil {ni_map} ""))')
    cmds.append(f'!(RES "ni:app:paths" (gslt:check-transform-map-in paths ({nf} "SR") ({nf} "TFR") LNil {ni_map} ""))')
    for mtag, st, tt, form in (
        ("chka_C_dia", '("CheckA" ("C"))', '("CheckA" ("P"))', "(dia top)"),
        ("chka_B_dia", '("CheckA" ("B"))', '("CheckA" ("Q"))', "(dia top)"),
        ("fork_C_dia2", '("Fork" ("C"))', '("Fork" ("P"))', "(dia (dia top))"),
        ("fork_B_dia2", '("Fork" ("B"))', '("Fork" ("Q"))', "(dia (dia top))"),
        ("chka_B_box", '("CheckA" ("B"))', '("CheckA" ("Q"))', "(box top)"),
        ("fork_B_box", '("Fork" ("B"))', '("Fork" ("Q"))', "(box top)"),
        ("close_fresh", '("Wrap" (lam ("Close" ^0 ("C"))))', '("Wrap" (lam ("Close" ^0 ("P"))))', "(dia top)"),
    ):
        cmds.append(
            f'!(let* (($s (gslt:observe-transform-modal declared (at (stage {nf} "SR") "Ans" {st}) {form} LNil 20000)) '
            f'($tr (gslt:transport-transform-modal (via (to (stage {nf} "TFR") {ni_map})) declared (at (stage {nf} "SR") "Ans" {st}) {form} $s LNil 20000)) '
            f'($d (gslt:observe-transform-modal declared (at (stage {nf} "TFR") "Ans" {tt}) {form} LNil 20000))) '
            f'(RES "ni:mod:{mtag}" (TRIPLE $s $tr $d)))'
        )
    # Path premises positive controls + inference neg + Bug #3 xfails
    for tag, src, tgt in (
        ("pp:pos:Rw", "S_Rw", "T_RwPath"),
        ("pp:pos:FA", "S_FA", "T_FAPath"),
        ("pp:pos:Eq", "S_Eq", "T_EqPath"),
        ("pp:pos:Inf", "S_Inf", "T_InfPath"),
        ("pp:neg:Inf", "S_Inf", "T_InfStep"),
        ("xf:bug3_rw", "S_Rw", "T_RwStep"),
        ("xf:bug3_fa", "S_FA", "T_FAStep"),
        ("xf:bug3_eq", "S_Eq", "T_EqStep"),
    ):
        cmds.append(f'!(RES "{tag}" (gslt:check-transform-map-in paths ({pf} "{src}") ({pf} "{tgt}") LNil (id:m) ""))')
    # Bug #1 xfail
    cmds.append(f'!(RES "xf:bug1" (collapse (gslt:compile-transform {b1f} "WithBracketJudg" LNil)))')
    # Bug #2 xfail (+ top-level control)
    cmds.append(
        f'!(let $s (gslt:observe-transform-modal declared (at (stage {b2f} "S") "T" ("Run" ("B"))) (dia top) LNil 15000) '
        f'(RES "b2:ctrl_top" (gslt:transport-transform-modal (via (to (stage {b2f} "T") {b2_map})) declared (at (stage {b2f} "S") "T" ("Run" ("B"))) (dia top) $s LNil 15000)))'
    )
    cmds.append(
        f'!(let $s (gslt:observe-transform-modal declared (at (stage {b2f} "S") "T" ("Lam" (lam ("Run" ("B"))))) (dia top) LNil 15000) '
        f'(RES "xf:bug2" (gslt:transport-transform-modal (via (to (stage {b2f} "T") {b2_map})) declared (at (stage {b2f} "S") "T" ("Lam" (lam ("Run" ("B"))))) (dia top) $s LNil 15000)))'
    )

    drv = work / "run_law1_extras.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))

    for i in range(1, 6):
        for mode in ("steps", "paths"):
            if not is_approved(got.get(f"trap:{i}:{mode}", "<MISSING>")):
                res.carried += 1
            else:
                res.failures.append(f"law1 closed-world trap {i} ({mode}) falsely approved!")
    for k in ("ni:app:steps", "ni:app:paths"):
        if is_approved(got.get(k, "<MISSING>")):
            res.carried += 1
        else:
            res.failures.append(f"law1 noninj {k} failed: {got.get(k, '')[:160]}")
    for mtag, kind in (
        ("chka_C_dia", "yes"), ("chka_B_dia", "pending"),
        ("fork_C_dia2", "yes"), ("fork_B_dia2", "pending"),
        ("chka_B_box", "box0"), ("fork_B_box", "box1"), ("close_fresh", "yes"),
    ):
        s, tr, d = unpack_triple(got[f"ni:mod:{mtag}"])
        sv, tv, dv = modal_verdict(s), modal_verdict(tr), modal_verdict(d)
        if tv in ("yes", "no") and tv != dv:
            res.failures.append(f"law1 noninj contradiction {mtag}: tr={tv} != dir={dv}")
        elif kind == "yes" and sv == tv == dv == "yes":
            res.carried += 1
        elif kind == "pending" and sv == "yes" and tv == "pending" and dv == "no":
            res.pending += 1
        elif kind == "box0" and tv == "yes" and "(coverage LNil)" in tr:
            res.carried += 1
        elif kind == "box1" and tv == "yes" and '("Right")' in tr and '("Left")' not in tr:
            res.carried += 1
        else:
            res.failures.append(f"law1 noninj {mtag}: unexpected sv={sv} tv={tv} dv={dv}")

    for k in ("pp:pos:Rw", "pp:pos:FA", "pp:pos:Eq", "pp:pos:Inf"):
        if is_approved(got.get(k, "<MISSING>")):
            res.carried += 1
        else:
            res.failures.append(f"law1 {k} failed: {got.get(k, '')[:160]}")
    if not is_approved(got.get("pp:neg:Inf", "<MISSING>")):
        res.carried += 1
    else:
        res.failures.append("law1 pp:neg:Inf falsely approved")
    if got.get("b2:ctrl_top", "").startswith("(modal yes "):
        res.carried += 1
    else:
        res.failures.append(f"law1 b2:ctrl_top failed: {got.get('b2:ctrl_top', '')[:160]}")

    # Hard regression assertions (formerly tracked bugs #1, #2, #3 — all fixed!)
    b1v = got.get("xf:bug1", "")
    if b1v.startswith("((Compiled "):
        res.carried += 1
    else:
        res.failures.append(f"law1 reg_bug1_sort_params_bracket_judgment failed: {b1v[:160]}")
    b2v = got.get("xf:bug2", "")
    if b2v.startswith("(modal yes "):
        res.carried += 1
    else:
        res.failures.append(f"law1 reg_bug2_under_binder_judgment_premise_transport failed: {b2v[:160]}")
    for k, bname in (
        ("xf:bug3_rw", "reg_bug3_paths_mode_one_step_premise_rw"),
        ("xf:bug3_fa", "reg_bug3_paths_mode_one_step_premise_forall"),
        ("xf:bug3_eq", "reg_bug3_paths_mode_one_step_premise_eq"),
    ):
        v = got.get(k, "")
        if not is_approved(v):
            res.carried += 1
        else:
            res.failures.append(f"law1 {bname}: falsely approved in paths mode")
    return res


def run_law1_persort_and_gaps(binary: Path, work: Path, full: bool, strict_xfail: bool) -> SectionResult:
    """7th GROWTH base map (per-type grades: T=paths, I=steps), BagCong lifting gap,
    and Cond.module equational soundness negative."""
    res = SectionResult("law1_persort_and_gaps")

    def track_xfail(name: str, passed: bool, detail: str):
        if passed:
            res.xfails.append((name, "XPASS"))
            res.carried += 1
        else:
            res.xfails.append((name, "XFAIL"))
            if strict_xfail:
                res.failures.append(f"STRICT-XFAIL {name}: {detail[:180]}")

    psg_sig = '''    Types { T; I; Ans; }
    Terms {
      A . |- "a" : T; Mid . |- "mid" : T; Yes . |- "yes" : T; Shift . x:T |- "shift" x : T;
      J . |- "j" : I; K . |- "k" : I; Q . |- "Q" : I; P . x:I |- "p" x : I;
      Done . |- "done" : Ans; Check . x:I |- "check" x : Ans;
    }
    Judgments { ok(I); }
    Inferences { OkJ . |- ok("J"()); }
    Rewrites {
      It . x:I | ok(x) |- "P"(x) ~> "Q"();
      Use . x:I | "P"(x) ~> "Q"() |- "Check"(x) ~> "Done"();
    }'''
    psg_s = psg_sig + '\n    Rewrites { Go . x:T |- "Shift"(x) ~> "Yes"(); }'
    psg_d = psg_sig + '\n    Rewrites { Go1 . x:T |- "Shift"(x) ~> "Mid"(); Go2 . |- "Mid"() ~> "Yes"(); }'

    psg_exts_core = (
        ("Base", "", "approve"),
        ("EqIT", '    Equations { SameI . |- "P"("K"()) = "P"("J"()); SameT . |- "Shift"("Yes"()) = "A"(); }', "approve"),
        ("VarSrcI", '    Rewrites { Extra . x:I | ok(x) |- x ~> "K"(); }', "approve"),
        ("ForAllStepI",
         '    Types { ColAns; } Terms { ColDone . |- "cdone" : ColAns; ChkS . xs:HashSet(I) |- "chks" "#{" xs sep(",") "}" : ColAns; }\n'
         '    Rewrites { AllStepI . xs:HashSet(I) | forAll(xs, x, x ~> "Q"()) |- "ChkS"(#{...xs}) ~> "ColDone"(); }', "approve"),
        ("ForAllStepT",
         '    Types { ColAns; } Terms { ColDone . |- "cdone" : ColAns; ChkST . xs:HashSet(T) |- "chkst" "#{" xs sep(",") "}" : ColAns; }\n'
         '    Rewrites { AllStepT . xs:HashSet(T) | forAll(xs, x, x ~> "Yes"()) |- "ChkST"(#{...xs}) ~> "ColDone"(); }', "refuse"),
        ("SortParamTypes",
         '    Types { BoxP(X); } Terms { MkP[X] . x:X |- "mkp" x : BoxP(X); UnP[X] . b:BoxP(X) |- "unp" b : X; }\n'
         '    Judgments { okBox[x : I]; } Inferences { OkBJ . |- okBox("J"()); }', "approve"),
        ("CongI", '    Rewrites { CgI : if before ~> after then "P"(before) ~> "P"(after); }', "approve"),
        ("CongT", '    Rewrites { CgT : if before ~> after then "Shift"(before) ~> "Shift"(after); }', "approve"),
        ("SortParamPolyRw",
         '    Types { BoxP(X); } Terms { MkP[X] . x:X |- "mkp" x : BoxP(X); UnP[X] . b:BoxP(X) |- "unp" b : X; }\n'
         '    Rewrites { BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x; }', "approve"),
    )
    psg_exts_extra = (
        ("HOBinder",
         '    Terms { Lam . ^x.body:[I -> I] |- "lam" body : I; App . f:I, v:I |- "app" f v : I; }\n'
         '    Rewrites { Beta . f:I -> I, v:I |- "App"("Lam"(^x.?f[x]), v) ~> ?f[v]; }', "approve"),
        ("FreshApart",
         '    Judgments { marked(I); } Inferences { Mark . x:I | [I] x /= "J"() |- marked(x); }\n'
         '    Terms { CheckA . x:I |- "chka" x : I; } Rewrites { RunM . x:I | marked(x) |- "CheckA"(x) ~> "Q"(); }', "approve"),
        ("ScopedHyp",
         '    Judgments { hyp(I); goal(I); doneS(); }\n'
         '    Inferences { UseH . x:I | hyp(x) |- goal(x); ScopedU . | fresh n:I in { with hyp(n) in { goal(n) } } |- doneS(); }', "approve"),
        ("Inductives",
         '    Inductives { Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; } '
         'TagV parameters () indices (n : Nat) : Type { MkT (n : Nat) : TagV n; } }\n'
         '    Judgments { view[n : Nat] -> [tv : TagV n]; } Inferences { VZ[n : Nat] |- view(n, "MkT"(n)); }', "approve"),
    )
    psg_exts = psg_exts_core + (psg_exts_extra if full else ())

    psg_mod = work / "L1_PerSortGrade.module"
    theories = [f'  Theory S() {{\n{psg_s}\n  }}', f'  Theory D() {{\n{psg_d}\n  }}']
    for ename, body, _ in psg_exts:
        if ename == "Base":
            continue
        theories.append(f'  Theory S_{ename}() {{ S()\n{body}\n  }}')
        theories.append(f'  Theory D_{ename}() {{ D()\n{body}\n  }}')
    psg_mod.write_text("Module L1PerSortGrade {\n" + "\n".join(theories) + "\n  theory S()\n}\n")

    # BagCong 1-step lifting under StepToPath (hard regression assertion)
    bag_mod = work / "L1_BagCongLift.module"
    bag_mod.write_text('''Module L1BagCongLift {
  Theory Sig() {
    Types { T; G; }
    Terms { A . |- "a" : T; Mid . |- "mid" : T; B . |- "b" : T; Bag . xs:HashBag(T) |- "{" xs sep(",") "}" : G; }
    Rewrites { BagCong : if Xlhs ~> Yrhs then "Bag"({Xlhs, ...rest}) ~> "Bag"({Yrhs, ...rest}); }
  }
  Theory S() { Sig() Rewrites { Go . |- "A"() ~> "B"(); } }
  Theory D() { Sig() Rewrites { Go1 . |- "A"() ~> "Mid"(); Go2 . |- "Mid"() ~> "B"(); } }
  theory S()
}
''')

    # GroupCong 1-step lifting under StepToPath for bare collection carrier (same lemma as BagCong; tracked gap)
    grp_mod = work / "L1_GroupCongLift.module"
    grp_mod.write_text('''Module L1GroupCongLift {
  Theory Sig() {
    Types { T; }
    Terms { A . |- "a" : T; Mid . |- "mid" : T; B . |- "b" : T; Group . xs:HashBag(T) |- "[" xs sep(",") "]" : T ![bare]; }
    Rewrites { GroupCong : if Xlhs ~> Yrhs then {Xlhs, ...rest} ~> {Yrhs, ...rest}; }
  }
  Theory S() { Sig() Rewrites { Go . |- "A"() ~> "B"(); } }
  Theory D() { Sig() Rewrites { Go1 . |- "A"() ~> "Mid"(); Go2 . |- "Mid"() ~> "B"(); } }
  theory S()
}
''')

    # Cond.module named soundness negative: Shift(B) = Hold(B) under internal=equational
    cond_mod = work / "L1_CondNegative.module"
    cond_mod.write_text('''Module L1CondNegative {
  Theory Sig() {
    Types { T; Ans; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; Mid . |- "mid" : T; Yes . |- "yes" : T; Done . |- "done" : Ans;
      Shift . x:T |- "shift" x : T; Hold . x:T |- "hold" x : T; Check . x:T |- "check" x : Ans;
    }
    Judgments { ok(T); }
    Inferences { OkA . |- ok("A"()); }
    Rewrites {
      Ho . x:T | ok(x) |- "Hold"(x) ~> "Yes"();
      Use . x:T | "Hold"(x) ~> "Yes"() |- "Check"(x) ~> "Done"();
    }
  }
  Theory S() { Sig() Rewrites { Go . x:T |- "Shift"(x) ~> "Yes"(); } }
  Theory D() { Sig() Rewrites { Go1 . x:T |- "Shift"(x) ~> "Mid"(); Go2 . |- "Mid"() ~> "Yes"(); } }
  Theory SEq() { S() Equations { Same . |- "Shift"("B"()) = "Hold"("B"()); } }
  Theory DEq() { D() Equations { Same . |- "Shift"("B"()) = "Hold"("B"()); } }
  theory S()
}
''')

    pf, bf, gf, cf = map(lambda p: json.dumps(str(p)), (psg_mod, bag_mod, grp_mod, cond_mod))
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        '(= (id:m) (interpret (sorts) (operators) (judgments)))',
        f'(= (cond:proves $n) (let (Ok (StageProgram $_ $_ $q)) (gslt:compile-probe-stage (stage {cf} $n) LNil) '
        '(let $r (gslt:run-stage-goal $q (prove "Ans" ("Check" ("B")) ~>* ("Done")) "internal=equational,budget=60000") '
        '(case $r ((((recorded $steps) (proof proved (work $_))) proved) '
        '(((proof absent (work $_))) absent) ($other $other))))))',
    ]
    for ename, _, _ in psg_exts:
        st, dt = ("S", "D") if ename == "Base" else (f"S_{ename}", f"D_{ename}")
        cmds.append(f'!(RES "psg:{ename}:paths" (gslt:check-transform-map-in paths ({pf} "{st}") ({pf} "{dt}") LNil (id:m) "internal=equational,budget=60000"))')
        cmds.append(f'!(RES "psg:{ename}:steps" (gslt:check-transform-map-in steps ({pf} "{st}") ({pf} "{dt}") LNil (id:m) "internal=equational,budget=60000"))')
    cmds.append(f'!(RES "gap:bagcong" (gslt:check-transform-map-in paths ({bf} "S") ({bf} "D") LNil (id:m) ""))')
    cmds.append(f'!(RES "gap:groupcong" (gslt:check-transform-map-in paths ({gf} "S") ({gf} "D") LNil (id:m) ""))')
    cmds.append(f'!(RES "cond:base" (gslt:check-transform-map-in paths ({cf} "S") ({cf} "D") LNil (id:m) "internal=equational,budget=60000"))')
    cmds.append(f'!(RES "cond:eq" (gslt:check-transform-map-in paths ({cf} "SEq") ({cf} "DEq") LNil (id:m) "internal=equational,budget=60000"))')
    cmds.append('!(RES "cond:src" (cond:proves "SEq"))')
    cmds.append('!(RES "cond:tgt" (cond:proves "DEq"))')

    drv = work / "run_law1_persort.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))

    for ename, _, exp in psg_exts:
        pv = got.get(f"psg:{ename}:paths", "<MISSING>")
        sv = got.get(f"psg:{ename}:steps", "<MISSING>")
        if not is_approved(sv):
            res.carried += 1
        else:
            res.failures.append(f"law1 PerSortGrade+{ename} (steps): falsely approved")
        if exp == "approve":
            if is_approved(pv):
                res.carried += 1
            else:
                res.failures.append(f"law1 PerSortGrade+{ename} (paths): lost approval -> {pv[:160]}")
        elif exp == "refuse":
            if not is_approved(pv):
                res.carried += 1
            else:
                res.failures.append(f"law1 PerSortGrade+{ename} (paths): falsely approved 1-step premise at paths-graded sort T")
        elif exp.startswith("gap:"):
            track_xfail(exp[4:], is_approved(pv), pv)

    bag_v = got.get("gap:bagcong", "<MISSING>")
    if is_approved(bag_v):
        res.carried += 1
    else:
        res.failures.append(f"law1 reg_bagcong_step_to_path_lifting failed: {bag_v[:180]}")
    grp_v = got.get("gap:groupcong", "<MISSING>")
    if is_approved(grp_v):
        res.carried += 1
    else:
        res.failures.append(f"law1 reg_groupcong_step_to_path_lifting failed: {grp_v[:180]}")

    # Cond.module semantic counterexample + named negative
    if got.get("cond:src") == "proved" and got.get("cond:tgt") == "absent":
        res.carried += 1
    else:
        res.failures.append(f"law1 Cond.module semantic counterexample unexpected: src={got.get('cond:src')} tgt={got.get('cond:tgt')}")
    if not is_approved(got.get("cond:eq", "")):
        res.carried += 1
    else:
        res.failures.append("law1 Cond.module SEq->DEq falsely approved despite Shift(B)=Hold(B) counterexample")
    if not is_approved(got.get("cond:base", "")):
        res.carried += 1
    else:
        res.failures.append("law1 neg_cond_module_head_refine_growth: approved S->D under internal=equational, then broken by Shift(B)=Hold(B)")
    return res


def run_family_modal_queries(binary: Path, work: Path) -> SectionResult:
    """Verify generic family modal queries (modal-at) across FIXED, OPEN, and COVERED laws."""
    res = SectionResult("family_modal_queries")
    mod = work / "FamilyModal_Core.module"
    mod.write_text('''Module FamilyModalCore {
  Theory S0() {
    Types { Term; Other; }
    Terms {
      A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term;
      D . |- "d" : Term; E . |- "e" : Term; U . |- "u" : Other;
    }
    Rewrites {
      AB . |- "A"() ~> "B"();
      AC . |- "A"() ~> "C"();
      EB . |- "E"() ~> "B"();
    }
  }
  Theory S1() { S0() Rewrites { EC . |- "E"() ~> "C"(); DB . |- "D"() ~> "B"(); } }
  Theory S2() { S1() Equations { EqCB . |- "C"() = "B"(); } }
  Theory CovBase() {
    Types { Term; }
    Terms { A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Stuck . |- "stuck" : Term; }
    Rewrites { AC . |- "A"() ~> "C"(); }
  }
  theory S0()
}
''')
    mf = json.dumps(str(mod))
    id_m = "(interpret (sorts) (operators) (judgments))"
    merge_loop = '(interpret (sorts) (operators ("B" "\\"C\\"()")) (judgments))'
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        f'(= (fm:s 0) (stage {mf} "S0"))',
        f'(= (fm:s 1) (stage {mf} "S1"))',
        f'(= (fm:s 2) (stage {mf} "S2"))',
        f'(= (fm:fix0) (fixed (diagram (stages (fm:s 0)) (arrows) (cone (fm:s 0) (routes (word))))))',
        f'(= (fm:fix2) (fixed (diagram (stages (fm:s 0) (fm:s 1) (fm:s 2)) '
        f'(arrows (arrow (fm:s 0) (to (fm:s 1) {id_m})) (arrow (fm:s 1) (to (fm:s 2) {id_m}))) '
        f'(cone (fm:s 2) (routes (word 0 1) (word 1) (word))))))',
        f'(= (fm:open $k) '
        f'(if (== $k 0) (some (diagram (stages (fm:s 0)) (arrows) (cone (fm:s 0) (routes (word))))) '
        f'(if (== $k 1) (some (diagram (stages (fm:s 0) (fm:s 1)) (arrows (arrow (fm:s 0) (to (fm:s 1) {id_m}))) (cone (fm:s 1) (routes (word 0) (word))))) '
        f'(if (== $k 2) (some (diagram (stages (fm:s 0) (fm:s 1) (fm:s 2)) (arrows (arrow (fm:s 0) (to (fm:s 1) {id_m})) (arrow (fm:s 1) (to (fm:s 2) {id_m}))) (cone (fm:s 2) (routes (word 0 1) (word 1) (word))))) none))))',
        f'(= (fm:covs) (stage {mf} "CovBase"))',
        f'(= (fm:cov) (fixed (fragment (stages (fm:covs)) (arrows (arrow (fm:covs) (to (fm:covs) {merge_loop}))) (indices) (cone (fm:covs) (routes (word))))))',
    ]
    # Fixed law checks (both signs against direct at S0 and S2)
    fixed_checks = [
        ("f0_not_box_B", "(fm:fix0)", "(fm:s 0)", '("A")', '(not (box (is (point "Term" ("B")))))', "yes"),
        ("f2_not_box_B", "(fm:fix2)", "(fm:s 2)", '("A")', '(not (box (is (point "Term" ("B")))))', "no"),
        ("f2_box_B", "(fm:fix2)", "(fm:s 2)", '("A")', '(box (is (point "Term" ("B"))))', "yes"),
    ]
    for tag, fam, tip, term, form, exp_sign in fixed_checks:
        for sign in ("yes", "no"):
            cmds.append(f'!(RES "{tag}:{sign}" (gslt:search-transform-family {fam} (modal-at declared (at (fm:s 0) "Term" {term}) {sign} {form}) LNil (rounds 0 0 20000)))')
    # A supplier can present the same maps today and split a step
    # tomorrow. Test each diamond locally, and again over precisely the
    # listed generators. Only the latter establishes the family claim.
    open_pos = [("op_C_eq_B", '("C")', "yes", '(is (point "Term" ("B")))')]
    diamonds = [
        ("op_A_dia_B", '("A")', "yes", '(dia (is (point "Term" ("B"))))'),
        ("op_A_or_r", '("A")', "yes", '(or (box (is (point "Term" ("B")))) (dia (is (point "Term" ("B")))))'),
        ("op_D_dia_B", '("D")', "yes", '(dia (is (point "Term" ("B"))))'),
    ]
    cmds.append(f'(= (fm:verified) (generated (arrows (arrow (fm:s 0) (to (fm:s 1) {id_m})) '
                f'(arrow (fm:s 1) (to (fm:s 2) {id_m})))))')
    for tag, term, sign, form in diamonds:
        goal = f"(modal-at declared (at (fm:s 0) \"Term\" {term}) {sign} {form})"
        for name, listing in [("local", "(some-stage fm:open)"), ("chain", "(fm:verified)")]:
            cmds.append(f'!(let* (($q {goal}) '
                        f'($r (gslt:search-transform-family {listing} $q LNil (rounds 0 3 20000)))) '
                        f'(RES "{name}_{tag}" (gslt:check-transform-family {listing} $q $r LNil 80000)))')
    open_wait = diamonds + [
        ("ow_A_no_box_B", '("A")', "no", '(box (is (point "Term" ("B"))))'),
        ("ow_A_not_box_B", '("A")', "yes", '(not (box (is (point "Term" ("B")))))'),
        ("ow_A_dia_not_B", '("A")', "yes", '(dia (not (is (point "Term" ("B")))))'),
        ("ow_A_diff_sort", '("A")', "no", '(is (point "Other" ("U")))'),
        ("ow_E_box_B", '("E")', "yes", '(box (is (point "Term" ("B"))))'),
        ("ow_D_no_dia", '("D")', "no", "(dia top)"),
    ]
    for tag, term, sign, form in open_pos + open_wait:
        cmds.append(f'!(RES "{tag}" (gslt:search-transform-family fm:open (modal-at declared (at (fm:s 0) "Term" {term}) {sign} {form}) LNil (rounds 0 3 20000)))')
    # Forged fixed-S0 receipt for hidden inequality refused on open chain
    cmds.append(
        '!(let* (($q (modal-at declared (at (fm:s 0) "Term" ("A")) no (box (is (point "Term" ("B")))))) '
        '($r (gslt:search-transform-family (fm:fix0) $q LNil (rounds 0 0 20000)))) '
        '(RES "forge_open" (gslt:check-transform-family fm:open $q $r LNil 20000)))'
    )
    # Covered non-sink authority: box(is C) succeeds, hidden inequality waits
    cmds.append('!(RES "cov_box_C" (gslt:search-transform-family (fm:cov) (modal-at declared (at (fm:covs) "Term" ("A")) yes (box (is (point "Term" ("C"))))) LNil (rounds 0 0 20000)))')
    cmds.append('!(RES "cov_wait_no_box_B" (gslt:search-transform-family (fm:cov) (modal-at declared (at (fm:covs) "Term" ("A")) no (box (is (point "Term" ("B"))))) LNil (rounds 0 0 20000)))')
    cmds.append('!(RES "cov_wait_no_dia_B" (gslt:search-transform-family (fm:cov) (modal-at declared (at (fm:covs) "Term" ("A")) no (dia (is (point "Term" ("B"))))) LNil (rounds 0 0 20000)))')

    drv = work / "run_family_modal.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))

    for tag, _, _, _, _, exp_sign in fixed_checks:
        for sign in ("yes", "no"):
            v = got.get(f"{tag}:{sign}", "<MISSING>")
            if sign == exp_sign:
                if v.startswith("(found "):
                    res.carried += 1
                else:
                    res.failures.append(f"family_modal {tag}:{sign}: expected found, got {v[:120]}")
            else:
                if v.startswith("(not-yet "):
                    res.carried += 1
                else:
                    res.failures.append(f"family_modal {tag}:{sign}: opposite sign falsely found: {v[:120]}")
    for tag, _, _, _ in diamonds:
        for mode in ("local", "chain"):
            v = got.get(f"{mode}_{tag}", "<MISSING>")
            if v.startswith("(Ok "):
                res.carried += 1
            else:
                res.failures.append(f"{mode} {tag}: expected a checked step, got {v[:120]}")
    for tag, _, _, _ in open_pos:
        v = got.get(tag, "<MISSING>")
        if v.startswith("(found "):
            res.carried += 1
        else:
            res.failures.append(f"family_modal {tag}: expected found on open chain, got {v[:120]}")
    for tag, _, _, _ in open_wait:
        v = got.get(tag, "<MISSING>")
        if v.startswith("(not-yet "):
            res.pending += 1
        else:
            res.failures.append(f"family_modal {tag}: expected not-yet on open chain, got {v[:120]}")
    if not got.get("forge_open", "").startswith("(Ok "):
        res.carried += 1
    else:
        res.failures.append("family_modal forge_open: forged fixed-S0 receipt accepted on open chain!")
    if got.get("cov_box_C", "").startswith("(found "):
        res.carried += 1
    else:
        res.failures.append(f"family_modal cov_box_C failed: {got.get('cov_box_C', '')[:120]}")
    for k in ("cov_wait_no_box_B", "cov_wait_no_dia_B"):
        v = got.get(k, "<MISSING>")
        if v.startswith("(not-yet "):
            res.pending += 1
        else:
            res.failures.append(f"family_modal {k}: covered authority falsely certified inequality: {v[:120]}")
    return res


# =============================================================================
# LAW 2: JOIN (Compatible joins across 10 kinds, shared, clashes & provenance)
# =============================================================================

LAW2_COMPAT = (
    ("K1_Plain",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Types { LeftS; } Terms { L1 . |- "l1" : LeftS; WrapL . x:Term |- "wl" x : LeftS; } Rewrites { StepL . |- "WrapL"("A"()) ~> "L1"(); }',
     'Types { RightS; } Terms { R1 . |- "r1" : RightS; WrapR . x:Term |- "wr" x : RightS; } Rewrites { StepR . |- "WrapR"("A"()) ~> "R1"(); }',
     ("Term", '("A")', "(dia top)"), ("LeftS", '("WrapL" ("A"))', "(dia top)"), ("RightS", '("WrapR" ("A"))', "(dia top)"), None),
    ("K2_HOBinder",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Terms { Lam1 . ^x.body:[Term -> Term] |- "lam1" body : Term; App1 . f:Term, v:Term |- "app1" f v : Term; } Rewrites { Beta1 . f:Term -> Term, v:Term |- "App1"("Lam1"(^x.?f[x]), v) ~> ?f[v]; }',
     'Terms { BiLam2 . ^[x,y].body:[Term -> Term -> Term] |- "bilam2" body : Term; BiApp2 . f:Term, u:Term, v:Term |- "biapp2" f u v : Term; } Rewrites { BiBeta2 . f:Term -> Term -> Term, u:Term, v:Term |- "BiApp2"("BiLam2"(^x.^y.?f[x,y]), u, v) ~> ?f[u,v]; }',
     ("Term", '("A")', "(dia top)"), ("Term", '("App1" ("Lam1" (lam ^0)) ("A"))', "(dia (dia top))"), ("Term", '("BiApp2" ("BiLam2" (lam (lam ^1))) ("A") ("B"))', "(dia (dia top))"), None),
    ("K3_EqForm",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Equations { EqCA . |- "C"() = "A"(); }',
     'Types { Aux; Idx; } Terms { LA . |- "la" : Aux; RA . |- "ra" : Aux; Here . |- "here" : Idx; } Judgments { auxEq(Aux, Aux) -> (Idx); } Formation { Aux : auxEq; } Inferences { LForm . |- auxEq("LA"(), "LA"(), "Here"()); RForm . |- auxEq("RA"(), "RA"(), "Here"()); } Equations { EqAux . |- "LA"() = "RA"(); } Rewrites { StepAux . |- "RA"() ~> "RA"(); }',
     ("Term", '("A")', "(dia top)"), ("Term", '("C")', "(dia top)"), ("Aux", '("RA")', "(dia top)"), None),
    ("K4_Rewrites",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; C . |- "c" : Term; Done . |- "done" : Term; } Judgments { ok[x : Term]; } Inferences { OkA . |- ok("A"()); } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Terms { Run1 . x:Term |- "run1" x : Term; } Rewrites { StepBC . |- "B"() ~> "C"(); RunOk . x:Term | ok(x) |- "Run1"(x) ~> "Done"(); }',
     'Terms { Hold2 . x:Term |- "hold2" x : Term; } Rewrites { StepCD . |- "C"() ~> "Done"(); HoldCong . x:Term, y:Term | x ~> y |- "Hold2"(x) ~> "Hold2"(y); }',
     ("Term", '("A")', "(dia top)"), ("Term", '("Run1" ("A"))', "(dia top)"), ("Term", '("Hold2" ("A"))', "(dia top)"), ("Term", '("Hold2" ("A"))', "(dia (dia (dia top)))")),
    ("K5_FreshApart",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; Done . |- "done" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Terms { D . |- "d" : Term; Wrap1 . ^a.body:[Term -> Term] |- "wrap1" body : Term; Close1 . a:Term, p:Term |- "close1" a p : Term; } Rewrites { Beneath1 : if Xlhs ~> Yrhs then "Wrap1"(^.Xlhs) ~> "Wrap1"(^.Yrhs); FreshStep . a:Term, p:Term | a # p |- "Close1"(a, p) ~> "Done"(); }',
     'Terms { Check2 . x:Term |- "chk2" x : Term; } Judgments { marked(Term); } Inferences { MarkNotA . x:Term | [Term] x /= "A"() |- marked(x); } Rewrites { RunMarked . x:Term | marked(x) |- "Check2"(x) ~> "Done"(); }',
     ("Term", '("A")', "(dia top)"), ("Term", '("Wrap1" (lam ("Close1" ^0 ("B"))))', "(dia top)"), ("Term", '("Check2" ("B"))', "(dia top)"), ("Term", '("Check2" ("D"))', "(dia top)")),
    ("K6_Collections",
     'Types { Term; Ans; } Terms { A . |- "a" : Term; B . |- "b" : Term; Done . |- "done" : Ans; } Judgments { ok[x : Term]; } Inferences { OkA . |- ok("A"()); } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Terms { ChkSet . xs:HashSet(Term) |- "chkset" "#{" xs sep(",") "}" : Ans; } Rewrites { AllOk . xs:HashSet(Term) | forAll(xs, x, ok(x)) |- "ChkSet"(#{...xs}) ~> "Done"(); }',
     'Terms { Group . xs:HashBag(Term) |- "{" xs sep(",") "}" : Term ![bare]; } Inferences { OkB . |- ok("B"()); } Rewrites { GroupCong : if Xlhs ~> Yrhs then {Xlhs, ...rest} ~> {Yrhs, ...rest}; }',
     ("Term", '("A")', "(dia top)"), ("Ans", '("ChkSet" ("A"))', "(dia top)"), ("Term", '("Group" ("A"))', "(dia top)"), ("Ans", '("ChkSet" ("A") ("B"))', "(dia top)")),
    ("K7_ScopedHyp",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; Done . |- "done" : Term; } Judgments { hyp(Term); body(Term); } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Terms { Go1 . |- "go1" : Term; } Judgments { done1(); } Inferences { Scoped . | fresh n:Term in { with hyp(n) in { body(n) } } |- done1(); } Rewrites { Fire1 . | done1() |- "Go1"() ~> "Done"(); }',
     'Terms { Go2 . |- "go2" : Term; } Inferences { Unlock . x:Term | hyp(x) |- body(x); } Rewrites { Fire2 . |- "Go2"() ~> "Done"(); }',
     ("Term", '("A")', "(dia top)"), None, ("Term", '("Go2")', "(dia top)"), ("Term", '("Go1")', "(dia top)")),
    ("K8_Inductives",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; } Inductives { Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; } } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Inductives { Tag1 parameters () indices (n : Nat) : Type { MkTag1 (n : Nat) : Tag1 n; } } Terms { Run1 . |- "run1" : Term; } Judgments { has1[n : Nat] -> [t : Tag1 n]; } Inferences { H1[n : Nat] |- has1(n, "MkTag1"(n)); } Rewrites { Fire1 . | has1("Zero"(), "MkTag1"("Zero"())) |- "Run1"() ~> "B"(); }',
     'Inductives { Tag2 parameters () indices (n : Nat) : Type { MkTag2 (n : Nat) : Tag2 n; } } Terms { Run2 . |- "run2" : Term; } Judgments { has2[n : Nat] -> [t : Tag2 n]; } Inferences { H2[n : Nat] |- has2(n, "MkTag2"(n)); } Rewrites { Fire2 . | has2("Zero"(), "MkTag2"("Zero"())) |- "Run2"() ~> "B"(); }',
     ("Term", '("A")', "(dia top)"), ("Term", '("Run1")', "(dia top)"), ("Term", '("Run2")', "(dia top)"), None),
    ("K9_SortParams",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     'Types { Box1(X); } Terms { Mk1[X] . x:X |- "mk1" x : Box1(X); Un1[X] . b:Box1(X) |- "un1" b : X; } Rewrites { Beta1[X] . x:X |- "Un1"("Mk1"(x)) ~> x; }',
     'Types { Box2(X); } Terms { Mk2[X] . x:X |- "mk2" x : Box2(X); Un2[X] . b:Box2(X) |- "un2" b : X; } Rewrites { Beta2[X] . x:X |- "Un2"("Mk2"(x)) ~> x; }',
     ("Term", '("A")', "(dia top)"), ("Term", '("Un1" ("Term") ("Mk1" ("Term") ("A")))', "(dia (dia top))"), ("Term", '("Un2" ("Term") ("Mk2" ("Term") ("A")))', "(dia (dia top))"), None),
    ("K10_ExportsRepl",
     'Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; } Rewrites { BaseStep . |- "A"() ~> "B"(); }',
     "", "",
     ("Term", '("A")', "(dia top)"), ("Socket1", '("Plug1" ("A"))', "(dia top)"), ("Socket2", '("Plug2" ("A"))', "(dia top)"), None),
)


def run_law2_join(binary: Path, work: Path, full: bool) -> SectionResult:
    res = SectionResult("law2_join")
    selected = LAW2_COMPAT if full else tuple(c for c in LAW2_COMPAT if c[0] in ("K2_HOBinder", "K5_FreshApart", "K6_Collections", "K7_ScopedHyp", "K8_Inductives", "K9_SortParams", "K10_ExportsRepl"))
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        '(= (j:id) (interpret (sorts) (operators) (judgments)))',
    ]
    for cid, base_b, e1_b, e2_b, s_m, e1_m, e2_m, cr_m in selected:
        mp = work / f"L2_{cid}.module"
        if cid == "K10_ExportsRepl":
            mp.write_text(f"""Module L2_{cid} {{
  Theory S() {{ {base_b} }}
  Theory E1_P(s:S) {{ s Types {{ Port1; }} Terms {{ Plug1 . x:Term |- "p1" x : Port1; End1 . |- "e1" : Port1; }} Rewrites {{ St1 . |- "Plug1"("A"()) ~> "End1"(); }} }}
  Theory E1(s:S) {{ E1_P(s) Exports {{ Port1 => Socket1; }} Replacements {{ End1 => Closed1 . |- "c1" : Socket1; }} }}
  Theory E2_P(s:S) {{ s Types {{ Port2; }} Terms {{ Plug2 . x:Term |- "p2" x : Port2; End2 . |- "e2" : Port2; }} Rewrites {{ St2 . |- "Plug2"("A"()) ~> "End2"(); }} }}
  Theory E2(s:S) {{ E2_P(s) Exports {{ Port2 => Socket2; }} Replacements {{ End2 => Closed2 . |- "c2" : Socket2; }} }}
  Theory JLR_F(s:S) {{ (E1(s) \\/ E2(s)) }} Theory JRL_F(s:S) {{ (E2(s) \\/ E1(s)) }}
  Theory E1_I() {{ E1(S()) }} Theory E2_I() {{ E2(S()) }} Theory JLR() {{ JLR_F(S()) }} Theory JRL() {{ JRL_F(S()) }}
  theory JLR()
}}
""")
        else:
            mp.write_text(f"""Module L2_{cid} {{
  Theory S() {{ {base_b} }}
  Theory E1(s:S) {{ s {e1_b} }}
  Theory E2(s:S) {{ s {e2_b} }}
  Theory JLR_F(s:S) {{ (E1(s) \\/ E2(s)) }} Theory JRL_F(s:S) {{ (E2(s) \\/ E1(s)) }}
  Theory E1_I() {{ E1(S()) }} Theory E2_I() {{ E2(S()) }} Theory JLR() {{ JLR_F(S()) }} Theory JRL() {{ JRL_F(S()) }}
  theory JLR()
}}
""")
        mf = json.dumps(str(mp))
        cmds.extend([
            f'!(RES "{cid}:sym" (gslt:check-transform-map-in steps ({mf} "JLR") ({mf} "JRL") LNil (j:id) ""))',
            f'!(RES "{cid}:sym2" (gslt:check-transform-map-in steps ({mf} "JRL") ({mf} "JLR") LNil (j:id) ""))',
            f'!(RES "{cid}:cone" (gslt:check-transform-cone (diagram (stages (stage {mf} "S") (stage {mf} "E1_I") (stage {mf} "E2_I") (stage {mf} "JLR")) '
            f'(arrows (arrow (stage {mf} "S") (to (stage {mf} "E1_I") (j:id))) (arrow (stage {mf} "S") (to (stage {mf} "E2_I") (j:id))) '
            f'(arrow (stage {mf} "E1_I") (to (stage {mf} "JLR") (j:id))) (arrow (stage {mf} "E2_I") (to (stage {mf} "JLR") (j:id)))) '
            f'(cone (stage {mf} "JLR") (routes (word 0 2) (word 2) (word 3) (word)))) LNil 15000))',
            f'!(RES "{cid}:cmp" (gslt:compare-transform-maps '
            f'(along (diagram (stages (stage {mf} "S")) (arrows) (cone (stage {mf} "S") (routes (word)))) (legs (via (to (stage {mf} "E1_I") (j:id)) (to (stage {mf} "JLR") (j:id)))) (diagram (stages (stage {mf} "JLR")) (arrows) (cone (stage {mf} "JLR") (routes (word))))) '
            f'(along (diagram (stages (stage {mf} "S")) (arrows) (cone (stage {mf} "S") (routes (word)))) (legs (via (to (stage {mf} "E2_I") (j:id)) (to (stage {mf} "JLR") (j:id)))) (diagram (stages (stage {mf} "JLR")) (arrows) (cone (stage {mf} "JLR") (routes (word))))) LNil 15000))',
        ])
        if e1_m:
            s1, t1, f1 = e1_m
            cmds.append(f'!(let $p (gslt:observe-transform-modal declared (at (stage {mf} "E1_I") "{s1}" {t1}) {f1} LNil 20000) (RES "{cid}:e1" (gslt:transport-transform-modal (via (to (stage {mf} "JLR") (j:id))) declared (at (stage {mf} "E1_I") "{s1}" {t1}) {f1} $p LNil 20000)))')
        if e2_m:
            s2, t2, f2 = e2_m
            cmds.append(f'!(let $p (gslt:observe-transform-modal declared (at (stage {mf} "E2_I") "{s2}" {t2}) {f2} LNil 20000) (RES "{cid}:e2" (gslt:transport-transform-modal (via (to (stage {mf} "JLR") (j:id))) declared (at (stage {mf} "E2_I") "{s2}" {t2}) {f2} $p LNil 20000)))')
        if cr_m:
            sc, tc, fc = cr_m
            cmds.append(f'!(RES "{cid}:cross" (gslt:observe-transform-modal declared (at (stage {mf} "JLR") "{sc}" {tc}) {fc} LNil 20000))')

    # Shared additions + Referable-name clashes + Origin provenance
    clash_mod = work / "L2_SharedClashesProv.module"
    clash_mod.write_text(r'''Module L2SharedClashesProv {
  Theory S() { Types { T; U; } Terms { A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; } Rewrites { Base . |- "A"() ~> "B"(); } }
  Theory SelfF(s:S) { (s \/ s) } Theory Self() { SelfF(S()) }
  Theory Sh(s:S) { s Terms { ShOp . x:T |- "shop" x : T; } Rewrites { ShStep . |- "ShOp"("A"()) ~> "B"(); } }
  Theory Sh1(sh:Sh) { sh Terms { L . |- "l" : T; } } Theory Sh2(sh:Sh) { sh Terms { R . |- "r" : T; } }
  Theory ShJ_F(sh:Sh) { (Sh1(sh) \/ Sh2(sh)) } Theory ShJ() { ShJ_F(Sh(S())) }

  -- Referable-name clashes (must refuse naming the symbol!)
  Theory COp1(s:S) { s Terms { DupOp . |- "o1" : T; } } Theory COp2(s:S) { s Terms { DupOp . |- "o2" : U; } }
  Theory COpF(s:S) { (COp1(s) \/ COp2(s)) } Theory COp() { COpF(S()) }
  Theory CSrt1(s:S) { s Types { DupS; } } Theory CSrt2(s:S) { s Types { DupS(X); } }
  Theory CSrtF(s:S) { (CSrt1(s) \/ CSrt2(s)) } Theory CSrt() { CSrtF(S()) }
  Theory CJudg1(s:S) { s Judgments { dupJ(T); } } Theory CJudg2(s:S) { s Judgments { dupJ(T, T); } }
  Theory CJudgF(s:S) { (CJudg1(s) \/ CJudg2(s)) } Theory CJudg() { CJudgF(S()) }
  Theory CExp1P(s:S) { s Types { P1; } Terms { K1 . |- "k1" : P1; } } Theory CExp1(s:S) { CExp1P(s) Exports { P1 => CommonS; } }
  Theory CExp2P(s:S) { s Types { P2; } Terms { K2 . |- "k2" : P2; } } Theory CExp2(s:S) { CExp2P(s) Exports { P2 => CommonS; } }
  Theory CExpF(s:S) { (CExp1(s) \/ CExp2(s)) } Theory CExp() { CExpF(S()) }
  Theory CRepl1P(s:S) { s Terms { K1 . |- "k1" : T; } } Theory CRepl1(s:S) { CRepl1P(s) Replacements { K1 => CommonO . |- "c1" : T; } }
  Theory CRepl2P(s:S) { s Terms { K2 . |- "k2" : T; } } Theory CRepl2(s:S) { CRepl2P(s) Replacements { K2 => CommonO . |- "c2" : T; } }
  Theory CReplF(s:S) { (CRepl1(s) \/ CRepl2(s)) } Theory CRepl() { CReplF(S()) }

  -- Origin-disambiguated rewrite labels (both survive; proof names exact origin!)
  Theory Prov1(s:S) { s Rewrites { DupRw . |- "B"() ~> "C"(); } }
  Theory Prov2(s:S) { s Rewrites { DupRw . |- "B"() ~> "A"(); } }
  Theory Prov1I() { Prov1(S()) } Theory Prov2I() { Prov2(S()) }
  Theory ProvJF(s:S) { (Prov1(s) \/ Prov2(s)) } Theory ProvJ() { ProvJF(S()) }
  theory S()
}
''')
    cf = json.dumps(str(clash_mod))
    for name in ("Self", "ShJ", "COp", "CSrt", "CJudg", "CExp", "CRepl"):
        cmds.append(f'!(RES "sc:{name}" (case (gslt:compile-transform {cf} "{name}" LNil) (((Compiled $r $f $t) (ok $r $f)) ($e $e))))')
    cmds.append(
        f'!(let* (($p1 (gslt:observe-transform-modal declared (at (stage {cf} "Prov1I") "T" ("B")) (dia (is (point "T" ("C")))) LNil 15000)) '
        f'($t1 (gslt:transport-transform-modal (via (to (stage {cf} "ProvJ") (j:id))) declared (at (stage {cf} "Prov1I") "T" ("B")) (dia (is (point "T" ("C")))) $p1 LNil 15000)) '
        f'($p2 (gslt:observe-transform-modal declared (at (stage {cf} "Prov2I") "T" ("B")) (dia (is (point "T" ("A")))) LNil 15000)) '
        f'($t2 (gslt:transport-transform-modal (via (to (stage {cf} "ProvJ") (j:id))) declared (at (stage {cf} "Prov2I") "T" ("B")) (dia (is (point "T" ("A")))) $p2 LNil 15000))) '
        f'(superpose ((RES "prov:t1" $t1) (RES "prov:t2" $t2))))'
    )

    drv = work / "run_law2.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))
    for cid, _, _, _, _, e1_m, e2_m, cr_m in selected:
        for k, fn in ((f"{cid}:sym", is_approved), (f"{cid}:sym2", is_approved), (f"{cid}:cone", is_cone_ok), (f"{cid}:cmp", is_same_action)):
            if fn(got.get(k, "")):
                res.carried += 1
            else:
                res.failures.append(f"law2 {k} failed: {got.get(k, '')[:160]}")
        for suffix, present in (("e1", e1_m), ("e2", e2_m), ("cross", cr_m)):
            if present:
                if got.get(f"{cid}:{suffix}", "").startswith("(modal yes "):
                    res.carried += 1
                else:
                    res.failures.append(f"law2 {cid}:{suffix} failed: {got.get(f'{cid}:{suffix}', '')[:160]}")
    for ok_n in ("Self", "ShJ"):
        if got.get(f"sc:{ok_n}", "").startswith("(ok "):
            res.carried += 1
        else:
            res.failures.append(f"law2 shared {ok_n} failed: {got.get(f'sc:{ok_n}', '')[:160]}")
    for cl_n, tok in (("COp", "DupOp"), ("CSrt", "DupS"), ("CJudg", "dupJ"), ("CExp", "CommonS"), ("CRepl", "CommonO")):
        v = got.get(f"sc:{cl_n}", "")
        if "collide" in v and tok in v:
            res.carried += 1
        else:
            res.failures.append(f"law2 clash {cl_n} expected collision naming {tok}, got: {v[:160]}")
    t1, t2 = got.get("prov:t1", ""), got.get("prov:t2", "")
    m1 = re.search(r'"(@DupRw@\d+:rewrite)"', t1)
    m2 = re.search(r'"(@DupRw@\d+:rewrite)"', t2)
    if t1.startswith("(modal yes ") and t2.startswith("(modal yes ") and m1 and m2 and m1.group(1) != m2.group(1):
        res.carried += 2
    else:
        res.failures.append(f"law2 provenance mismatch: t1={t1[:120]} t2={t2[:120]}")
    return res


# =============================================================================
# LAW 3: STAGES (Monotone + Non-Monotone chains + open chains + forged receipts)
# =============================================================================

LAW3_CHAINS = (
    ("K1_Plain",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Rewrites { Break . |- "A"() ~> "W"(); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("A")', '("B")', '("Z")', '("W")', True),
    ("K3_EqForm",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; Trap . |- "trap" : Term; } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); STrap . |- "Trap"() ~> "W"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Equations { EqAT . |- "A"() = "Trap"(); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("A")', '("B")', '("Z")', '("W")', True),
    ("K5_FreshApart",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; Chk . x:Term |- "chk" x : Term; } Judgments { marked(Term); } Rewrites { SA . |- "Chk"("A"()) ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); BreakM . x:Term | marked(x) |- "Chk"(x) ~> "W"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Inferences { MarkNotB . x:Term | [Term] x /= "B"() |- marked(x); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("Chk" ("A"))', '("B")', '("Z")', '("W")', False),
    ("K6_Collections",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; Chk . xs:HashSet(Term) |- "chk" "#{" xs sep(",") "}" : Term; } Judgments { ok[x : Term]; } Rewrites { SA . |- "Chk"(#{"A"()}) ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); AllBreak . xs:HashSet(Term) | forAll(xs, x, ok(x)) |- "Chk"(#{...xs}) ~> "W"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Inferences { OkA . |- ok("A"()); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("Chk" ("A"))', '("B")', '("Z")', '("W")', False),
    ("K7_ScopedHyp",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Judgments { hyp(Term); body(Term); gate(); } Inferences { Scoped . | fresh n:Term in { with hyp(n) in { body(n) } } |- gate(); } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); BreakG . | gate() |- "A"() ~> "W"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Inferences { Unlock . x:Term | hyp(x) |- body(x); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("A")', '("B")', '("Z")', '("W")', False),
    ("K8_Inductives",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Inductives { Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; } TagV parameters () indices (n : Nat) : Type { MkT (n : Nat) : TagV n; } } Judgments { view[n : Nat] -> [v : TagV n]; } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); BreakI . | view("Zero"(), "MkT"("Zero"())) |- "A"() ~> "W"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Inferences { MkV[n : Nat] |- view(n, "MkT"(n)); } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("A")', '("B")', '("Z")', '("W")', False),
    ("K9_SortParams",
     'Theory S0() { Types { Term; BoxP(X); } Terms { B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; MkP[X] . x:X |- "mkp" x : BoxP(X); UnP[X] . b:BoxP(X) |- "unp" b : X; } Rewrites { SA . |- "UnP"("MkP"("W"())) ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_Break(s:S1) { s Rewrites { BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x; } } '
     'Theory S2_Quiet(s:S1) { s Terms { Idle . |- "idle" : Term; } }',
     "Term", '("UnP" ("Term") ("MkP" ("Term") ("W")))', '("B")', '("Z")', '("W")', False),
    ("K10_ExportsRepl",
     'Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); } } '
     'Theory S1(s:S0) { s Terms { M1 . |- "m1" : Term; } } '
     'Theory S2_BPre(s:S1) { s Rewrites { Break . |- "A"() ~> "W"(); } } '
     'Theory S2_Break(s:S1) { S2_BPre(s) Exports { Term => Val; } Replacements { Z => Fin . |- "fin" : Val; } } '
     'Theory S2_Quiet(s:S1) { s Exports { Term => Val; } Replacements { Z => Fin . |- "fin" : Val; } }',
     "Term", '("A")', '("B")', '("Z")', '("W")', True),
)


def run_law3_stages(binary: Path, work: Path, full: bool) -> SectionResult:
    res = SectionResult("law3_stages")
    selected = LAW3_CHAINS if full else tuple(c for c in LAW3_CHAINS if c[0] in ("K1_Plain", "K5_FreshApart", "K6_Collections", "K8_Inductives", "K10_ExportsRepl"))
    cmds = [
        f'!(import! &self {json.dumps(str(LIB_IND))})',
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
    ]
    for cid, body, sort, a_t, b_t, z_t, w_t, cert_nullary in selected:
        mp = work / f"L3_{cid}.module"
        mp.write_text(f"Module L3_{cid} {{\n  {body}\n  theory S0()\n}}\n")
        mf = json.dumps(str(mp))
        s2_sort = "Val" if cid == "K10_ExportsRepl" else sort
        p = cid.lower()
        cmds.extend([
            f'(= ({p}:s0) (stage {mf} "S0"))',
            f'(= ({p}:s1) (stage {mf} ("S1" "S0")))',
            f'(= ({p}:sb) (stage {mf} ("S2_Break" ("S1" "S0"))))',
            f'(= ({p}:sq) (stage {mf} ("S2_Quiet" ("S1" "S0"))))',
            f'(= ({p}:eb $k) (if (== $k 0) (some (arrow ({p}:s0) (grow "S1"))) (if (== $k 1) (some (arrow ({p}:s1) (grow "S2_Break"))) none)))',
            f'(= ({p}:f $k) (if (== $k 0) (fragment (stages ({p}:s0)) {p}:eb (indices) (cone ({p}:s0) (routes (word)))) (if (== $k 1) (fragment (stages ({p}:s0)) {p}:eb (indices) (cone ({p}:s1) (routes (word 0)))) (fragment (stages ({p}:s0)) {p}:eb (indices) (cone ({p}:sb) (routes (word 0 1)))))))',
            f'(= ({p}:off $k) (some ({p}:f $k)))',
            f'(= ({p}:cb) (diagram (stages ({p}:s0) ({p}:s1) ({p}:sb)) (arrows (arrow ({p}:s0) (grow "S1")) (arrow ({p}:s1) (grow "S2_Break"))) (cone ({p}:sb) (routes (word 0 1) (word 1) (word)))))',
            f'(= ({p}:cq) (diagram (stages ({p}:s0) ({p}:s1) ({p}:sq)) (arrows (arrow ({p}:s0) (grow "S1")) (arrow ({p}:s1) (grow "S2_Quiet"))) (cone ({p}:sq) (routes (word 0 1) (word 1) (word)))))',
            f'(= ({p}:reach) (observe declared reach (at ({p}:s0) "{sort}" {a_t}) (at ({p}:s0) "{sort}" {w_t})))',
            f'(= ({p}:beh) (observe declared behavior (at ({p}:s0) "{sort}" {a_t}) (at ({p}:s0) "{sort}" {b_t})))',
            f'(= ({p}:cov) (cover declared presentation ({p}:s0) (points (point "{sort}" {a_t}) (point "{sort}" {z_t}))))',
            # Monotone: absent early, found at S2_Break (rank 3 = stage 2, depth 0)
            f'!(RES "{cid}:reach_early" (gslt:search-transform-family {p}:off ({p}:reach) LNil (rounds 0 1 12000)))',
            f'!(RES "{cid}:reach_found" (gslt:search-transform-family {p}:off ({p}:reach) LNil (rounds 0 3 20000)))',
            # Non-monotone: open = pending, forged early S0 refused, terminal quiet = yes, terminal break = pending
            f'!(RES "{cid}:open_beh" (gslt:search-transform-family {p}:off ({p}:beh) LNil (rounds 0 0 10000)))',
            f'!(let $r0 (gslt:inspect-transform-image ({p}:f 0) ({p}:beh) LNil 12000) '
            f'(superpose ((RES "{cid}:forged_open" (gslt:check-transform-family {p}:off ({p}:beh) $r0 LNil 12000)) '
            f'(RES "{cid}:forged_term" (gslt:check-transform-family (fixed ({p}:cb)) ({p}:beh) $r0 LNil 12000)))))',
            f'!(RES "{cid}:term_b_beh" (gslt:search-transform-family (fixed ({p}:cb)) ({p}:beh) LNil (rounds 0 0 15000)))',
            f'!(RES "{cid}:term_q_beh" (gslt:search-transform-family (fixed ({p}:cq)) ({p}:beh) LNil (rounds 0 0 15000)))',
            f'!(RES "{cid}:term_q_cov" (gslt:search-transform-family (fixed ({p}:cq)) ({p}:cov) LNil (rounds 0 0 15000)))',
            # Stagewise (box (not (dia top))): S0=yes, S2_Break=no, tr_break != yes, tr_quiet = yes
            f'!(let* (($m0 (gslt:observe-transform-modal declared (at ({p}:s0) "{sort}" {a_t}) (box (not (dia top))) LNil 18000)) '
            f'($mb (gslt:observe-transform-modal declared (at ({p}:sb) "{s2_sort}" {a_t}) (box (not (dia top))) LNil 18000)) '
            f'($trb (gslt:transport-transform-modal (via (grow "S1") (grow "S2_Break")) declared (at ({p}:s0) "{sort}" {a_t}) (box (not (dia top))) $m0 LNil 20000)) '
            f'($trq (gslt:transport-transform-modal (via (grow "S1") (grow "S2_Quiet")) declared (at ({p}:s0) "{sort}" {a_t}) (box (not (dia top))) $m0 LNil 20000))) '
            f'(superpose ((RES "{cid}:box0" $m0) (RES "{cid}:boxb" $mb) (RES "{cid}:trb" $trb) (RES "{cid}:trq" $trq))))',
        ])

    drv = work / "run_law3.metta"
    drv.write_text("\n".join(cmds) + "\n")
    got = parse_tagged(run_cetta(binary, drv))
    for cid, *_ in selected:
        checks = [
            (f"{cid}:reach_early", lambda v: v.startswith("(not-yet "), "pending"),
            (f"{cid}:reach_found", lambda v: v.startswith("(found "), "carried"),
            (f"{cid}:open_beh", lambda v: v.startswith("(not-yet "), "pending"),
            (f"{cid}:forged_open", lambda v: v.startswith("(gslt:invalid "), "carried"),
            (f"{cid}:forged_term", lambda v: v.startswith("(gslt:invalid "), "carried"),
            (f"{cid}:term_b_beh", lambda v: not v.startswith("(found "), "pending"),
            (f"{cid}:term_q_beh", lambda v: v.startswith("(found "), "carried"),
            (f"{cid}:term_q_cov", lambda v: v.startswith("(found "), "carried"),
            (f"{cid}:box0", lambda v: v.startswith("(modal yes "), "carried"),
            (f"{cid}:boxb", lambda v: v.startswith("(modal no "), "carried"),
            (f"{cid}:trb", lambda v: not v.startswith("(modal yes "), "pending"),
            (f"{cid}:trq", lambda v: v.startswith("(modal yes "), "carried"),
        ]
        for k, fn, st in checks:
            v = got.get(k, "<MISSING>")
            if fn(v):
                if st == "carried":
                    res.carried += 1
                else:
                    res.pending += 1
            else:
                res.failures.append(f"law3 {k} failed: {v[:180]}")
    return res


# =============================================================================
# LAW 4: CHOICE OF STAGE (Alt reps, renumbering, cofinal skipping, cross-family)
# =============================================================================

def run_law4_cross_family(binary: Path, work: Path, full: bool) -> SectionResult:
    res = SectionResult("law4_cross_family")
    cf_mod = work / "L4_CrossFamily.module"
    cf_mod.write_text('''Module L4CrossFamily {
  Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; Done . |- "done" : Term; Tag . x:Term |- "tag" x : Term; Run . x:Term |- "run" x : Term; } Judgments { ok[x : Term]; marked(Term); } }
  Theory S1(s:S0) { s Inferences { Mark . x:Term | [Term] x /= "A"() |- marked(x); } Rewrites { StepAB . |- "A"() ~> "B"(); RunM . x:Term | marked(x) |- "Run"(x) ~> "Tag"(x); } }
  Theory S2(s:S1) { s Inferences { OkB . |- ok("B"()); } Rewrites { Fin . x:Term | ok(x) |- "Tag"(x) ~> "Done"(); } }
  Theory T0() { Types { Val; } Terms { P . |- "p" : Val; Q . |- "q" : Val; Fin . |- "fin" : Val; Box . x:Val |- "box" x : Val; Wrap . x:Val |- "wrap" x : Val; Run . x:Val |- "run" x : Val; } Judgments { good[x : Val]; flag(Val); } }
  Theory T1(t:T0) { t Inferences { Flag . x:Val | [Val] x /= "P"() |- flag(x); } Rewrites { StepPQ . |- "P"() ~> "Q"(); RunF . x:Val | flag(x) |- "Run"(x) ~> "Wrap"("Box"(x)); } }
  Theory T2(t:T1) { t Inferences { GoodQ . |- good("Q"()); } Rewrites { Fin . x:Val | good(x) |- "Wrap"("Box"(x)) ~> "Fin"(); } }
  Theory T3(t:T2) { t Terms { Extra . |- "extra" : Val; } }
  theory S0()
}
''')
    cff = json.dumps(str(cf_mod))
    f_map = '(interpret (sorts ("Term" "Val")) (operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()") ("Done" "\\"Fin\\"()") ("Tag" "\\"Wrap\\"(\\"Box\\"(x))")) (judgments ("ok" "good") ("marked" "flag")))'
    extra_full = (
        '\n!(RES "cf:cmp_em" (gslt:compare-transform-maps (c:F_early) (c:F_mixed) LNil 20000))'
        '\n!(RES "cf:ans_m" (gslt:search-transform-family (fixed (c:F_mixed)) (c:q) LNil (rounds 0 0 25000)))'
    ) if full else ""
    drv = work / "run_law4_cf.metta"
    drv.write_text(f'''!(import! &self {json.dumps(str(LIB_IND))})
(= (c:id) (interpret (sorts) (operators) (judgments)))
(= (c:m) {f_map})
(= (c:s 0) (stage-at 0 (stage {cff} "S0")))
(= (c:s 1) (stage-at 1 (stage {cff} ("S1" "S0"))))
(= (c:s 2) (stage-at 2 (stage {cff} ("S2" ("S1" "S0")))))
(= (c:sr 0) (stage-at 17 (stage {cff} "S0")))
(= (c:sr 1) (stage-at 42 (stage {cff} ("S1" "S0"))))
(= (c:sr 2) (stage-at 99 (stage {cff} ("S2" ("S1" "S0")))))
(= (c:t 0) (stage-at 0 (stage {cff} "T0")))
(= (c:t 1) (stage-at 1 (stage {cff} ("T1" "T0"))))
(= (c:t 2) (stage-at 2 (stage {cff} ("T2" ("T1" "T0")))))
(= (c:t 3) (stage-at 3 (stage {cff} ("T3" ("T2" ("T1" "T0"))))))
(= (c:D) (diagram (stages (c:s 0) (c:s 1) (c:s 2)) (arrows (arrow (c:s 0) (to (c:s 1) (extend "S1"))) (arrow (c:s 1) (to (c:s 2) (extend "S2")))) (cone (c:s 2) (routes (word 0 1) (word 1) (word)))))
(= (c:D_ren) (diagram (stages (c:sr 2) (c:sr 0) (c:sr 1)) (arrows (arrow (c:sr 1) (to (c:sr 2) (extend "S2"))) (arrow (c:sr 0) (to (c:sr 1) (extend "S1")))) (cone (c:sr 2) (routes (word) (word 1 0) (word 0)))))
(= (c:E) (diagram (stages (c:t 0) (c:t 1) (c:t 2) (c:t 3)) (arrows (arrow (c:t 0) (to (c:t 1) (extend "T1"))) (arrow (c:t 1) (to (c:t 2) (extend "T2"))) (arrow (c:t 2) (to (c:t 3) (extend "T3")))) (cone (c:t 3) (routes (word 0 1 2) (word 1 2) (word 2) (word)))))
(= (c:E_skip) (diagram (stages (c:t 0) (c:t 2) (c:t 3)) (arrows (arrow (c:t 0) (to (c:t 2) (c:id))) (arrow (c:t 2) (to (c:t 3) (extend "T3")))) (cone (c:t 3) (routes (word 0 1) (word 1) (word)))))
(= (c:F_early) (along (c:D) (legs (via (to (c:t 0) (c:m))) (via (to (c:t 1) (c:m))) (via (to (c:t 2) (c:m)))) (c:E)))
(= (c:F_late)  (along (c:D) (legs (via (to (c:t 1) (c:m))) (via (to (c:t 2) (c:m))) (via (to (c:t 3) (c:m)))) (c:E)))
(= (c:F_mixed) (along (c:D) (legs (via (to (c:t 2) (c:m))) (via (to (c:t 1) (c:m))) (via (to (c:t 3) (c:m)))) (c:E)))
(= (c:F_skip)  (along (c:D_ren) (legs (via (to (c:t 3) (c:m))) (via (to (c:t 0) (c:m))) (via (to (c:t 2) (c:m)))) (c:E_skip)))
!(RES "cf:cmp_el" (gslt:compare-transform-maps (c:F_early) (c:F_late) LNil 20000))
!(RES "cf:cone_sk" (gslt:check-transform-cone (c:F_skip) LNil 20000))
(= (c:q)   (observe declared reach (at (c:s 0) "Term" ("Run" ("B"))) (at (c:s 0) "Term" ("Done"))))
(= (c:qr)  (observe declared reach (at (c:sr 0) "Term" ("Run" ("B"))) (at (c:sr 0) "Term" ("Done"))))
!(RES "cf:ans_e" (gslt:search-transform-family (fixed (c:F_early)) (c:q) LNil (rounds 0 0 25000)))
!(RES "cf:ans_l" (gslt:search-transform-family (fixed (c:F_late))  (c:q) LNil (rounds 0 0 25000)))
!(RES "cf:ans_s" (gslt:search-transform-family (fixed (c:F_skip))  (c:qr) LNil (rounds 0 0 25000))){extra_full}
''')
    got = parse_tagged(run_cetta(binary, drv))
    checks = [
        ("cf:cmp_el", is_same_action), ("cf:cone_sk", is_cone_ok),
        ("cf:ans_e", lambda v: v.startswith("(found ")),
        ("cf:ans_l", lambda v: v.startswith("(found ")),
        ("cf:ans_s", lambda v: v.startswith("(found ")),
    ]
    if full:
        checks.extend([("cf:cmp_em", is_same_action), ("cf:ans_m", lambda v: v.startswith("(found "))])
    for k, fn in checks:
        v = got.get(k, "<MISSING>")
        if fn(v):
            res.carried += 1
        else:
            res.failures.append(f"law4 {k} failed: {v[:180]}")
    return res


def run_law4_cofinal_skip(binary: Path, work: Path) -> SectionResult:
    res = SectionResult("law4_cofinal_skip")
    sk_mod = work / "L4_CofinalSkip.module"
    sk_mod.write_text('''Module L4CofinalSkip {
  Theory S0() { Types { Term; } Terms { A . |- "a" : Term; B . |- "b" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Rewrites { SA . |- "A"() ~> "Z"(); SB . |- "B"() ~> "Z"(); SW . |- "W"() ~> "Z"(); } }
  Theory Q1(s:S0) { s Terms { I1 . |- "i1" : Term; } } Theory Q2(s:Q1) { s Terms { I2 . |- "i2" : Term; } }
  Theory Q3(s:Q2) { s Terms { I3 . |- "i3" : Term; } } Theory Q4(s:Q3) { s Terms { I4 . |- "i4" : Term; } }
  Theory B1(s:S0) { s Rewrites { Break . |- "A"() ~> "W"(); } }
  Theory B2(s:B1) { s Terms { J2 . |- "j2" : Term; } } Theory B3(s:B2) { s Terms { J3 . |- "j3" : Term; } } Theory B4(s:B3) { s Terms { J4 . |- "j4" : Term; } }
  Theory NegT() { Types { Term; } Terms { P . |- "p" : Term; Q . |- "q" : Term; W . |- "w" : Term; Z . |- "z" : Term; } Rewrites { SP . |- "P"() ~> "Z"(); SQ . |- "Q"() ~> "Z"(); SW . |- "W"() ~> "Z"(); } }
  theory S0()
}
''')
    skf = json.dumps(str(sk_mod))
    drv = work / "run_law4_skip.metta"
    drv.write_text(f'''!(import! &self {json.dumps(str(LIB_IND))})
(= (c:id) (interpret (sorts) (operators) (judgments)))
(= (k:s0) (stage-at 0 (stage {skf} "S0")))
(= (k:q1) (stage-at 1 (stage {skf} ("Q1" "S0"))))
(= (k:q2) (stage-at 2 (stage {skf} ("Q2" ("Q1" "S0")))))
(= (k:q3) (stage-at 3 (stage {skf} ("Q3" ("Q2" ("Q1" "S0"))))))
(= (k:q4) (stage-at 4 (stage {skf} ("Q4" ("Q3" ("Q2" ("Q1" "S0")))))))
(= (k:b1) (stage-at 1 (stage {skf} ("B1" "S0"))))
(= (k:b2) (stage-at 2 (stage {skf} ("B2" ("B1" "S0")))))
(= (k:b3) (stage-at 3 (stage {skf} ("B3" ("B2" ("B1" "S0"))))))
(= (k:b4) (stage-at 4 (stage {skf} ("B4" ("B3" ("B2" ("B1" "S0")))))))
(= (k:nt) (stage-at 10 (stage {skf} "NegT")))
(= (k:qfull) (diagram (stages (k:s0) (k:q1) (k:q2) (k:q3) (k:q4)) (arrows (arrow (k:s0) (to (k:q1) (extend "Q1"))) (arrow (k:q1) (to (k:q2) (extend "Q2"))) (arrow (k:q2) (to (k:q3) (extend "Q3"))) (arrow (k:q3) (to (k:q4) (extend "Q4")))) (cone (k:q4) (routes (word 0 1 2 3) (word 1 2 3) (word 2 3) (word 3) (word)))))
(= (k:qskip) (diagram (stages (k:s0) (k:q2) (k:q4)) (arrows (arrow (k:s0) (to (k:q2) (c:id))) (arrow (k:q2) (to (k:q4) (c:id)))) (cone (k:q4) (routes (word 0 1) (word 1) (word)))))
(= (k:bfull) (diagram (stages (k:s0) (k:b1) (k:b2) (k:b3) (k:b4)) (arrows (arrow (k:s0) (to (k:b1) (extend "B1"))) (arrow (k:b1) (to (k:b2) (extend "B2"))) (arrow (k:b2) (to (k:b3) (extend "B3"))) (arrow (k:b3) (to (k:b4) (extend "B4")))) (cone (k:b4) (routes (word 0 1 2 3) (word 1 2 3) (word 2 3) (word 3) (word)))))
(= (k:bskip) (diagram (stages (k:s0) (k:b2) (k:b4)) (arrows (arrow (k:s0) (to (k:b2) (c:id))) (arrow (k:b2) (to (k:b4) (c:id)))) (cone (k:b4) (routes (word 0 1) (word 1) (word)))))
(= (k:emb) (along (k:qskip) (legs (via) (via) (via)) (k:qfull)))
(= (k:cmp) (along (k:qfull) (legs (via) (via (to (k:q2) (extend "Q2"))) (via) (via (to (k:q4) (extend "Q4"))) (via)) (k:qskip)))
(= (k:ids) (along (k:qskip) (legs (via) (via) (via)) (k:qskip)))
(= (k:idf) (along (k:qfull) (legs (via) (via) (via) (via) (via)) (k:qfull)))
!(RES "sk:rt_s" (gslt:compare-transform-maps (then-map (k:emb) (k:cmp)) (k:ids) LNil 20000))
!(RES "sk:rt_f" (gslt:compare-transform-maps (then-map (k:cmp) (k:emb)) (k:idf) LNil 20000))
(= (k:beh) (observe declared behavior (at (k:s0) "Term" ("A")) (at (k:s0) "Term" ("B"))))
(= (k:cov) (cover declared presentation (k:s0) (points (point "Term" ("A")) (point "Term" ("Z")))))
!(RES "sk:q_full_b" (gslt:search-transform-family (fixed (k:qfull)) (k:beh) LNil (rounds 0 0 15000)))
!(RES "sk:q_skip_b" (gslt:search-transform-family (fixed (k:qskip)) (k:beh) LNil (rounds 0 0 15000)))
!(RES "sk:q_skip_c" (gslt:search-transform-family (fixed (k:qskip)) (k:cov) LNil (rounds 0 0 15000)))
!(RES "sk:b_full_b" (gslt:search-transform-family (fixed (k:bfull)) (k:beh) LNil (rounds 0 0 15000)))
!(RES "sk:b_skip_b" (gslt:search-transform-family (fixed (k:bskip)) (k:beh) LNil (rounds 0 0 15000)))
!(RES "sk:b_skip_c" (gslt:search-transform-family (fixed (k:bskip)) (k:cov) LNil (rounds 0 0 15000)))
(= (k:m1) (interpret (sorts) (operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()")) (judgments)))
(= (k:m2) (interpret (sorts) (operators ("A" "\\"Q\\"()") ("B" "\\"P\\"()")) (judgments)))
(= (k:o0) (diagram (stages (k:s0)) (arrows) (cone (k:s0) (routes (word)))))
(= (k:on) (diagram (stages (k:nt)) (arrows) (cone (k:nt) (routes (word)))))
!(RES "neg:diff" (gslt:compare-transform-maps (along (k:o0) (legs (via (to (k:nt) (k:m1)))) (k:on)) (along (k:o0) (legs (via (to (k:nt) (k:m2)))) (k:on)) LNil 12000))
''')
    got = parse_tagged(run_cetta(binary, drv))
    for k, fn, st in (
        ("sk:rt_s", is_same_action, "carried"),
        ("sk:rt_f", is_same_action, "carried"),
        ("sk:q_full_b", lambda v: v.startswith("(found "), "carried"),
        ("sk:q_skip_b", lambda v: v.startswith("(found "), "carried"),
        ("sk:q_skip_c", lambda v: v.startswith("(found "), "carried"),
        ("sk:b_full_b", lambda v: not v.startswith("(found "), "pending"),
        ("sk:b_skip_b", lambda v: not v.startswith("(found "), "pending"),
        ("sk:b_skip_c", lambda v: not v.startswith("(found "), "pending"),
        ("neg:diff", lambda v: v.startswith("(gslt:invalid "), "carried"),
    ):
        v = got.get(k, "<MISSING>")
        if fn(v):
            if st == "carried":
                res.carried += 1
            else:
                res.pending += 1
        else:
            res.failures.append(f"law4 {k} failed: {v[:180]}")
    return res


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--full", action="store_true", help="Run full 10-kind x 4-law matrix")
    parser.add_argument("--jobs", type=int, default=4, help="Worker parallelism")
    parser.add_argument("--only", default=None, help="Regex matching section names")
    parser.add_argument("--strict-xfail", action="store_true", help="Fail if any known XFAIL still fails")
    args = parser.parse_args()

    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    only_re = re.compile(args.only) if args.only else None
    t0 = time.perf_counter()

    # In default mode (<60s), split Law 1's 10 kinds cleanly across all 6 base maps so EVERY kind & EVERY base map runs!
    default_ext_slices = {
        "Id": ("K1_Plain", "K9_SortParams"),
        "Rename": ("K2_HOBinder", "K6_Collections"),
        "Derived": ("K3_EqForm", "K8_Inductives"),
        "NonInj": ("K5_FreshApart", "K10_ModuleExports"),
        "StepToPath": ("K4_Rewrites",),
        "ScopedHyp": ("K7_ScopedHyp",),
    }

    # Schedule heavier sections FIRST so all 4 workers finish concurrently well under 60s!
    tasks = []
    for sec_name, fn, fn_args in (
        ("law4_cross_family", run_law4_cross_family, (binary, work, args.full)),
        ("law4_cofinal_skip", run_law4_cofinal_skip, (binary, work)),
        ("law2_join", run_law2_join, (binary, work, args.full)),
        ("law3_stages", run_law3_stages, (binary, work, args.full)),
        ("law1_traps_noninj_xfails", run_law1_traps_noninj_and_xfails, (binary, work, args.strict_xfail)),
        ("law1_persort_and_gaps", run_law1_persort_and_gaps, (binary, work, args.full, args.strict_xfail)),
        ("family_modal_queries", run_family_modal_queries, (binary, work)),
    ):
        if not only_re or only_re.search(sec_name):
            tasks.append((sec_name, fn, fn_args))
    for bm in LAW1_BASES:
        sec_name = f"law1_growth_{bm.name}"
        if not only_re or only_re.search(sec_name):
            exts = LAW1_EXTS if args.full else default_ext_slices[bm.name]
            tasks.append((sec_name, run_law1_growth_base, (binary, work, bm, exts)))

    results: list[SectionResult] = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = [pool.submit(fn, *fargs) for _, fn, fargs in tasks]
        for f in futs:
            results.append(f.result())

    total_c = sum(r.carried for r in results)
    total_p = sum(r.pending for r in results)
    all_fails = [msg for r in results for msg in r.failures]
    all_xfails = [xf for r in results for xf in r.xfails]
    dt = time.perf_counter() - t0

    print(f"Ind(GSLT) family laws ({'full' if args.full else 'default'}, {dt:.1f}s):")
    for r in results:
        print(f"  {r.name:28s}: carried={r.carried:3d}, pending={r.pending:2d}, fail={len(r.failures)}")
    if all_xfails:
        print("  Known open-bug probes:")
        for bname, st in all_xfails:
            print(f"    [{st}] {bname}")
    print(f"  Total: carried={total_c}, pending={total_p}, failures={len(all_fails)}")

    if all_fails:
        print(f"\nFAILED ({len(all_fails)} issue(s)):")
        for msg in all_fails:
            print(f"  - {msg}")
        return 1
    print("All Ind(GSLT) four-law checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
