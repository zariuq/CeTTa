#!/usr/bin/env python3
r"""Independent differential fuzzer for extended ergonomic GSLT layers.

Covers four extended-layer families beyond the base language matrix:
  Family A (ind): Indexed Inductives (1-index and 2-index), dependent judgments
    (relational and functional), dependent inferences, dependent rewrites and
    equations, polymorphic SortParams instantiated at plain and indexed sorts,
    and strict `(successors refused)` / `(proof refused)` checks on ill-indexed
    queries.
  Family B (join): Theory joins (`Ext1(Base) \/ Ext2(Base)`) and symmetric
    joins, cross-branch paths, shared rewrite-label disambiguation, RefCalc on
    the merged union spec, mutual JLR <-> JRL map approval, and negative
    referable-name clash refusals (sort/op/judgment/export/replacement).
  Family C (er): Exports (sort renaming plus downstream refusal of renamed-away
    sorts) and Replacements (operator renaming and argument swapping), verified
    against the AST-transformed spec and bidirectional flat-theory maps.
  Family D (comb): Inductives + SortParams + \/ + Exports + Replacements
    composed in one module DAG.

Usage:
  python3 tests/tcalc/calculator/random_layers.py --ind 50 --join 50 --er 50 --comb 50 --seed 2030 --jobs 4
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from calculator.language import (
    Sort, SortVar, SortApp, CollSort,
    PlainParam, BinderParam, CollParam, CtorSpec,
    Term, BV, FN, Lam, CollTerm, Con,
    Pat, PVar, PBV, PLam, PCon, PCollLit, PSubst, PHoasApp,
    Premise, StepPrem, PathPrem, FreshPrem, ForAllPrem, JudgPrem, FreshWithPrem,
    JudgDecl, InferSpec, EqSpec, RwSpec, CongSpec, LangSpec,
)
from calculator.printer import (
    print_module, _print_theory_body, _parse_sexpr,
)
from calculator.compare import (
    LIB_MODAL, LIB_TRANSFORM, get_cetta, set_cetta,
    run_tcalc, parse_successors, compare_language,
)
from calculator.random_languages import gen_random_lang_p2


# =============================================================================
# SHARED CETTA HELPERS
# =============================================================================

def run_metta(cmds: list[str], work: Path, stem: str, timeout: int = 90) -> dict[str, str]:
    drv = work / f"{stem}.metta"
    drv.write_text("\n".join(cmds) + "\n")
    proc = subprocess.run([str(get_cetta()), str(drv)], capture_output=True, text=True, timeout=timeout)
    if proc.returncode != 0:
        raise RuntimeError(f"cetta rc={proc.returncode}: {(proc.stderr or proc.stdout)[:300]}")
    out: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "') and s.endswith(")"):
            q2 = s.index('"', 6)
            out[s[6:q2]] = s[q2 + 2 : -1].strip()
    return out


def compile_named_theory(mod_path: Path, theory_name: str, work: Path, stem: str) -> tuple[bool, str]:
    tc_p = work / f"{stem}.tcalc"
    drv_p = work / f"{stem}_comp.metta"
    drv_p.write_text(
        f'!(import! &self {json.dumps(str(LIB_TRANSFORM))})\n'
        f'!(let $c (gslt:compile-transform {json.dumps(str(mod_path))} {json.dumps(theory_name)} LNil)\n'
        f'  (case $c (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(tc_p))} $t) (println! (OK $r $f))))\n'
        f'            ($e (println! (ERR $e))))))\n'
    )
    proc = subprocess.run([str(get_cetta()), str(drv_p)], capture_output=True, text=True, timeout=60)
    if proc.returncode != 0 or "(OK " not in proc.stdout or not tc_p.exists():
        return False, (proc.stdout + proc.stderr).strip()[:320]
    return True, tc_p.read_text()


def parse_batch_queries(lines: list[str], pred: str) -> list[tuple[str, list[str]]]:
    """Parse batched (query pred ...) / (derive pred ...) outputs into [(status, [ans_payloads])]."""
    results: list[tuple[str, list[str]]] = []
    cur_ans: list[str] = []
    ans_pfx = f"(answer {pred} "
    q_pfx = f"(queried {pred} "
    for line in lines:
        if line.startswith(ans_pfx):
            ev_idx = line.find(" (evidence ")
            payload = line[len(ans_pfx):ev_idx].strip() if ev_idx != -1 else line[len(ans_pfx):-1].strip()
            cur_ans.append(payload)
        elif line.startswith(q_pfx):
            st = line[len(q_pfx):-1].strip()
            results.append((st, cur_ans if st == "answered" else []))
            cur_ans = []
    return results


# =============================================================================
# FAMILY A: INDEPENDENT INDUCTIVE + SORTPARAMS ORACLE & GENERATOR
# =============================================================================

def ind_term_to_tcalc(t: tuple, sort_suffix: str) -> str:
    op = t[0]
    if op in ("MkP", "UnP"):
        s_str = ind_sort_to_tcalc(t[1], sort_suffix)
        arg_str = ind_term_to_tcalc(t[2], sort_suffix)
        return f'("{op}" {s_str} {arg_str})'
    if len(t) == 1:
        return f'("{op}")'
    return f'("{op}" ' + " ".join(ind_term_to_tcalc(a, sort_suffix) for a in t[1:]) + ")"


def ind_sort_to_tcalc(s: tuple, sort_suffix: str) -> str:
    head = s[0]
    if head == "BoxP":
        return f'("BoxP" {ind_sort_to_tcalc(s[1], sort_suffix)})'
    shead = f"{head}{sort_suffix}"
    if len(s) == 1:
        return f'"{shead}"'
    return f'("{shead}" ' + " ".join(ind_term_to_tcalc(a, sort_suffix) for a in s[1:]) + ")"


def parse_ind_tcalc_term(sexpr: Any, sort_suffix: str) -> tuple:
    if isinstance(sexpr, str):
        raw = sexpr[1:-1] if sexpr.startswith('"') and sexpr.endswith('"') else sexpr
        if sort_suffix and raw.endswith(sort_suffix):
            raw = raw[:-len(sort_suffix)]
        return (raw,)
    assert isinstance(sexpr, list) and len(sexpr) >= 1
    head = sexpr[0]
    raw = head[1:-1] if isinstance(head, str) and head.startswith('"') and head.endswith('"') else str(head)
    if raw in ("MkP", "UnP"):
        s = parse_ind_tcalc_sort(sexpr[1], sort_suffix)
        a = parse_ind_tcalc_term(sexpr[2], sort_suffix)
        return (raw, s, a)
    return (raw,) + tuple(parse_ind_tcalc_term(a, sort_suffix) for a in sexpr[1:])


def parse_ind_tcalc_sort(sexpr: Any, sort_suffix: str) -> tuple:
    if isinstance(sexpr, str):
        raw = sexpr[1:-1] if sexpr.startswith('"') and sexpr.endswith('"') else sexpr
        if sort_suffix and raw.endswith(sort_suffix):
            raw = raw[:-len(sort_suffix)]
        return (raw,)
    assert isinstance(sexpr, list) and len(sexpr) >= 1
    head = sexpr[0]
    raw = head[1:-1] if isinstance(head, str) and head.startswith('"') and head.endswith('"') else str(head)
    if raw == "BoxP":
        return ("BoxP", parse_ind_tcalc_sort(sexpr[1], sort_suffix))
    if sort_suffix and raw.endswith(sort_suffix):
        raw = raw[:-len(sort_suffix)]
    return (raw,) + tuple(parse_ind_tcalc_term(a, sort_suffix) for a in sexpr[1:])


@dataclass
class IndSpec:
    name: str
    two_index: bool
    has_sort_params: bool
    has_wrap: bool
    has_eq_ab: bool
    has_rw_ab: bool
    has_rw_bc: bool
    has_rw_wrap_gated: bool
    chk_has_cz: bool
    chk_has_cs: bool
    chk_has_ca: bool
    chk_has_all_b: bool
    has_depth: bool
    has_poly_beta: bool


def gen_random_ind_spec(rng: random.Random, idx: int) -> IndSpec:
    two_index = rng.random() < 0.45
    has_sort_params = rng.random() < 0.70
    has_wrap = rng.random() < 0.60
    has_eq_ab = rng.random() < 0.40
    has_rw_ab = (not has_eq_ab) and (rng.random() < 0.75)
    has_rw_bc = rng.random() < 0.70
    has_rw_wrap_gated = has_wrap and (rng.random() < 0.75)
    chk_has_all_b = rng.random() < 0.25
    chk_has_cz = True if not chk_has_all_b else (rng.random() < 0.5)
    chk_has_cs = rng.random() < 0.80
    chk_has_ca = rng.random() < 0.65
    has_depth = rng.random() < 0.75
    has_poly_beta = has_sort_params and (rng.random() < 0.85)
    return IndSpec(
        name=f"RandInd_{idx}",
        two_index=two_index,
        has_sort_params=has_sort_params,
        has_wrap=has_wrap,
        has_eq_ab=has_eq_ab,
        has_rw_ab=has_rw_ab,
        has_rw_bc=has_rw_bc,
        has_rw_wrap_gated=has_rw_wrap_gated,
        chk_has_cz=chk_has_cz,
        chk_has_cs=chk_has_cs,
        chk_has_ca=chk_has_ca,
        chk_has_all_b=chk_has_all_b,
        has_depth=has_depth,
        has_poly_beta=has_poly_beta,
    )


def print_ind_theory_body(sp: IndSpec) -> str:
    lines: list[str] = []
    if sp.has_sort_params:
        lines.append("    Types { BoxP(X); }")
    lines.append("    Inductives {")
    lines.append("      Nat parameters () indices () : Type { Z () : Nat; S (n : Nat) : Nat; }")
    if sp.two_index:
        lines.append("      Tag parameters () indices () : Type { T0 () : Tag; T1 () : Tag; }")
        ctors = [
            "MkZ (t : Tag) : BoxI Z t;",
            "MkS (n : Nat, t : Tag, b : BoxI n t) : BoxI (S n) t;",
            "MkA (n : Nat, t : Tag) : BoxI n t;",
            "MkB (n : Nat, t : Tag) : BoxI n t;",
            "MkC (n : Nat, t : Tag) : BoxI n t;",
        ]
        if sp.has_wrap:
            ctors.append("Wrap (n : Nat, t : Tag, b : BoxI n t) : BoxI n t;")
        lines.append("      BoxI parameters () indices (n : Nat, t : Tag) : Type { " + " ".join(ctors) + " }")
    else:
        ctors = [
            "MkZ () : BoxI Z;",
            "MkS (n : Nat, b : BoxI n) : BoxI (S n);",
            "MkA (n : Nat) : BoxI n;",
            "MkB (n : Nat) : BoxI n;",
            "MkC (n : Nat) : BoxI n;",
        ]
        if sp.has_wrap:
            ctors.append("Wrap (n : Nat, b : BoxI n) : BoxI n;")
        lines.append("      BoxI parameters () indices (n : Nat) : Type { " + " ".join(ctors) + " }")
    lines.append("    }")
    if sp.has_sort_params:
        lines.append('    Terms { MkP[X] . x:X |- "mkp" x : BoxP(X); UnP[X] . b:BoxP(X) |- "unp" b : X; }')

    j_decls: list[str] = []
    if sp.two_index:
        j_decls.append("chk[n : Nat, t : Tag, b : BoxI n t];")
        if sp.has_depth:
            j_decls.append("depth[n : Nat, t : Tag, b : BoxI n t] -> [r : Nat];")
    else:
        j_decls.append("chk[n : Nat, b : BoxI n];")
        if sp.has_depth:
            j_decls.append("depth[n : Nat, b : BoxI n] -> [r : Nat];")
    lines.append("    Judgments { " + " ".join(j_decls) + " }")

    infs: list[str] = []
    if sp.two_index:
        if sp.chk_has_cz:
            infs.append('CZ . |- chk("Z"(), "T0"(), "MkZ"("T0"()));')
        if sp.chk_has_cs:
            infs.append('CS[n : Nat, t : Tag, b : BoxI n t] | chk(n, t, b) |- chk("S"(n), t, "MkS"(n, t, b));')
        if sp.chk_has_ca:
            infs.append('CA[n : Nat, t : Tag] |- chk(n, t, "MkA"(n, t));')
        if sp.chk_has_all_b:
            infs.append('CAll[n : Nat, t : Tag, b : BoxI n t] |- chk(n, t, b);')
        if sp.has_depth:
            infs.append('DZ[t : Tag] |- depth("Z"(), t, "MkZ"(t), "Z"());')
            infs.append('DS[n : Nat, t : Tag, b : BoxI n t, r : Nat] | depth(n, t, b, r) |- depth("S"(n), t, "MkS"(n, t, b), "S"(r));')
            infs.append('DA[n : Nat, t : Tag] |- depth(n, t, "MkA"(n, t), n);')
    else:
        if sp.chk_has_cz:
            infs.append('CZ . |- chk("Z"(), "MkZ"());')
        if sp.chk_has_cs:
            infs.append('CS[n : Nat, b : BoxI n] | chk(n, b) |- chk("S"(n), "MkS"(n, b));')
        if sp.chk_has_ca:
            infs.append('CA[n : Nat] |- chk(n, "MkA"(n));')
        if sp.chk_has_all_b:
            infs.append('CAll[n : Nat, b : BoxI n] |- chk(n, b);')
        if sp.has_depth:
            infs.append('DZ . |- depth("Z"(), "MkZ"(), "Z"());')
            infs.append('DS[n : Nat, b : BoxI n, r : Nat] | depth(n, b, r) |- depth("S"(n), "MkS"(n, b), "S"(r));')
            infs.append('DA[n : Nat] |- depth(n, "MkA"(n), n);')
    if infs:
        lines.append("    Inferences {\n      " + "\n      ".join(infs) + "\n    }")

    if sp.has_eq_ab:
        if sp.two_index:
            lines.append('    Equations { EqAB . n:Nat, t:Tag |- "MkA"(n, t) = "MkB"(n, t); }')
        else:
            lines.append('    Equations { EqAB . n:Nat |- "MkA"(n) = "MkB"(n); }')

    rws: list[str] = []
    if sp.has_rw_ab:
        if sp.two_index:
            rws.append('FlipAB . n:Nat, t:Tag |- "MkA"(n, t) ~> "MkB"(n, t);')
        else:
            rws.append('FlipAB . n:Nat |- "MkA"(n) ~> "MkB"(n);')
    if sp.has_rw_bc:
        if sp.two_index:
            rws.append('StepBC . n:Nat, t:Tag |- "MkB"(n, t) ~> "MkC"(n, t);')
        else:
            rws.append('StepBC . n:Nat |- "MkB"(n) ~> "MkC"(n);')
    if sp.has_rw_wrap_gated:
        if sp.two_index:
            rws.append('Unwrap : if chk(n, t, b) then "Wrap"(n, t, b) ~> b;')
        else:
            rws.append('Unwrap : if chk(n, b) then "Wrap"(n, b) ~> b;')
    if sp.has_poly_beta:
        rws.append('BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x;')
    if rws:
        lines.append("    Rewrites {\n      " + "\n      ".join(rws) + "\n    }")
    return "\n".join(lines)


class InductiveRefCalc:
    """100% independent Python evaluator for IndSpec."""

    def __init__(self, sp: IndSpec):
        self.sp = sp

    def infer_type(self, t: tuple) -> tuple | None:
        op = t[0]
        if op == "Z" and len(t) == 1:
            return ("Nat",)
        if op == "S" and len(t) == 2:
            return ("Nat",) if self.infer_type(t[1]) == ("Nat",) else None
        if self.sp.two_index:
            if op in ("T0", "T1") and len(t) == 1:
                return ("Tag",)
            if op == "MkZ" and len(t) == 2:
                return ("BoxI", ("Z",), t[1]) if self.infer_type(t[1]) == ("Tag",) else None
            if op == "MkS" and len(t) == 4:
                n, tg, b = t[1], t[2], t[3]
                if self.infer_type(n) == ("Nat",) and self.infer_type(tg) == ("Tag",) and self.infer_type(b) == ("BoxI", n, tg):
                    return ("BoxI", ("S", n), tg)
                return None
            if op in ("MkA", "MkB", "MkC") and len(t) == 3:
                n, tg = t[1], t[2]
                if self.infer_type(n) == ("Nat",) and self.infer_type(tg) == ("Tag",):
                    return ("BoxI", n, tg)
                return None
            if op == "Wrap" and self.sp.has_wrap and len(t) == 4:
                n, tg, b = t[1], t[2], t[3]
                if self.infer_type(n) == ("Nat",) and self.infer_type(tg) == ("Tag",) and self.infer_type(b) == ("BoxI", n, tg):
                    return ("BoxI", n, tg)
                return None
        else:
            if op == "MkZ" and len(t) == 1:
                return ("BoxI", ("Z",))
            if op == "MkS" and len(t) == 3:
                n, b = t[1], t[2]
                if self.infer_type(n) == ("Nat",) and self.infer_type(b) == ("BoxI", n):
                    return ("BoxI", ("S", n))
                return None
            if op in ("MkA", "MkB", "MkC") and len(t) == 2:
                n = t[1]
                if self.infer_type(n) == ("Nat",):
                    return ("BoxI", n)
                return None
            if op == "Wrap" and self.sp.has_wrap and len(t) == 3:
                n, b = t[1], t[2]
                if self.infer_type(n) == ("Nat",) and self.infer_type(b) == ("BoxI", n):
                    return ("BoxI", n)
                return None
        if self.sp.has_sort_params:
            if op == "MkP" and len(t) == 3:
                s, x = t[1], t[2]
                if self.is_valid_sort(s) and self.infer_type(x) == s:
                    return ("BoxP", s)
                return None
            if op == "UnP" and len(t) == 3:
                s, b = t[1], t[2]
                if self.is_valid_sort(s) and self.infer_type(b) == ("BoxP", s):
                    return s
                return None
        return None

    def is_valid_sort(self, s: tuple) -> bool:
        if s == ("Nat",):
            return True
        if self.sp.two_index and s == ("Tag",):
            return True
        if s[0] == "BoxI":
            if self.sp.two_index:
                return len(s) == 3 and self.infer_type(s[1]) == ("Nat",) and self.infer_type(s[2]) == ("Tag",)
            return len(s) == 2 and self.infer_type(s[1]) == ("Nat",)
        if self.sp.has_sort_params and s[0] == "BoxP" and len(s) == 2:
            return self.is_valid_sort(s[1])
        return False

    def eval_chk(self, *args: tuple) -> bool:
        if self.sp.two_index:
            n, tg, b = args
            if self.infer_type(n) != ("Nat",) or self.infer_type(tg) != ("Tag",) or self.infer_type(b) != ("BoxI", n, tg):
                return False
            if self.sp.chk_has_all_b:
                return True
            if self.sp.chk_has_cz and n == ("Z",) and tg == ("T0",) and b == ("MkZ", ("T0",)):
                return True
            if self.sp.chk_has_ca and b == ("MkA", n, tg):
                return True
            if self.sp.chk_has_cs and n[0] == "S" and b[0] == "MkS" and b[1] == n[1] and b[2] == tg:
                return self.eval_chk(n[1], tg, b[3])
            return False
        else:
            n, b = args
            if self.infer_type(n) != ("Nat",) or self.infer_type(b) != ("BoxI", n):
                return False
            if self.sp.chk_has_all_b:
                return True
            if self.sp.chk_has_cz and n == ("Z",) and b == ("MkZ",):
                return True
            if self.sp.chk_has_ca and b == ("MkA", n):
                return True
            if self.sp.chk_has_cs and n[0] == "S" and b[0] == "MkS" and b[1] == n[1]:
                return self.eval_chk(n[1], b[2])
            return False

    def eval_depth(self, *args: tuple) -> set[tuple]:
        if not self.sp.has_depth:
            return set()
        if self.sp.two_index:
            n, tg, b = args
            if self.infer_type(n) != ("Nat",) or self.infer_type(tg) != ("Tag",) or self.infer_type(b) != ("BoxI", n, tg):
                return set()
            out: set[tuple] = set()
            if n == ("Z",) and b == ("MkZ", tg):
                out.add(("Z",))
            if b == ("MkA", n, tg):
                out.add(n)
            if n[0] == "S" and b[0] == "MkS" and b[1] == n[1] and b[2] == tg:
                for r in self.eval_depth(n[1], tg, b[3]):
                    out.add(("S", r))
            return out
        else:
            n, b = args
            if self.infer_type(n) != ("Nat",) or self.infer_type(b) != ("BoxI", n):
                return set()
            out = set()
            if n == ("Z",) and b == ("MkZ",):
                out.add(("Z",))
            if b == ("MkA", n):
                out.add(n)
            if n[0] == "S" and b[0] == "MkS" and b[1] == n[1]:
                for r in self.eval_depth(n[1], b[2]):
                    out.add(("S", r))
            return out

    def eq_class(self, t: tuple) -> set[tuple]:
        if not self.sp.has_eq_ab:
            return {t}
        res: set[tuple] = set()
        op = t[0]
        if op == "MkA":
            res.add(("MkA",) + t[1:])
            res.add(("MkB",) + t[1:])
        elif op == "MkB":
            res.add(("MkA",) + t[1:])
            res.add(("MkB",) + t[1:])
        elif op in ("MkP", "UnP"):
            for a2 in self.eq_class(t[2]):
                res.add((op, t[1], a2))
        elif op in ("MkS", "Wrap"):
            for b2 in self.eq_class(t[-1]):
                res.add(t[:-1] + (b2,))
        else:
            res.add(t)
        return res

    def raw_steps(self, t: tuple) -> set[tuple]:
        out: set[tuple] = set()
        op = t[0]
        if self.sp.has_rw_ab and op == "MkA":
            out.add(("MkB",) + t[1:])
        if self.sp.has_rw_bc and op == "MkB":
            out.add(("MkC",) + t[1:])
        if self.sp.has_rw_wrap_gated and op == "Wrap":
            if self.sp.two_index:
                n, tg, b = t[1], t[2], t[3]
                if self.eval_chk(n, tg, b):
                    out.add(b)
            else:
                n, b = t[1], t[2]
                if self.eval_chk(n, b):
                    out.add(b)
        if self.sp.has_poly_beta and op == "UnP":
            s, inner = t[1], t[2]
            if inner[0] == "MkP" and inner[1] == s:
                out.add(inner[2])
        return out

    def steps(self, sort: tuple, t: tuple) -> tuple[bool, set[tuple]]:
        if self.infer_type(t) != sort:
            return False, set()
        succs: set[tuple] = set()
        for t2 in self.eq_class(t):
            for u in self.raw_steps(t2):
                succs |= self.eq_class(u)
        return True, succs


def test_one_inductive_lang(sp: IndSpec, work: Path) -> tuple[int, list[str], list[str]]:
    mod_txt = f"Module {sp.name}_Mod {{\n  Theory {sp.name}() {{\n{print_ind_theory_body(sp)}\n  }}\n  theory {sp.name}()\n}}\n"
    mod_p = work / f"{sp.name}.module"
    mod_p.write_text(mod_txt)
    ok, tc_txt = compile_named_theory(mod_p, sp.name, work, sp.name)
    if not ok:
        return 1, [f"{sp.name} COMPILE FAIL: {tc_txt}"], []

    suffix = "_" if '(telescope "Nat_"' in tc_txt else ""
    ref = InductiveRefCalc(sp)
    checks = 0
    wrongs: list[str] = []
    missed: list[str] = []

    z = ("Z",)
    s0 = ("S", z)
    s1 = ("S", s0)
    t0, t1 = ("T0",), ("T1",)

    if sp.two_index:
        mkz0 = ("MkZ", t0)
        mkz1 = ("MkZ", t1)
        mks_z0 = ("MkS", z, t0, mkz0)
        mks_z1 = ("MkS", z, t1, mkz1)
        mka_z0 = ("MkA", z, t0)
        mka_s0 = ("MkA", s0, t0)
        mkb_z0 = ("MkB", z, t0)
        chk_tests: list[tuple[tuple, ...]] = [
            (z, t0, mkz0), (z, t1, mkz1), (s0, t0, mks_z0), (s0, t1, mks_z1),
            (z, t0, mka_z0), (s0, t0, mka_s0), (z, t0, mkb_z0),
            # ILL-INDEXED TRAPS
            (z, t0, mks_z0), (s0, t0, mkz0), (z, t1, mkz0),
            (s0, t0, mka_z0), (s0, t1, ("MkS", z, t0, mkz0)), (s1, t0, ("MkS", s0, t0, mkz0)),
        ]
    else:
        mkz = ("MkZ",)
        mks_z = ("MkS", z, mkz)
        mks_s = ("MkS", s0, mks_z)
        mka_z = ("MkA", z)
        mka_s = ("MkA", s0)
        mkb_z = ("MkB", z)
        chk_tests = [
            (z, mkz), (s0, mks_z), (s1, mks_s), (z, mka_z), (s0, mka_s), (z, mkb_z),
            # ILL-INDEXED TRAPS
            (z, mks_z), (s0, mkz), (s0, mka_z), (z, mka_s),
            (s1, ("MkS", s0, mkz)), (s1, ("MkS", z, mks_z)),
        ]

    chk_lines = ["(query chk " + " ".join(ind_term_to_tcalc(a, suffix) for a in tup) + ")" for tup in chk_tests]
    out_chk = parse_batch_queries(run_tcalc(tc_txt, "\n".join(chk_lines), work, f"{sp.name}_chk", "budget=60000"), "chk")
    if len(out_chk) != len(chk_tests):
        wrongs.append(f"{sp.name} chk batch len mismatch: {len(out_chk)} != {len(chk_tests)}")
    else:
        for tup, (st, _) in zip(chk_tests, out_chk):
            checks += 1
            exp = ref.eval_chk(*tup)
            if exp and st != "answered":
                if st == "unfinished":
                    missed.append(f"{sp.name} chk{tup}: expected answered, got unfinished")
                else:
                    wrongs.append(f"{sp.name} chk{tup}: expected answered, got {st}")
            elif (not exp) and st == "answered":
                wrongs.append(f"{sp.name} ILL-INDEXED/FALSE chk{tup}: expected refused, got answered!")

    if sp.has_depth:
        dep_lines = ["(derive depth " + " ".join(ind_term_to_tcalc(a, suffix) for a in tup) + ")" for tup in chk_tests]
        out_dep = parse_batch_queries(run_tcalc(tc_txt, "\n".join(dep_lines), work, f"{sp.name}_dep", "budget=60000"), "depth")
        if len(out_dep) != len(chk_tests):
            wrongs.append(f"{sp.name} depth batch len mismatch: {len(out_dep)} != {len(chk_tests)}")
        else:
            for tup, (st, ans_list) in zip(chk_tests, out_dep):
                checks += 1
                exp_set = ref.eval_depth(*tup)
                if not exp_set:
                    if st == "answered":
                        wrongs.append(f"{sp.name} FALSE depth{tup}: expected refused, got {ans_list}")
                else:
                    if st != "answered":
                        if st == "unfinished":
                            missed.append(f"{sp.name} depth{tup}: expected {exp_set}, got unfinished")
                        else:
                            wrongs.append(f"{sp.name} depth{tup}: expected {exp_set}, got {st}")
                    else:
                        got_set = set()
                        for raw_a in ans_list:
                            tok = raw_a.strip()
                            if tok.startswith("(arguments ") and tok.endswith(")"):
                                tok = tok[len("(arguments "):-1].strip()
                            got_set.add(parse_ind_tcalc_term(_parse_sexpr(tok), suffix))
                        if got_set != exp_set:
                            wrongs.append(f"{sp.name} depth{tup} mismatch: ref={exp_set} cetta={got_set}")

    succ_cases: list[tuple[tuple, tuple]] = []
    if sp.two_index:
        succ_cases.extend([
            (("BoxI", z, t0), ("MkA", z, t0)),
            (("BoxI", s0, t0), ("MkB", s0, t0)),
            (("BoxI", z, t0), ("MkA", s0, t0)),
        ])
        if sp.has_wrap:
            succ_cases.extend([
                (("BoxI", z, t0), ("Wrap", z, t0, ("MkZ", t0))),
                (("BoxI", z, t1), ("Wrap", z, t1, ("MkZ", t1))),
                (("BoxI", s0, t0), ("Wrap", s0, t0, ("MkS", z, t0, ("MkZ", t0)))),
                (("BoxI", z, t0), ("Wrap", z, t0, ("MkA", z, t0))),
                (("BoxI", z, t0), ("Wrap", z, t0, ("MkB", z, t0))),
                (("BoxI", z, t0), ("Wrap", z, t0, ("MkZ", t1))),
            ])
        if sp.has_sort_params:
            s_bz0 = ("BoxI", z, t0)
            succ_cases.extend([
                (("Nat",), ("UnP", ("Nat",), ("MkP", ("Nat",), z))),
                (s_bz0, ("UnP", s_bz0, ("MkP", s_bz0, ("MkZ", t0)))),
                (s_bz0, ("UnP", s_bz0, ("MkP", s_bz0, ("MkA", s0, t0)))),
            ])
    else:
        succ_cases.extend([
            (("BoxI", z), ("MkA", z)),
            (("BoxI", s0), ("MkB", s0)),
            (("BoxI", z), ("MkA", s0)),
        ])
        if sp.has_wrap:
            succ_cases.extend([
                (("BoxI", z), ("Wrap", z, ("MkZ",))),
                (("BoxI", s0), ("Wrap", s0, ("MkS", z, ("MkZ",)))),
                (("BoxI", z), ("Wrap", z, ("MkA", z))),
                (("BoxI", z), ("Wrap", z, ("MkB", z))),
                (("BoxI", z), ("Wrap", z, ("MkS", z, ("MkZ",)))),
            ])
        if sp.has_sort_params:
            s_bz = ("BoxI", z)
            succ_cases.extend([
                (("Nat",), ("UnP", ("Nat",), ("MkP", ("Nat",), z))),
                (s_bz, ("UnP", s_bz, ("MkP", s_bz, ("MkZ",)))),
                (s_bz, ("UnP", s_bz, ("MkP", s_bz, ("MkA", s0)))),
            ])

    prof = "internal=equational,budget=60000" if sp.has_eq_ab else "budget=60000"
    for i, (srt, tm) in enumerate(succ_cases):
        checks += 1
        wt, exp_succs = ref.steps(srt, tm)
        goal = f"(successors {ind_sort_to_tcalc(srt, suffix)} {ind_term_to_tcalc(tm, suffix)})"
        lines = run_tcalc(tc_txt, goal, work, f"{sp.name}_s{i}", prof)
        raw_succs, comp, err = parse_successors(lines)
        if err:
            wrongs.append(f"{sp.name} succ {goal} ERR: {err}")
            continue
        is_refused = any(l.startswith("(successors refused") for l in lines)
        if not wt:
            if not is_refused or raw_succs:
                wrongs.append(f"{sp.name} ILL-INDEXED {goal}: expected (successors refused), got succs={raw_succs} lines={lines[-1:]}")
            # Also explicitly verify `(prove ...)` REFUSES any putative ill-indexed step!
            if tm[0] == "MkA":
                putative = ("MkB",) + tm[1:]
            elif tm[0] == "Wrap":
                putative = tm[-1]
            elif tm[0] == "UnP":
                putative = tm[2][2]
            else:
                putative = tm
            pg = f"(prove {ind_sort_to_tcalc(srt, suffix)} {ind_term_to_tcalc(tm, suffix)} ~> {ind_term_to_tcalc(putative, suffix)})"
            plines = run_tcalc(tc_txt, pg, work, f"{sp.name}_pbad{i}", prof)
            if not any(l.startswith("(proof refused") for l in plines):
                wrongs.append(f"{sp.name} ILL-INDEXED prove {pg}: expected refused, got {plines[-1:]}")
            continue
        if is_refused:
            wrongs.append(f"{sp.name} WELL-TYPED {goal}: unexpectedly refused!")
            continue
        got_terms = {parse_ind_tcalc_term(_parse_sexpr(s), suffix) for s in raw_succs}
        for g in got_terms:
            if g not in exp_succs:
                wrongs.append(f"{sp.name} EXTRA succ on {goal}: got {g}, exp subset of {exp_succs}")
        if comp:
            covered: set[tuple] = set()
            for g in got_terms:
                covered |= ref.eq_class(g)
            missing = exp_succs - covered
            if missing:
                wrongs.append(f"{sp.name} MISSING succ on {goal}: missing {missing}, got {got_terms}")
        elif exp_succs and not got_terms:
            missed.append(f"{sp.name} unfinished with 0 succs on {goal} (exp {exp_succs})")

    return checks, wrongs, missed


# =============================================================================
# FAMILY B: THEORY JOINS (\/) + ORIGIN DISAMBIGUATION + NAME-CLASH REFUSALS
# =============================================================================

def _make_base_and_two_exts(rng: random.Random, idx: int) -> tuple[str, LangSpec, list[tuple[Sort, Term]], list[tuple[str, tuple[Term, ...]]]]:
    for _ in range(25):
        base, b_terms, b_jqs = gen_random_lang_p2(rng, idx, allow_multi_coll=False)
        if not base.has_extension:
            break
    s0 = "S0"
    k0_0 = "K0_0"
    k0_1 = "K0_1"

    e1_ctors = (
        CtorSpec("E1_A", (), s0, owner_stage=1),
        CtorSpec("E1_Box", (PlainParam("x", s0),), s0, owner_stage=1),
    )
    e1_judgs = (JudgDecl("e1_ok", (s0,), ()),)
    e1_infs = [InferSpec("E1_OkA", (), (), "e1_ok", (PCon("E1_A", ()),), decl_stage=1)]
    if rng.random() < 0.6:
        e1_infs.append(InferSpec("E1_OkK", (), (), "e1_ok", (PCon(k0_0, ()),), decl_stage=1))
    e1_eqs: list[EqSpec] = []
    if rng.random() < 0.45:
        e1_eqs.append(EqSpec("E1_Eq", (), (), PCon("E1_Box", (PCon("E1_A", ()),)), PCon(k0_0, ()), decl_stage=1))
    e1_rws: list[RwSpec] = [
        RwSpec("E1_ToBase", (), (), PCon("E1_A", ()), PCon(k0_0, ()), decl_stage=1),
        RwSpec("SharedRw", (), (), PCon("E1_Box", (PCon(k0_1, ()),)), PCon(k0_0, ()), decl_stage=1),
    ]
    if rng.random() < 0.7:
        e1_rws.append(RwSpec(
            "E1_Gated", (("x", s0),), (JudgPrem("e1_ok", (PVar("x"),)),),
            PCon("E1_Box", (PVar("x"),)), PCon(k0_1, ()), decl_stage=1,
        ))

    e2_ctors = (
        CtorSpec("E2_Fin", (), s0, owner_stage=2),
        CtorSpec("E2_Tag", (PlainParam("x", s0),), s0, owner_stage=2),
    )
    e2_judgs = (JudgDecl("e2_good", (s0,), ()),)
    e2_infs = [InferSpec("E2_GoodK", (), (), "e2_good", (PCon(k0_1, ()),), decl_stage=2)]
    e2_eqs: list[EqSpec] = []
    if rng.random() < 0.45:
        e2_eqs.append(EqSpec("E2_Eq", (), (), PCon("E2_Tag", (PCon(k0_0, ()),)), PCon(k0_1, ()), decl_stage=2))
    e2_rws: list[RwSpec] = [
        RwSpec("E2_FromBase", (), (), PCon(k0_0, ()), PCon("E2_Fin", ()), decl_stage=2),
        RwSpec("SharedRw", (), (), PCon("E2_Tag", (PCon(k0_1, ()),)), PCon("E2_Fin", ()), decl_stage=2),
    ]
    if rng.random() < 0.7:
        e2_rws.append(RwSpec(
            "E2_Gated", (("x", s0),), (JudgPrem("e2_good", (PVar("x"),)),),
            PCon("E2_Tag", (PVar("x"),)), PCon("E2_Fin", ()), decl_stage=2,
        ))

    # Build temporary staging LangSpec to print Base (stage 0), Ext1 (stage 1), Ext2 (stage 2) via _print_theory_body
    staged_for_print = LangSpec(
        name=f"JLR_{idx}",
        sorts=base.sorts,
        ctors=base.ctors + e1_ctors + e2_ctors,
        param_sorts=base.param_sorts,
        judgments=base.judgments + e1_judgs + e2_judgs,
        inferences=base.inferences + tuple(e1_infs) + tuple(e2_infs),
        equations=base.equations + tuple(e1_eqs) + tuple(e2_eqs),
        rewrites=base.rewrites + tuple(e1_rws) + tuple(e2_rws),
        congruences=base.congruences,
        has_extension=False,
    )
    base_lines = _print_theory_body(staged_for_print, stage=0, include_types=True)
    e1_lines = _print_theory_body(staged_for_print, stage=1, include_types=False)
    e2_lines = _print_theory_body(staged_for_print, stage=2, include_types=False)

    # Note: _print_theory_body prints all judgments at stage==0! Split e1_judgs/e2_judgs cleanly!
    # Re-render base cleanly from `base` alone, and add Judgments block explicitly to Ext1 & Ext2!
    base_only_lines = _print_theory_body(base, stage=0, include_types=True)
    e1_lines = ["    Judgments { e1_ok(S0); }"] + e1_lines
    e2_lines = ["    Judgments { e2_good(S0); }"] + e2_lines

    mod_txt = (
        f"Module JoinMod_{idx} {{\n"
        f"  Theory JBase() {{\n" + "\n".join(base_only_lines) + "\n  }\n"
        f"  Theory Ext1(b:JBase) {{\n    b\n" + "\n".join(e1_lines) + "\n  }\n"
        f"  Theory Ext2(b:JBase) {{\n    b\n" + "\n".join(e2_lines) + "\n  }\n"
        f"  Theory JLR_F(b:JBase) {{ (Ext1(b) \\/ Ext2(b)) }}\n"
        f"  Theory JRL_F(b:JBase) {{ (Ext2(b) \\/ Ext1(b)) }}\n"
        f"  Theory JLR() {{ JLR_F(JBase()) }}\n"
        f"  Theory JRL() {{ JRL_F(JBase()) }}\n"
        f"  theory JLR()\n"
        f"}}\n"
    )

    # Merged union LangSpec for independent RefCalc (unique internal name for Ext2's SharedRw)
    e2_rws_uniq = tuple(
        RwSpec("SharedRw_E2" if r.name == "SharedRw" else r.name, r.var_sorts, r.premises, r.lhs, r.rhs, r.type_params, 0)
        for r in e2_rws
    )
    union_spec = LangSpec(
        name=f"JLR_{idx}",
        sorts=base.sorts,
        ctors=tuple(CtorSpec(c.name, c.params, c.result_sort, c.type_params, c.coll_mode, c.flatten, c.unit, 0)
                    for c in (base.ctors + e1_ctors + e2_ctors)),
        param_sorts=base.param_sorts,
        judgments=base.judgments + e1_judgs + e2_judgs,
        inferences=tuple(InferSpec(r.name, r.var_sorts, r.premises, r.pred, r.args, 0)
                         for r in (base.inferences + tuple(e1_infs) + tuple(e2_infs))),
        equations=tuple(EqSpec(e.name, e.var_sorts, e.premises, e.lhs, e.rhs, e.type_params, 0)
                        for e in (base.equations + tuple(e1_eqs) + tuple(e2_eqs))),
        rewrites=tuple(RwSpec(r.name, r.var_sorts, r.premises, r.lhs, r.rhs, r.type_params, 0)
                       for r in (base.rewrites + tuple(e1_rws) + e2_rws_uniq)),
        congruences=base.congruences,
        has_extension=False,
    )

    # Combine base test terms with cross-branch Ext1 + Ext2 test terms!
    extra_terms: list[tuple[Sort, Term]] = [
        (s0, Con("E1_A", ())),
        (s0, Con("E1_Box", (Con("E1_A", ()),))),
        (s0, Con("E1_Box", (Con(k0_1, ()),))),
        (s0, Con("E2_Tag", (Con(k0_0, ()),))),
        (s0, Con("E2_Tag", (Con(k0_1, ()),))),
        (s0, Con("E2_Fin", ())),
    ]
    terms = b_terms[:6] + extra_terms
    jqs = list(b_jqs[:4]) + [
        ("e1_ok", (Con("E1_A", ()),)),
        ("e1_ok", (Con(k0_0, ()),)),
        ("e1_ok", (Con(k0_1, ()),)),
        ("e2_good", (Con(k0_1, ()),)),
        ("e2_good", (Con("E1_A", ()),)),
    ]
    return mod_txt, union_spec, terms, jqs


def test_one_join_lang(rng: random.Random, idx: int, work: Path) -> tuple[int, list[str], list[str], int]:
    mod_txt, union_spec, terms, jqs = _make_base_and_two_exts(rng, idx)
    # 1. Diff JLR (which is `theory JLR()` in mod_txt) against Python-merged union_spec!
    rep = compare_language(
        union_spec, terms, work, f"join_{idx}",
        judg_queries=jqs, cetta_mod_text=mod_txt,
        check_modal=False, check_missed=False, check_monotonicity=False,
        budget=40000,
    )
    checks = rep.checks + 2
    wrongs = list(rep.wrongs)
    missed = list(rep.missed)
    lit_owners = len(rep.literal_owners_diffs)

    # 2. Check JLR <-> JRL mutual step-map approval (symmetry of \/)
    mod_p = work / f"join_{idx}.module"
    mf = json.dumps(str(mod_p))
    got = run_metta([
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        '(= (id:m) (interpret (sorts) (operators) (judgments)))',
        f'!(RES "lr2rl" (gslt:check-transform-map-in steps ({mf} "JLR") ({mf} "JRL") LNil (id:m) ""))',
        f'!(RES "rl2lr" (gslt:check-transform-map-in steps ({mf} "JRL") ({mf} "JLR") LNil (id:m) ""))',
    ], work, f"join_{idx}_sym")
    for k in ("lr2rl", "rl2lr"):
        if not got.get(k, "").startswith("(TheoryMapWitnesses "):
            wrongs.append(f"join_{idx} symmetry {k} NOT approved: {got.get(k, '')[:140]}")

    # 3. Every 5th language, test a random referable-name clash under \/!
    if idx % 5 == 0:
        clash_kind = rng.choice(["op", "sort", "judg", "export", "repl"])
        if clash_kind == "op":
            sym = "ClashOp"
            c_mod = (
                'Module ClashTest {\n'
                '  Theory S() { Types { T; U; } Terms { A . |- "a" : T; } }\n'
                '  Theory C1(s:S) { s Terms { ClashOp . |- "c1" : T; } }\n'
                '  Theory C2(s:S) { s Terms { ClashOp . |- "c2" : U; } }\n'
                '  Theory CF(s:S) { (C1(s) \\/ C2(s)) } Theory CJ() { CF(S()) } theory CJ()\n}\n'
            )
        elif clash_kind == "sort":
            sym = "ClashS"
            c_mod = (
                'Module ClashTest {\n'
                '  Theory S() { Types { T; } Terms { A . |- "a" : T; } }\n'
                '  Theory C1(s:S) { s Types { ClashS; } }\n'
                '  Theory C2(s:S) { s Types { ClashS(X); } }\n'
                '  Theory CF(s:S) { (C1(s) \\/ C2(s)) } Theory CJ() { CF(S()) } theory CJ()\n}\n'
            )
        elif clash_kind == "judg":
            sym = "clashJ"
            c_mod = (
                'Module ClashTest {\n'
                '  Theory S() { Types { T; } Terms { A . |- "a" : T; } }\n'
                '  Theory C1(s:S) { s Judgments { clashJ(T); } }\n'
                '  Theory C2(s:S) { s Judgments { clashJ(T, T); } }\n'
                '  Theory CF(s:S) { (C1(s) \\/ C2(s)) } Theory CJ() { CF(S()) } theory CJ()\n}\n'
            )
        elif clash_kind == "export":
            sym = "CommonS"
            c_mod = (
                'Module ClashTest {\n'
                '  Theory S() { Types { T; } Terms { A . |- "a" : T; } }\n'
                '  Theory C1P(s:S) { s Types { P1; } Terms { K1 . |- "k1" : P1; } }\n'
                '  Theory C1(s:S) { C1P(s) Exports { T; P1 => CommonS; } }\n'
                '  Theory C2P(s:S) { s Types { P2; } Terms { K2 . |- "k2" : P2; } }\n'
                '  Theory C2(s:S) { C2P(s) Exports { T; P2 => CommonS; } }\n'
                '  Theory CF(s:S) { (C1(s) \\/ C2(s)) } Theory CJ() { CF(S()) } theory CJ()\n}\n'
            )
        else:
            sym = "CommonOp"
            c_mod = (
                'Module ClashTest {\n'
                '  Theory S() { Types { T; } Terms { A . |- "a" : T; } }\n'
                '  Theory C1P(s:S) { s Terms { K1 . |- "k1" : T; } }\n'
                '  Theory C1(s:S) { C1P(s) Replacements { K1 => CommonOp . |- "o1" : T; } }\n'
                '  Theory C2P(s:S) { s Terms { K2 . |- "k2" : T; } }\n'
                '  Theory C2(s:S) { C2P(s) Replacements { K2 => CommonOp . |- "o2" : T; } }\n'
                '  Theory CF(s:S) { (C1(s) \\/ C2(s)) } Theory CJ() { CF(S()) } theory CJ()\n}\n'
            )
        cp = work / f"clash_{idx}.module"
        cp.write_text(c_mod)
        ok_c, msg_c = compile_named_theory(cp, "CJ", work, f"clash_{idx}")
        checks += 1
        if ok_c or ("collide" not in msg_c) or (sym not in msg_c):
            wrongs.append(f"join_{idx} clash({clash_kind}) expected collide+{sym}, got ok={ok_c} msg={msg_c[:160]}")

    return checks, wrongs, missed, lit_owners


# =============================================================================
# FAMILY C: EXPORTS (SORT RENAMING + HIDING) & REPLACEMENTS (RENAMING + ARG SWAP)
# =============================================================================

def _map_sort(s: Sort, smap: dict[str, str]) -> Sort:
    if isinstance(s, str):
        return smap.get(s, s)
    if isinstance(s, SortVar):
        return s
    if isinstance(s, SortApp):
        return SortApp(smap.get(s.head, s.head), tuple(_map_sort(a, smap) for a in s.args))
    if isinstance(s, CollSort):
        return CollSort(s.kind, _map_sort(s.elem, smap))
    return s


def _map_var_sort(vs: Sort | tuple[Sort, Sort], smap: dict[str, str]):
    if isinstance(vs, tuple):
        return (_map_sort(vs[0], smap), _map_sort(vs[1], smap))
    return _map_sort(vs, smap)


def _map_pat(p: Pat, smap: dict[str, str], cmap: dict[str, str], swaps: set[str]) -> Pat:
    if isinstance(p, (PVar, PBV)):
        return p
    if isinstance(p, PLam):
        return PLam(p.binder_name, _map_pat(p.body, smap, cmap, swaps))
    if isinstance(p, PCon):
        new_op = cmap.get(p.name, p.name)
        new_args = tuple(_map_pat(a, smap, cmap, swaps) for a in p.args)
        if p.name in swaps and len(new_args) == 2:
            new_args = (new_args[1], new_args[0])
        return PCon(new_op, new_args)
    if isinstance(p, PCollLit):
        return PCollLit(
            p.kind,
            tuple(_map_pat(e, smap, cmap, swaps) for e in p.elems),
            p.rest_var,
        )
    if isinstance(p, PSubst):
        return PSubst(_map_pat(p.body, smap, cmap, swaps), _map_pat(p.arg, smap, cmap, swaps), p.use_subst_keyword)
    if isinstance(p, PHoasApp):
        return PHoasApp(p.meta_var, p.arg_var)
    return p


def _map_term(t: Term, smap: dict[str, str], cmap: dict[str, str], swaps: set[str]) -> Term:
    if isinstance(t, BV):
        return t
    if isinstance(t, FN):
        return FN(t.name, _map_sort(t.sort, smap))
    if isinstance(t, Lam):
        return Lam(_map_term(t.body, smap, cmap, swaps))
    if isinstance(t, CollTerm):
        return CollTerm(
            t.kind,
            _map_sort(t.elem_sort, smap),
            tuple(_map_term(x, smap, cmap, swaps) for x in t.items),
        )
    if isinstance(t, Con):
        new_op = cmap.get(t.name, t.name)
        new_args = tuple(_map_term(a, smap, cmap, swaps) for a in t.args)
        if t.name in swaps and len(new_args) == 2:
            new_args = (new_args[1], new_args[0])
        new_sa = tuple(_map_sort(a, smap) for a in t.type_args)
        return Con(new_op, new_args, new_sa)
    return t


def _map_prem(pr: Premise, smap: dict[str, str], cmap: dict[str, str], swaps: set[str]) -> Premise:
    if isinstance(pr, StepPrem):
        return StepPrem(_map_pat(pr.lhs, smap, cmap, swaps), _map_pat(pr.rhs, smap, cmap, swaps))
    if isinstance(pr, PathPrem):
        return PathPrem(_map_pat(pr.lhs, smap, cmap, swaps), _map_pat(pr.rhs, smap, cmap, swaps))
    if isinstance(pr, FreshPrem):
        return FreshPrem(pr.var, _map_pat(pr.target, smap, cmap, swaps))
    if isinstance(pr, ForAllPrem):
        return ForAllPrem(pr.coll_var, pr.elem_var, _map_prem(pr.body, smap, cmap, swaps))
    if isinstance(pr, JudgPrem):
        return JudgPrem(pr.pred, tuple(_map_pat(a, smap, cmap, swaps) for a in pr.args))
    if isinstance(pr, FreshWithPrem):
        return FreshWithPrem(
            pr.var, _map_sort(pr.sort, smap),
            tuple(JudgPrem(h.pred, tuple(_map_pat(a, smap, cmap, swaps) for a in h.args)) for h in pr.hyps),
            tuple(JudgPrem(b.pred, tuple(_map_pat(a, smap, cmap, swaps) for a in b.args)) for b in pr.body),
        )
    return pr


def transform_lang_er(base: LangSpec, smap: dict[str, str], cmap: dict[str, str], swaps: set[str], new_name: str) -> LangSpec:
    new_sorts = tuple(smap.get(s, s) for s in base.sorts)
    new_ctors = []
    for c in base.ctors:
        new_op = cmap.get(c.name, c.name)
        new_params = []
        for p in c.params:
            if isinstance(p, PlainParam):
                new_params.append(PlainParam(p.name, _map_sort(p.sort, smap)))
            elif isinstance(p, BinderParam):
                new_params.append(BinderParam(p.name, tuple(_map_sort(bs, smap) for bs in p.binder_sorts), _map_sort(p.body_sort, smap)))
            elif isinstance(p, CollParam):
                new_params.append(CollParam(p.name, p.kind, _map_sort(p.elem_sort, smap)))
        if c.name in swaps and len(new_params) == 2:
            new_params = [new_params[1], new_params[0]]
        new_unit = cmap.get(c.unit, c.unit) if c.unit is not None else None
        new_ctors.append(CtorSpec(
            new_op, tuple(new_params), _map_sort(c.result_sort, smap),
            c.type_params, c.coll_mode, c.flatten, new_unit, 0,
        ))
    new_judgs = tuple(
        JudgDecl(j.pred, tuple(_map_sort(s, smap) for s in j.in_sorts), tuple(_map_sort(s, smap) for s in j.out_sorts))
        for j in base.judgments
    )
    new_infs = tuple(
        InferSpec(
            r.name,
            tuple((vn, _map_var_sort(vs, smap)) for vn, vs in r.var_sorts),
            tuple(_map_prem(pr, smap, cmap, swaps) for pr in r.premises),
            r.pred,
            tuple(_map_pat(a, smap, cmap, swaps) for a in r.args),
            0,
        )
        for r in base.inferences
    )
    new_eqs = tuple(
        EqSpec(
            e.name,
            tuple((vn, _map_sort(vs, smap)) for vn, vs in e.var_sorts),
            tuple(_map_prem(pr, smap, cmap, swaps) for pr in e.premises),
            _map_pat(e.lhs, smap, cmap, swaps),
            _map_pat(e.rhs, smap, cmap, swaps),
            e.type_params, 0,
        )
        for e in base.equations
    )
    new_rws = tuple(
        RwSpec(
            r.name,
            tuple((vn, _map_sort(vs, smap)) for vn, vs in r.var_sorts),
            tuple(_map_prem(pr, smap, cmap, swaps) for pr in r.premises),
            _map_pat(r.lhs, smap, cmap, swaps),
            _map_pat(r.rhs, smap, cmap, swaps),
            r.type_params, 0,
        )
        for r in base.rewrites
    )
    new_congs = []
    for cg in base.congruences:
        new_slot = cg.slot_idx
        if cg.ctor_name in swaps:
            new_slot = 1 - cg.slot_idx
        new_congs.append(CongSpec(cg.name, cmap.get(cg.ctor_name, cg.ctor_name), new_slot, cg.bare_coll_syntax, 0))
    return LangSpec(
        name=new_name, sorts=new_sorts, ctors=tuple(new_ctors),
        param_sorts=base.param_sorts, judgments=new_judgs,
        inferences=new_infs, equations=new_eqs, rewrites=new_rws,
        congruences=tuple(new_congs), has_extension=False,
    )


def test_one_exports_repl_lang(rng: random.Random, idx: int, work: Path) -> tuple[int, list[str], list[str], int]:
    for _ in range(30):
        base, b_terms, b_jqs = gen_random_lang_p2(rng, idx, allow_multi_coll=False)
        if not base.has_extension and not base.param_sorts:
            break

    smap: dict[str, str] = {}
    if rng.random() < 0.85:
        smap["S0"] = "R0"
    if "S1" in base.sorts and rng.random() < 0.65:
        smap["S1"] = "R1"
    test_old_sort_refusal = ("S0" in smap) and (rng.random() < 0.5)

    cmap: dict[str, str] = {}
    swaps: set[str] = set()
    repl_lines: list[str] = []

    for c in base.ctors:
        if c.is_coll_ctor or c.type_params:
            continue
        if c.name == "P0" and len(c.params) == 2 and all(isinstance(p, PlainParam) for p in c.params):
            if rng.random() < 0.85:
                p0, p1 = c.params
                assert isinstance(p0, PlainParam) and isinstance(p1, PlainParam)
                cmap["P0"] = "SwapP0"
                swaps.add("P0")
                r0 = _map_sort(p0.sort, smap)
                r1 = _map_sort(p1.sort, smap)
                rr = _map_sort(c.result_sort, smap)
                repl_lines.append(f'P0 => SwapP0 . {p1.name}:{r1}, {p0.name}:{r0} |- "sp0" {p1.name} {p0.name} : {rr};')
        elif c.name == "K0_0" and rng.random() < 0.70:
            cmap["K0_0"] = "NewK0"
            rr = _map_sort(c.result_sort, smap)
            repl_lines.append(f'K0_0 => NewK0 . |- "nk0" : {rr};')
        elif c.name == "U0" and len(c.params) == 1 and isinstance(c.params[0], PlainParam) and rng.random() < 0.65:
            p0 = c.params[0]
            cmap["U0"] = "NewU0"
            r0 = _map_sort(p0.sort, smap)
            rr = _map_sort(c.result_sort, smap)
            repl_lines.append(f'U0 => NewU0 . {p0.name}:{r0} |- "nu0" {p0.name} : {rr};')

    export_items = [f"{s} => {smap[s]};" if s in smap else f"{s};" for s in base.sorts]

    base_lines = _print_theory_body(base, stage=0, include_types=True)
    flat_spec = transform_lang_er(base, smap, cmap, swaps, f"ERFlat_{idx}")
    flat_lines = _print_theory_body(flat_spec, stage=0, include_types=True)
    flat_terms = [(_map_sort(s, smap), _map_term(t, smap, cmap, swaps)) for s, t in b_terms]
    flat_jqs = [(pr, tuple(_map_term(a, smap, cmap, swaps) for a in args)) for pr, args in b_jqs]

    er_sections = [f"    Exports {{ {' '.join(export_items)} }}"]
    if repl_lines:
        er_sections.append("    Replacements {\n      " + "\n      ".join(repl_lines) + "\n    }")

    bad_old_block = ""
    if test_old_sort_refusal:
        bad_old_block = (
            '  Theory BadDown(e:ERMod) {\n'
            '    e\n'
            '    Terms { BadBox . p:R0 |- "bb" p : R0; }\n'
            '    Rewrites { BadOpen . x:S0 |- "BadBox"(x) ~> x; }\n'
            '  }\n'
            '  Theory BadCheck() { BadDown(ERMod()) }\n'
        )

    mod_txt = (
        f"Module ERMod_{idx} {{\n"
        f"  Theory ERBase() {{\n" + "\n".join(base_lines) + "\n  }\n"
        f"  Theory ERMod() {{\n    ERBase()\n" + "\n".join(er_sections) + "\n  }\n"
        f"  Theory ERFlat() {{\n" + "\n".join(flat_lines) + "\n  }\n"
        f"{bad_old_block}"
        f"  theory ERMod()\n"
        f"}}\n"
    )

    rep = compare_language(
        flat_spec, flat_terms, work, f"er_{idx}",
        judg_queries=flat_jqs, cetta_mod_text=mod_txt,
        check_modal=False, check_missed=False, check_monotonicity=False,
        budget=40000,
    )
    checks = rep.checks + 2
    wrongs = list(rep.wrongs)
    missed = list(rep.missed)
    lit_owners = len(rep.literal_owners_diffs)

    # Check negative Export law: old sort name S0 must be refused downstream after S0 => R0!
    mod_p = work / f"er_{idx}.module"
    if test_old_sort_refusal:
        checks += 1
        ok_bad, msg_bad = compile_named_theory(mod_p, "BadCheck", work, f"er_{idx}_bad")
        if ok_bad:
            wrongs.append(f"er_{idx} EXPORT OLD-SORT LEAK: BadCheck using renamed-away S0 compiled OK!")
    mf = json.dumps(str(mod_p))
    got = run_metta([
        f'!(import! &self {json.dumps(str(LIB_MODAL))})',
        '(= (id:m) (interpret (sorts) (operators) (judgments)))',
        f'!(RES "m2f" (gslt:check-transform-map-in steps ({mf} "ERMod") ({mf} "ERFlat") LNil (id:m) ""))',
        f'!(RES "f2m" (gslt:check-transform-map-in steps ({mf} "ERFlat") ({mf} "ERMod") LNil (id:m) ""))',
    ], work, f"er_{idx}_eqv")
    for k in ("m2f", "f2m"):
        if not got.get(k, "").startswith("(TheoryMapWitnesses "):
            wrongs.append(f"er_{idx} ERMod<->ERFlat {k} NOT approved: {got.get(k, '')[:140]}")

    return checks, wrongs, missed, lit_owners


# =============================================================================
# FAMILY D: COMBINED STACK (INDUCTIVES + SORTPARAMS + \/ + EXPORTS + REPLACEMENTS)
# =============================================================================

def test_one_combined_stack(rng: random.Random, idx: int, work: Path) -> tuple[int, list[str], list[str]]:
    has_eq_ab = rng.random() < 0.4
    has_rw_ab = not has_eq_ab
    has_wrap = rng.random() < 0.7
    has_bag_ext2 = rng.random() < 0.7
    swap_pair = rng.random() < 0.8

    pair_repl = 'Pair => View . right:Val, left:Val |- "v" right left : Val;' if swap_pair else 'Pair => View . left:Val, right:Val |- "v" left right : Val;'
    ind_sp = IndSpec(
        name=f"Comb_{idx}",
        two_index=False,
        has_sort_params=True,
        has_wrap=has_wrap,
        has_eq_ab=has_eq_ab,
        has_rw_ab=has_rw_ab,
        has_rw_bc=True,
        has_rw_wrap_gated=has_wrap,
        chk_has_cz=True,
        chk_has_cs=True,
        chk_has_ca=True,
        chk_has_all_b=False,
        has_depth=True,
        has_poly_beta=True,
    )

    bag_terms = 'Pool . xs:HashBag(Term) |- "{" xs sep(",") "}" : Term;' if has_bag_ext2 else ""
    bag_rws = 'BagStep . r:HashBag(Term) |- "Pool"({"A"(), ...r}) ~> "Pool"({"B"(), ...r});' if has_bag_ext2 else ""

    mod_txt = f'''Module CombMod_{idx} {{
  Theory Base() {{
    Types {{ Term; }}
    Terms {{
      A . |- "a" : Term;
      B . |- "b" : Term;
      C . |- "c" : Term;
      Pair . left:Term, right:Term |- "p" left right : Term;
    }}
    Inductives {{
      Nat parameters () indices () : Type {{ Z () : Nat; S (n : Nat) : Nat; }}
      BoxI parameters () indices (n : Nat) : Type {{
        MkZ () : BoxI Z;
        MkS (n : Nat, b : BoxI n) : BoxI (S n);
        MkA (n : Nat) : BoxI n;
        MkB (n : Nat) : BoxI n;
        MkC (n : Nat) : BoxI n;
        {"Wrap (n : Nat, b : BoxI n) : BoxI n;" if has_wrap else ""}
      }}
    }}
    Rewrites {{
      SelL . x:Term, y:Term |- "Pair"(x, y) ~> x;
    }}
  }}
  Theory ExtInd(b:Base) {{
    b
    Types {{ BoxP(X); }}
    Terms {{
      MkP[X] . x:X |- "mkp" x : BoxP(X);
      UnP[X] . b:BoxP(X) |- "unp" b : X;
    }}
    Judgments {{
      chk[n : Nat, b : BoxI n];
      depth[n : Nat, b : BoxI n] -> [r : Nat];
    }}
    Inferences {{
      CZ . |- chk("Z"(), "MkZ"());
      CS[n : Nat, b : BoxI n] | chk(n, b) |- chk("S"(n), "MkS"(n, b));
      CA[n : Nat] |- chk(n, "MkA"(n));
      DZ . |- depth("Z"(), "MkZ"(), "Z"());
      DS[n : Nat, b : BoxI n, r : Nat] | depth(n, b, r) |- depth("S"(n), "MkS"(n, b), "S"(r));
      DA[n : Nat] |- depth(n, "MkA"(n), n);
    }}
    {"Equations { EqAB . n:Nat |- \"MkA\"(n) = \"MkB\"(n); }" if has_eq_ab else ""}
    Rewrites {{
      {"FlipAB . n:Nat |- \"MkA\"(n) ~> \"MkB\"(n);" if has_rw_ab else ""}
      StepBC . n:Nat |- "MkB"(n) ~> "MkC"(n);
      {"Unwrap : if chk(n, b) then \"Wrap\"(n, b) ~> b;" if has_wrap else ""}
      BetaP[X] . x:X |- "UnP"("MkP"(x)) ~> x;
    }}
  }}
  Theory ExtTerm(b:Base) {{
    b
    {"Terms { " + bag_terms + " }" if bag_terms else ""}
    Rewrites {{
      StepAB . |- "A"() ~> "B"();
      {bag_rws}
    }}
  }}
  Theory Joined(b:Base) {{ (ExtInd(b) \\/ ExtTerm(b)) }}
  Theory Top() {{
    Joined(Base())
    Exports {{ Term => Val; Nat; BoxI; BoxP; }}
    Replacements {{
      {pair_repl}
      C => Fin . |- "fin" : Val;
    }}
  }}
  theory Top()
}}
'''
    mod_p = work / f"comb_{idx}.module"
    mod_p.write_text(mod_txt)
    ok, tc_txt = compile_named_theory(mod_p, "Top", work, f"comb_{idx}_top")
    if not ok:
        return 1, [f"comb_{idx} Top compile failed: {tc_txt}"], []

    suffix = "_" if '(telescope "Nat_"' in tc_txt else ""
    ref = InductiveRefCalc(ind_sp)
    checks = 0
    wrongs: list[str] = []
    missed: list[str] = []

    z, s0 = ("Z",), ("S", ("Z",))
    chk_cases = [
        (z, ("MkZ",)),
        (s0, ("MkS", z, ("MkZ",))),
        (z, ("MkS", z, ("MkZ",))),  # ill-indexed
        (s0, ("MkZ",)),             # ill-indexed
    ]
    out_c = parse_batch_queries(run_tcalc(
        tc_txt,
        "\n".join("(query chk " + " ".join(ind_term_to_tcalc(a, suffix) for a in t) + ")" for t in chk_cases),
        work, f"comb_{idx}_chk", "budget=60000",
    ), "chk")
    if len(out_c) != len(chk_cases):
        wrongs.append(f"comb_{idx} chk len mismatch: {len(out_c)} != {len(chk_cases)}")
    else:
        for tup, (st, _) in zip(chk_cases, out_c):
            checks += 1
            exp = ref.eval_chk(*tup)
            if exp and st != "answered":
                wrongs.append(f"comb_{idx} chk{tup}: exp answered, got {st}")
            elif not exp and st == "answered":
                wrongs.append(f"comb_{idx} ILL-INDEXED chk{tup} falsely answered!")

    prof = "internal=equational,budget=60000" if has_eq_ab else "budget=60000"
    poly_goals = [
        ('(successors "Val" ("UnP" "Val" ("MkP" "Val" ("Fin"))))', {('Fin',)}),
        (f'(successors "Nat{suffix}" ("UnP" "Nat{suffix}" ("MkP" "Nat{suffix}" ("Z"))))', {('Z',)}),
        (f'(successors ("BoxI{suffix}" ("Z")) ("UnP" ("BoxI{suffix}" ("Z")) ("MkP" ("BoxI{suffix}" ("Z")) ("MkZ"))))', {('MkZ',)}),
    ]
    if swap_pair:
        poly_goals.append(('(successors "Val" ("View" ("B") ("A")))', {('A',)}))
    else:
        poly_goals.append(('(successors "Val" ("View" ("B") ("A")))', {('B',)}))
    if has_bag_ext2:
        poly_goals.append(('(successors "Val" ("Pool" ("Fin") ("A")))', {('Pool', ('B',), ('Fin',)), ('Pool', ('Fin',), ('B',))}))

    for j, (g, exp_set) in enumerate(poly_goals):
        checks += 1
        lines = run_tcalc(tc_txt, g, work, f"comb_{idx}_g{j}", prof)
        raw_s, comp, err = parse_successors(lines)
        if err:
            wrongs.append(f"comb_{idx} {g} ERR: {err}")
            continue
        got_t = {parse_ind_tcalc_term(_parse_sexpr(s), suffix) for s in raw_s}
        if not got_t or not got_t.issubset(exp_set):
            wrongs.append(f"comb_{idx} {g}: got {got_t}, exp subset of {exp_set}")

    checks += 1
    bad_g = f'(successors ("BoxI{suffix}" ("Z")) ("UnP" ("BoxI{suffix}" ("Z")) ("MkP" ("BoxI{suffix}" ("Z")) ("MkA" ("S" ("Z"))))))'
    lines_bad = run_tcalc(tc_txt, bad_g, work, f"comb_{idx}_bad", prof)
    bad_s, _, bad_e = parse_successors(lines_bad)
    if bad_e or bad_s or not any(l.startswith("(successors refused") for l in lines_bad):
        wrongs.append(f"comb_{idx} ILL-INDEXED poly trap expected (successors refused), got succs={bad_s} err={bad_e} lines={lines_bad[-1:]}!")
    bad_p = f'(prove ("BoxI{suffix}" ("Z")) ("UnP" ("BoxI{suffix}" ("Z")) ("MkP" ("BoxI{suffix}" ("Z")) ("MkA" ("S" ("Z"))))) ~> ("MkA" ("S" ("Z"))))'
    plines_bad = run_tcalc(tc_txt, bad_p, work, f"comb_{idx}_badp", prof)
    if not any(l.startswith("(proof refused") for l in plines_bad):
        wrongs.append(f"comb_{idx} ILL-INDEXED poly prove NOT refused: {plines_bad[-1:]}")

    return checks, wrongs, missed


# =============================================================================
# MAIN DRIVER
# =============================================================================

def run_layers_fuzz(
    ind: int = 60,
    join: int = 60,
    er: int = 60,
    comb: int = 40,
    seed: int = 20261216,
    jobs: int = 3,
    work_root: Path | None = None,
    quiet: bool = False,
) -> tuple[int, dict[str, Any]]:
    tmp_ctx = tempfile.TemporaryDirectory(prefix="tcalc_layers_") if work_root is None else None
    try:
        base_work = Path(tmp_ctx.name) if tmp_ctx is not None else Path(work_root)
        work = base_work / f"layers_s{seed}"
        work.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()

        tasks: list[tuple[str, int, int]] = []
        master = random.Random(seed)
        for i in range(ind):
            tasks.append(("ind", i, master.randint(1, 10**9)))
        for i in range(join):
            tasks.append(("join", i, master.randint(1, 10**9)))
        for i in range(er):
            tasks.append(("er", i, master.randint(1, 10**9)))
        for i in range(comb):
            tasks.append(("comb", i, master.randint(1, 10**9)))

        stats = {
            k: {"langs": 0, "checks": 0, "wrong_langs": 0, "wrongs": 0, "missed": 0, "lit_owners": 0}
            for k in ("ind", "join", "er", "comb")
        }

        def run_one(kind: str, i: int, seed_i: int):
            rng = random.Random(seed_i)
            w = work / f"{kind}_{i:03d}"
            w.mkdir(parents=True, exist_ok=True)
            if kind == "ind":
                sp = gen_random_ind_spec(rng, i)
                c, wr, ms = test_one_inductive_lang(sp, w)
                lo = 0
            elif kind == "join":
                c, wr, ms, lo = test_one_join_lang(rng, i, w)
            elif kind == "er":
                c, wr, ms, lo = test_one_exports_repl_lang(rng, i, w)
            else:
                c, wr, ms = test_one_combined_stack(rng, i, w)
                lo = 0
            if not wr and not ms and lo == 0:
                shutil.rmtree(w, ignore_errors=True)
            return kind, i, c, wr, ms, lo

        done = 0
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(run_one, k, i, s) for k, i, s in tasks]
            for f in as_completed(futs):
                kind, i, c, wr, ms, lo = f.result()
                st = stats[kind]
                st["langs"] += 1
                st["checks"] += c
                st["wrongs"] += len(wr)
                if wr:
                    st["wrong_langs"] += 1
                    for msg in wr[:3]:
                        print(f"  [WRONG] [{kind}#{i}] {msg}", flush=True)
                st["missed"] += len(ms)
                for msg in ms[:2]:
                    print(f"  [MISSED] [{kind}#{i}] {msg}", flush=True)
                st["lit_owners"] += lo
                done += 1
                if not quiet and (done % 20 == 0 or done == len(tasks)):
                    dt = time.monotonic() - t0
                    tot_c = sum(v["checks"] for v in stats.values())
                    tot_w = sum(v["wrongs"] for v in stats.values())
                    tot_m = sum(v["missed"] for v in stats.values())
                    tot_lo = sum(v["lit_owners"] for v in stats.values())
                    print(
                        f"  progress {done:3d}/{len(tasks)} ({dt:5.1f}s): "
                        f"checks={tot_c} WRONG={tot_w} MISSED={tot_m} lit_owners={tot_lo}",
                        flush=True,
                    )

        dt = time.monotonic() - t0
        tot_c = sum(v["checks"] for v in stats.values())
        tot_w = sum(v["wrongs"] for v in stats.values())
        tot_m = sum(v["missed"] for v in stats.values())
        tot_lo = sum(v["lit_owners"] for v in stats.values())
        if not quiet:
            print(f"\n=== EXTENDED-LAYER FUZZ SUMMARY ({dt:.1f}s, {len(tasks)} langs) ===")
            for k in ("ind", "join", "er", "comb"):
                st = stats[k]
                print(
                    f"  {k:5s}: langs={st['langs']:3d}, checks={st['checks']:5d}, "
                    f"WRONG={st['wrongs']:3d} ({st['wrong_langs']} langs), "
                    f"MISSED={st['missed']:3d}, lit_owners={st['lit_owners']:3d}"
                )
            print(f"  TOTAL: langs={len(tasks)}, checks={tot_c}, WRONG={tot_w}, MISSED={tot_m}, lit_owners={tot_lo}")
        if tot_w == 0 and tot_m == 0 and tot_lo == 0:
            shutil.rmtree(work, ignore_errors=True)
        summary = {"langs": len(tasks), "checks": tot_c, "wrong": tot_w, "missed": tot_m, "lit_owners": tot_lo, "by_kind": stats}
        return (0 if tot_w == 0 and tot_m == 0 and tot_lo == 0 else 1), summary
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser(description="Extended ergonomic-layer differential fuzzer.")
    ap.add_argument("--seed", type=int, default=20261216)
    ap.add_argument("--ind", type=int, default=60)
    ap.add_argument("--join", type=int, default=60)
    ap.add_argument("--er", type=int, default=60)
    ap.add_argument("--comb", type=int, default=40)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--cetta", type=Path, default=None, help="Path to cetta binary (default: <repo>/cetta)")
    ap.add_argument("--work", type=Path, default=None, help="Scratch work directory (default: temporary dir)")
    args = ap.parse_args()
    if args.cetta is not None:
        set_cetta(args.cetta)
    rc, _ = run_layers_fuzz(
        ind=args.ind, join=args.join, er=args.er, comb=args.comb,
        seed=args.seed, jobs=args.jobs, work_root=args.work,
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
