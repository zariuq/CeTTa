#!/usr/bin/env python3
r"""Independent textbook outside oracles and single-rule mutation testing for
CeTTa's GSLT -> higher-order Transform pipeline.

Every oracle is implemented directly in pure Python from textbook operational
semantics (sharing no code with CeTTa's module reader, compiler, or internal
term representation) and organized into five groups covering 39 library
languages and fixtures:

  Group 1 (Names & Scope, 8 languages):
    Pi, PiParallel, PiWithoutReplication, PiCaptureExchange,
    PiCaptureWithoutReplication, TwoRestrictions, RhoWithNew, Rholang
  Group 2 (Replication & Recursion, 4 languages):
    CCSRec, CCSRep, CCSScopeRule, CCSWithoutExtrusion
  Group 3 (Functions, Control & Arithmetic, 10 languages):
    Lambda, FullLambda, CallByValue (plain + CEK/control CBV vs CBN),
    TinyML, Lets, DelimitedLabels, CekCapture, CekCollide, Peano, Counting
  Group 4 (Pattern Matching & Regular Expressions, 2 languages):
    RegexCore (against Python re.fullmatch),
    ErlangMatch (plain nondeterministic + ordered first-match dispatch)
  Group 5 (Small Fixtures, 15 fixtures):
    Aliased, Coins, Courier, Crashing, Halting, Levels, Spinner, Wrapped,
    Absorbing, AllOk (Scoped), BinaryBag, Chains (Application),
    SameDepthMatch, StructuralInstance, CCSCapture

Usage:
  python3 tests/tcalc/check_outside_oracles.py <cetta-binary> <work-dir> \
      [--full] [--mutations] [--jobs N] [--only REGEX] [--artifacts-dir PATH]

Default mode runs all 38 in-repo languages/fixtures standalone in under 25 s
(missing files fail loudly). Pass --artifacts-dir PATH to also include the
upstream Rholang.module suite; pass --full for the exhaustive length 0..2 +
length-3 RegexCore suite; pass --mutations to run all single-rule mutations
and assert a 100% kill rate.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess
import time

REPO = Path(__file__).resolve().parents[2]
LIB_MODAL = REPO / "lib/tcalc_gslt_modal_maps.metta"
LIB_DISPATCH = REPO / "lib/tcalc_gslt_dispatch.metta"
LIB_CONTROL = REPO / "lib/tcalc_gslt_control.metta"
LIB_CEK = REPO / "lib/tcalc_gslt_cek.metta"
MODS_ROOT = REPO / "tests/tcalc/modules"
GSLT_MODS = MODS_ROOT / "gslt"
OSLF_MODS = MODS_ROOT / "oslf"


@dataclass(frozen=True)
class Ctx:
    binary: Path
    work: Path
    artifacts: Path | None
    full: bool
    mutations: bool


@dataclass
class LangReport:
    group: str
    name: str
    checks: int = 0
    passed: int = 0
    from_artifacts: bool = False
    wrongs: list[str] = field(default_factory=list)
    mutations_total: int = 0
    mutations_killed: int = 0
    surviving_mutants: list[str] = field(default_factory=list)


# =============================================================================
# LOW-LEVEL CETTA INTERFACE (ONLY SERIALIZED QUERIES — NO SHARED SEMANTICS)
# =============================================================================

def compile_module(ctx: Ctx, mod_path: Path, out_tc: Path, theory: str = "") -> tuple[bool, str]:
    drv = out_tc.with_suffix(".compile.metta")
    drv.write_text(
        f'!(import! &self {json.dumps(str(LIB_MODAL))})\n'
        f'!(let $c (gslt:compile-transform {json.dumps(str(mod_path))} {json.dumps(theory)} LNil) '
        f'(case $c (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(out_tc))} $t) (println! (OK $r $f)))) '
        f'($e (println! (ERR $e))))))\n'
    )
    proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True, timeout=90)
    if proc.returncode != 0 or "(OK " not in proc.stdout or not out_tc.exists():
        return False, (proc.stdout + proc.stderr).strip()[:240]
    return True, out_tc.read_text()


def run_tcalc(
    ctx: Ctx, program_text: str, tail: str, name: str, profile: str = "budget=40000", timeout: int = 35
) -> list[str]:
    p = ctx.work / f"{name}.tcalc"
    p.write_text(program_text + "\n" + tail + "\n")
    cmd = [str(ctx.binary), "--lang", "tcalc"]
    if profile:
        cmd.extend(["--profile", profile])
    cmd.append(str(p))
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return ["ERR:timeout"]
    if proc.returncode != 0:
        err_src = proc.stderr.strip() or proc.stdout.strip()
        err = err_src.splitlines()[0] if err_src else f"rc={proc.returncode}"
        return [f"ERR:{err}"]
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if any(
        l.startswith("(successors undecided") or l.startswith("(proof undecided") or (l.startswith("(queried ") and l.endswith(" undecided)"))
        for l in lines
    ):
        return [f"ERR:UNDECIDED_LAW_VIOLATION:{lines[-1][:120]}"]
    return lines


def proof_status(lines: list[str]) -> str:
    for line in reversed(lines):
        if line.startswith("(proof proved "):
            return "proved"
        if line.startswith("(proof refused "):
            return "refused"
        if line.startswith("(proof unfinished "):
            return "unfinished"
    return f"other:{lines[-1][:70] if lines else '<EMPTY>'}"


def extract_outcomes(lines: list[str]) -> tuple[list[str], bool]:
    outs, fin = [], False
    for line in lines:
        if line.startswith("(outcome ") and line.endswith(")"):
            outs.append(line[len("(outcome "):-1].strip())
        elif "(finished true)" in line:
            fin = True
    return outs, fin


def extract_successors(lines: list[str]) -> tuple[list[str], bool]:
    succs, comp = [], False
    for line in lines:
        if line.startswith("(successor "):
            rest = line[len("(successor "):]
            depth = 0
            for idx, ch in enumerate(rest):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                elif ch == " " and depth == 0:
                    succs.append(rest[:idx].strip())
                    break
        elif line.startswith("(successors complete "):
            comp = True
    return succs, comp


def run_modal_query(
    ctx: Ctx, mod_path: Path, sort: str, term_s: str, formula_s: str, tag: str, budget: int = 30000
) -> str:
    drv = ctx.work / f"{tag}_mod.metta"
    drv.write_text(
        f'!(import! &self {json.dumps(str(LIB_MODAL))})\n'
        f'!(RES "m" (gslt:observe-transform-modal declared '
        f'(at (stage {json.dumps(str(mod_path))} "") "{sort}" {term_s}) {formula_s} LNil {budget}))\n'
    )
    proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True, timeout=60)
    for line in proc.stdout.splitlines():
        s = line.strip()
        if s.startswith('(RES "m" ') and s.endswith(")"):
            v = s[len('(RES "m" '):-1].strip()
            if v.startswith("(modal yes "):
                return "yes"
            if v.startswith("(modal no "):
                return "no"
            if v.startswith("(modal pending "):
                return "pending"
            return f"other:{v[:60]}"
    return "missing"


def run_mutations(
    ctx: Ctx,
    rep: LangReport,
    orig_mod: Path,
    mutations: list[tuple[str, str, str]],
    checker_fn,
    theory: str = "",
    pass_mod_path: bool = False,
):
    if not ctx.mutations:
        return
    orig_text = orig_mod.read_text()
    for idx, (mname, old, new) in enumerate(mutations):
        rep.mutations_total += 1
        if old not in orig_text:
            rep.surviving_mutants.append(f"{mname} (target snippet missing in {orig_mod.name})")
            continue
        m_mod = ctx.work / f"mut_{rep.name}_{idx}_{mname}.module"
        m_tc = ctx.work / f"mut_{rep.name}_{idx}_{mname}.tcalc"
        mut_text = orig_text.replace(old, new, 1)
        if 'import "Rho.module"' in mut_text:
            mut_text = mut_text.replace('import "Rho.module"', f'import {json.dumps(str(orig_mod.parent / "Rho.module"))}')
        if 'import "UnivAlg.module"' in mut_text:
            mut_text = mut_text.replace('import "UnivAlg.module"', f'import {json.dumps(str(orig_mod.parent / "UnivAlg.module"))}')
        m_mod.write_text(mut_text)
        ok, tc_or_err = compile_module(ctx, m_mod, m_tc, theory=theory)
        if not ok:
            rep.mutations_killed += 1
            continue
        mfails = checker_fn(tc_or_err, f"mut_{rep.name}_{idx}", m_mod) if pass_mod_path else checker_fn(tc_or_err, f"mut_{rep.name}_{idx}")
        if mfails:
            rep.mutations_killed += 1
        else:
            rep.surviving_mutants.append(f"{mname} (SURVIVED)")


def require_module(path: Path) -> Path:
    if not path.exists():
        raise FileNotFoundError(f"required module file missing: {path}")
    return path


# =============================================================================
# GROUP 1: NAMES & SCOPE — TEXTBOOK ASYNCHRONOUS MONADIC PI-CALCULUS & RHO
# =============================================================================

def pi_shift_name(n, d: int, cut: int):
    return ("BV", n[1] + d) if n[0] == "BV" and n[1] >= cut else n


def pi_shift(p, d: int, cut: int = 0):
    t = p[0]
    if t == "Nil": return p
    if t == "Out": return ("Out", pi_shift_name(p[1], d, cut), pi_shift_name(p[2], d, cut))
    if t == "Inp": return ("Inp", pi_shift_name(p[1], d, cut), pi_shift(p[2], d, cut + 1))
    if t == "Nu":  return ("Nu", pi_shift(p[1], d, cut + 1))
    if t == "Rep": return ("Rep", pi_shift(p[1], d, cut))
    if t == "Par": return ("Par", tuple(pi_shift(x, d, cut) for x in p[1]))
    raise ValueError(p)


def pi_subst_name(n, k: int, val):
    if n[0] == "BV":
        if n[1] == k: return pi_shift_name(val, k, 0)
        if n[1] > k: return ("BV", n[1] - 1)
    return n


def pi_subst(p, k: int, val):
    t = p[0]
    if t == "Nil": return p
    if t == "Out": return ("Out", pi_subst_name(p[1], k, val), pi_subst_name(p[2], k, val))
    if t == "Inp": return ("Inp", pi_subst_name(p[1], k, val), pi_subst(p[2], k + 1, val))
    if t == "Nu":  return ("Nu", pi_subst(p[1], k + 1, val))
    if t == "Rep": return ("Rep", pi_subst(p[1], k, val))
    if t == "Par": return ("Par", tuple(pi_subst(x, k, val) for x in p[1]))
    raise ValueError(p)


def pi_uses_bv(p, k: int) -> bool:
    t = p[0]
    if t == "Nil": return False
    if t == "Out": return p[1] == ("BV", k) or p[2] == ("BV", k)
    if t == "Inp": return p[1] == ("BV", k) or pi_uses_bv(p[2], k + 1)
    if t == "Nu":  return pi_uses_bv(p[1], k + 1)
    if t == "Rep": return pi_uses_bv(p[1], k)
    if t == "Par": return any(pi_uses_bv(x, k) for x in p[1])
    raise ValueError(p)


def pi_swap_top2_bv(p, d: int = 0):
    def sw_n(n):
        if n == ("BV", d): return ("BV", d + 1)
        if n == ("BV", d + 1): return ("BV", d)
        return n
    t = p[0]
    if t == "Nil": return p
    if t == "Out": return ("Out", sw_n(p[1]), sw_n(p[2]))
    if t == "Inp": return ("Inp", sw_n(p[1]), pi_swap_top2_bv(p[2], d + 1))
    if t == "Nu":  return ("Nu", pi_swap_top2_bv(p[1], d + 1))
    if t == "Rep": return ("Rep", pi_swap_top2_bv(p[1], d))
    if t == "Par": return ("Par", tuple(pi_swap_top2_bv(x, d) for x in p[1]))
    raise ValueError(p)


def pi_norm_par(p):
    t = p[0]
    if t in ("Nil", "Out"): return p
    if t == "Inp": return ("Inp", p[1], pi_norm_par(p[2]))
    if t == "Nu":  return ("Nu", pi_norm_par(p[1]))
    if t == "Rep": return ("Rep", pi_norm_par(p[1]))
    if t == "Par":
        items = []
        for x in p[1]:
            xn = pi_norm_par(x)
            if xn == ("Nil",): continue
            if xn[0] == "Par": items.extend(xn[1])
            else: items.append(xn)
        if not items: return ("Nil",)
        if len(items) == 1: return items[0]
        return ("Par", tuple(sorted(items, key=repr)))
    raise ValueError(p)


def pi_extrude_all(p, drop_unused_nu: bool = True):
    p = pi_norm_par(p)
    t = p[0]
    if t in ("Nil", "Out"):
        return 0, p
    if t == "Inp":
        return 0, ("Inp", p[1], pi_canon(p[2], drop_unused_nu=drop_unused_nu, exchange=False))
    if t == "Rep":
        return 0, ("Rep", pi_canon(p[1], drop_unused_nu=drop_unused_nu, exchange=False))
    if t == "Nu":
        k, body = pi_extrude_all(p[1], drop_unused_nu)
        if drop_unused_nu and not pi_uses_bv(body, k):
            return k, pi_shift(body, -1, k + 1)
        return k + 1, body
    if t == "Par":
        total_k = 0
        elems = []
        for comp in p[1]:
            ki, bi = pi_extrude_all(comp, drop_unused_nu)
            elems = [pi_shift(e, ki, 0) for e in elems]
            bi_shifted = pi_shift(bi, total_k, ki)
            if bi_shifted[0] == "Par":
                elems.extend(bi_shifted[1])
            elif bi_shifted != ("Nil",):
                elems.append(bi_shifted)
            total_k += ki
        if not elems:
            body = ("Nil",)
        elif len(elems) == 1:
            body = elems[0]
        else:
            body = ("Par", tuple(sorted(elems, key=repr)))
        return total_k, body
    raise ValueError(p)


def pi_canon(p, drop_unused_nu: bool = True, exchange: bool = True):
    k, body = pi_extrude_all(p, drop_unused_nu=drop_unused_nu)
    body = pi_norm_par(body)
    if exchange and 2 <= k <= 4:
        seen = {body}
        q = [body]
        while q:
            cur = q.pop(0)
            for pos in range(k - 1):
                sw = pi_norm_par(pi_swap_top2_bv(cur, pos))
                if sw not in seen:
                    seen.add(sw)
                    q.append(sw)
        body = min(seen, key=repr)
    res = body
    for _ in range(k):
        res = ("Nu", res)
    return res


def pi_steps(p, with_extrusion: bool = True, with_exchange: bool = True, with_rep: bool = False) -> set:
    if with_extrusion:
        k, body = pi_extrude_all(p, drop_unused_nu=False)
    else:
        k, body = 0, pi_norm_par(p)

    def raw_steps_body(b) -> set:
        bn = pi_norm_par(b)
        out = set()
        if bn[0] == "Nu":
            for sub in raw_steps_body(bn[1]):
                out.add(("Nu", sub))
            return out
        if bn[0] == "Par":
            elems = list(bn[1])
            expanded_lists = [elems]
            if with_rep:
                for i, el in enumerate(elems):
                    if el[0] == "Rep":
                        expanded_lists.append(elems[:i] + [el[1], el] + elems[i + 1:])
            for elist in expanded_lists:
                flat = []
                for x in elist:
                    xn = pi_norm_par(x)
                    if xn[0] == "Par": flat.extend(xn[1])
                    elif xn != ("Nil",): flat.append(xn)
                for i in range(len(flat)):
                    if flat[i][0] != "Inp": continue
                    _, x_ch, ibody = flat[i]
                    for j in range(len(flat)):
                        if i == j or flat[j][0] != "Out": continue
                        _, y_ch, z_val = flat[j]
                        if x_ch == y_ch:
                            rest = [flat[r] for r in range(len(flat)) if r not in (i, j)]
                            out.add(pi_norm_par(("Par", tuple([pi_subst(ibody, 0, z_val)] + rest))))
            if not with_extrusion:
                for i, el in enumerate(elems):
                    for e2 in raw_steps_body(el):
                        out.add(pi_norm_par(("Par", tuple(elems[:i] + [e2] + elems[i + 1:]))))
        elif with_rep and bn[0] == "Rep":
            for s in raw_steps_body(pi_norm_par(("Par", (bn[1], bn)))):
                out.add(s)
        return out

    bodies_to_step = [(k, body)]
    if with_rep and with_extrusion:
        if body[0] == "Rep":
            k2, b2 = pi_extrude_all(("Par", (body[1], body)), drop_unused_nu=False)
            bodies_to_step.append((k + k2, b2))
        elif body[0] == "Par":
            for i, el in enumerate(body[1]):
                if el[0] == "Rep":
                    k2, b2 = pi_extrude_all(
                        ("Par", tuple(list(body[1][:i]) + [el[1], el] + list(body[1][i + 1:]))),
                        drop_unused_nu=False,
                    )
                    bodies_to_step.append((k + k2, b2))

    final = set()
    for kk, bb in bodies_to_step:
        for sb in raw_steps_body(bb):
            cur = sb
            for _ in range(kk):
                cur = ("Nu", cur)
            final.add(
                pi_canon(cur, drop_unused_nu=with_extrusion, exchange=with_exchange)
                if with_extrusion
                else pi_norm_par(cur)
            )
    return final


def pi_name_to_tcalc(n) -> str:
    if n[0] == "BV": return f"^{n[1]}"
    if n[0] == "FN": return f'("{n[1]}")'
    raise ValueError(n)


def pi_to_tcalc(p) -> str:
    t = p[0]
    if t == "Nil": return '("PiNil")'
    if t == "Out": return f'("PiOut" {pi_name_to_tcalc(p[1])} {pi_name_to_tcalc(p[2])})'
    if t == "Inp": return f'("PiInp" {pi_name_to_tcalc(p[1])} (lam {pi_to_tcalc(p[2])}))'
    if t == "Nu":  return f'("PiNu" (lam {pi_to_tcalc(p[1])}))'
    if t == "Rep": return f'("PiRep" {pi_to_tcalc(p[1])})'
    if t == "Par": return '("PiPar" ' + " ".join(pi_to_tcalc(x) for x in p[1]) + ")"
    raise ValueError(p)


def check_pi_suite(
    ctx: Ctx, tc: str, tag: str, *,
    with_extrusion: bool, with_exchange: bool, with_rep: bool,
    capture_exchange_neg: bool = False,
) -> list[str]:
    tc_n = tc + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n(result-sort "Nc" "Name")\n'
    a, b, c = ("FN", "Na"), ("FN", "Nb"), ("FN", "Nc")
    v0, v1 = ("BV", 0), ("BV", 1)
    nil = ("Nil",)
    fails: list[str] = []

    def check_step(cid: str, start, target, expect_proved: bool, budget: int = 35000, multi: bool = False):
        op = "~>*" if multi else "~>"
        st = proof_status(run_tcalc(ctx, tc_n, f'(prove "Proc" {pi_to_tcalc(start)} {op} {pi_to_tcalc(target)})', f"{tag}_{cid}", f"budget={budget}"))
        if expect_proved and st != "proved":
            fails.append(f"{cid}: expected proved, got {st}")
        elif not expect_proved and st == "proved":
            fails.append(f"{cid}: FALSELY PROVED forbidden transition")

    def check_eq(cid: str, lhs, rhs, expect_proved: bool, budget: int = 25000):
        st = proof_status(run_tcalc(ctx, tc_n, f'(prove "Proc" {pi_to_tcalc(lhs)} = {pi_to_tcalc(rhs)})', f"{tag}_{cid}", f"budget={budget}"))
        if expect_proved and st != "proved":
            fails.append(f"{cid}: expected eq proved, got {st}")
        elif not expect_proved and st == "proved":
            fails.append(f"{cid}: FALSELY PROVED forbidden equality")

    p_comm = ("Par", (("Inp", a, ("Out", v0, c)), ("Out", a, b), ("Out", b, c)))
    py_c1 = pi_steps(p_comm, with_extrusion=with_extrusion, with_exchange=with_exchange, with_rep=with_rep)
    exp_c1 = ("Par", (("Out", b, c), ("Out", b, c)))
    assert pi_canon(exp_c1, drop_unused_nu=with_extrusion, exchange=with_exchange) in py_c1 or exp_c1 in py_c1
    check_step("comm_subst_rest", p_comm, exp_c1, True)
    check_step("comm_no_drop_rest", p_comm, ("Out", b, c), False, budget=12000)
    check_step("comm_no_wrong_subst", p_comm, ("Par", (("Out", a, c), ("Out", b, c))), False, budget=12000)

    p_res = ("Nu", ("Par", (("Inp", v0, ("Out", v0, c)), ("Out", v0, b))))
    check_step("res_cong", p_res, ("Nu", ("Out", b, c)), True)

    p_mob = ("Par", (("Inp", a, ("Out", v0, b)), ("Out", a, c), ("Inp", c, ("Out", v0, a))))
    check_step("mob_2step", p_mob, ("Out", b, a), True, multi=True)

    p_ext = ("Par", (("Nu", ("Par", (("Out", a, v0), ("Inp", v0, ("Out", v0, c))))), ("Inp", a, ("Out", v0, b))))
    exp_ext_1 = ("Nu", ("Par", (("Inp", v0, ("Out", v0, c)), ("Out", v0, b))))
    check_step("scope_extrusion_comm", p_ext, exp_ext_1, expect_proved=with_extrusion, budget=45000 if with_extrusion else 15000)

    p_cap_trap = ("Nu", ("Par", (("Out", v0, v0), ("Nu", ("Inp", v0, nil)))))
    check_step("capture_comm_trap", p_cap_trap, ("Nu", ("Nu", nil)), False, budget=15000)

    lhs_ex = ("Nu", ("Nu", ("Out", v1, v0)))
    rhs_ex = ("Nu", ("Nu", ("Out", v0, v1)))
    if with_exchange:
        check_eq("restriction_exchange_pos", lhs_ex, rhs_ex, True)
    elif capture_exchange_neg:
        check_eq("restriction_exchange_sep_neg", lhs_ex, rhs_ex, False, budget=18000)

    if with_rep:
        p_rep = ("Par", (("Rep", ("Inp", a, ("Out", v0, c))), ("Out", a, b)))
        exp_rep = ("Par", (("Rep", ("Inp", a, ("Out", v0, c))), ("Out", b, c)))
        check_step("rep_comm", p_rep, exp_rep, True, budget=45000)

    if not with_extrusion and not with_rep:
        p_race = ("Par", (("Out", a, b), ("Out", a, c), ("Inp", a, ("Out", v0, a))))
        outs, fin = extract_outcomes(run_tcalc(ctx, tc_n, pi_to_tcalc(p_race), f"{tag}_race_out", "budget=30000"))
        if not (fin and len(outs) == 2 and all("HashBag" not in o for o in outs)):
            fails.append(f"race_direct_outcomes: expected 2 outcomes, got {len(outs)} (fin={fin}): {outs}")
    return fails


def test_pi_family(
    ctx: Ctx, name: str, mod_path: Path, with_ext: bool, with_exch: bool, with_rep: bool, cap_neg: bool, muts: list
) -> LangReport:
    rep = LangReport("Group1_NamesScope", name)
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}")
        return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / f"g1_{name}.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep
    checker = lambda txt, tag: check_pi_suite(
        ctx, txt, tag, with_extrusion=with_ext, with_exchange=with_exch, with_rep=with_rep, capture_exchange_neg=cap_neg
    )
    fails = checker(tc, f"base_{name}")
    n_chk = 7 + (1 if (with_exch or cap_neg) else 0) + (1 if with_rep else 0) + (1 if (not with_ext and not with_rep) else 0)
    rep.checks = n_chk
    rep.passed = n_chk - len(fails)
    rep.wrongs.extend(fails)
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_two_restrictions(ctx: Ctx) -> LangReport:
    rep = LangReport("Group1_NamesScope", "TwoRestrictions")
    mod_path = GSLT_MODS / "TwoRestrictions.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g1_TwoRestrictions.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep

    def checker(txt: str, tag: str) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk(cid: str, goal: str, exp_proved: bool, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp_proved and st != "proved": fails.append(f"{cid}: expected proved, got {st}")
            elif not exp_proved and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        start_both = '("CPar" ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))))) ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))))))'
        ord_12 = '("CNu" (lam ("CNu2" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))))))))'
        ord_21 = '("CNu2" (lam ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^1 ("CNil")))))))))'
        chk("ext_12", f'(prove "Proc" {start_both} = {ord_12})', True)
        chk("ext_21", f'(prove "Proc" {start_both} = {ord_21})', True)
        c_12 = '("CNu" (lam ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))))))))))'
        c_21 = '("CNu2" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))))))))))'
        chk("no_cross_exchange", f'(prove "Proc" {c_12} = {c_21})', False, budget=18000)
        r2_s = '("CNu2" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))))'
        r2_t = '("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))))'
        chk("react_under_cnu2_rest", f'(prove "Proc" {r2_s} ~> {r2_t})', True)
        chk("react_no_drop_rest", f'(prove "Proc" {r2_s} ~> ("CNu2" (lam ("CNil"))))', False, budget=12000)
        se2_s = '("CPar" ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))) ("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil")))))'
        chk("ext2_react", f'(prove "Proc" {se2_s} ~> ("CNu2" (lam ("CNil"))))', True)
        return fails

    fails = checker(tc, "base_TwoRestrictions")
    rep.checks = 6; rep.passed = 6 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_ScopeExtrusion2", '"ScopeExtrusion2" . P:Proc, rest:HashBag(Proc) |- {"CNu2"(^x0.P), ...rest} = "CNu2"(^x0. {P, ...rest});', ""),
        ("drop_ResCong2", 'ResCong2 : if S ~> T then "CNu2"(^.S) ~> "CNu2"(^.T);', ""),
        ("drop_React_rest", '~> {p, q, ...rest};', '~> {p, q};'),
        ("add_cross_exchange", '"RestrictionNil2" .  |- "CNu2"(^."CNil") = "CNil";',
         '"RestrictionNil2" .  |- "CNu2"(^."CNil") = "CNil";\n      "BadCross" . P:Proc |- "CNu"(^x0."CNu2"(^x1.P)) = "CNu2"(^x1."CNu"(^x0.P));'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_rho_with_new(ctx: Ctx) -> LangReport:
    rep = LangReport("Group1_NamesScope", "RhoWithNew")
    mod_path = GSLT_MODS / "RhoWithNew.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g1_RhoWithNew.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep

    world_facts = '''
(result-sort "N0" "Name")
(result-sort "N1" "Name")
(relation-table "FreshAtom" (sorts "World" "Name")
  (tuple ("World0") ("N0"))
  (tuple ("WorldExtend" ("World0") ("N0")) ("N1")))
'''

    def checker(txt: str, tag: str) -> list[str]:
        tc_w = txt + world_facts
        fails = []

        def chk(cid: str, goal: str, exp_proved: bool, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_w, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp_proved and st != "proved": fails.append(f"{cid}: expected proved, got {st}")
            elif not exp_proved and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        z = '("PZero")'
        n_pub = '("NQuote" ("PZero"))'
        w0 = '("World0")'
        w1 = '("WorldExtend" ("World0") ("N0"))'
        w2 = '("WorldExtend" ("WorldExtend" ("World0") ("N0")) ("N1"))'
        chk("alloc_subst", f'(prove "Configuration" ("Config" {w0} ("PNew" (lam ("POutput" ^0 {z})))) ~> ("Config" {w1} ("POutput" ("N0") {z})))', True)
        chk("alloc_no_reuse", f'(prove "Configuration" ("Config" {w1} ("PNew" (lam ("POutput" ^0 {z})))) ~> ("Config" ("WorldExtend" {w1} ("N0")) ("POutput" ("N0") {z})))', False, budget=15000)
        chk("alloc_two_distinct", f'(prove "Configuration" ("Config" {w0} ("PNew" (lam ("PNew" (lam ("PPar" ("POutput" ^1 {z}) ("POutput" ^0 {z}))))))) ~>* ("Config" {w2} ("PPar" ("POutput" ("N0") {z}) ("POutput" ("N1") {z}))))', True)
        disc_s = f'("Config" {w0} ("PPar" ("PNew" (lam ("PPar" ("POutput" {n_pub} ("PDrop" ^0)) ("PInput" ^0 (lam {z}))))) ("PInput" {n_pub} (lam ("POutput" ^0 {z})))))'
        chk("disclosure_full", f'(prove "Configuration" {disc_s} ~>* ("Config" {w1} {z}))', True, budget=300000)
        priv_s = f'("Config" {w0} ("PPar" ("PNew" (lam ("POutput" ^0 {z}))) ("PInput" {n_pub} (lam ("POutput" {n_pub} {z})))))'
        chk("private_isolated", f'(prove "Configuration" {priv_s} ~>* ("Config" {w1} ("POutput" {n_pub} {z})))', False, budget=18000)
        comm_s = f'("Config" {w0} ("PPar" ("POutput" {n_pub} {z}) ("PInput" {n_pub} (lam ("PDrop" ^0)))))'
        chk("compute_comm", f'(prove "Configuration" {comm_s} ~> ("Config" {w0} ("PDrop" {n_pub})))', True)
        return fails

    fails = checker(tc, "base_RhoWithNew")
    rep.checks = 6; rep.passed = 6 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_FreshAtom_guard", '"Allocate" . w:World, p:Proc, n:Name | "FreshAtom"(w,n) |-', '"Allocate" . w:World, p:Proc, n:Name |-'),
        ("drop_AllocatePar_rest", '"Config"("WorldExtend"(w,n),{[n/#0]p,...r});', '"Config"("WorldExtend"(w,n),[n/#0]p);'),
        ("drop_Compute", 'Compute : if p ~> q then "Config"(w,p) ~> "Config"(w,q);', ""),
        ("break_Allocate_subst", '"Config"("WorldExtend"(w,n),[n/#0]p);', '"Config"("WorldExtend"(w,n),"PZero");'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_rholang_upstream(ctx: Ctx) -> LangReport:
    rep = LangReport("Group1_NamesScope", "Rholang_Upstream", from_artifacts=True)
    assert ctx.artifacts is not None
    mod_path = ctx.artifacts / "upstream-authoring-20261008/Rholang.module"
    if not mod_path.exists():
        rep.wrongs.append(f"requested --artifacts-dir missing upstream Rholang.module: {mod_path}")
        return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g1_Rholang.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep

    def checker(txt: str, tag: str) -> list[str]:
        fails = []

        def chk(cid: str, goal: str, exp_proved: bool, budget: int = 40000):
            st = proof_status(run_tcalc(ctx, txt, goal, f"{tag}_{cid}", f"budget={budget}"))
            # A bounded miss is inconclusive. Keep the small first cut and
            # retry positive paths with increasing work before judging them.
            while exp_proved and st == "unfinished" and budget < 1_000_000:
                budget *= 2
                st = proof_status(run_tcalc(ctx, txt, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp_proved and st != "proved": fails.append(f"{cid}: expected proved, got {st}")
            elif not exp_proved and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        z = '("PZero")'
        n0 = '("NQuote" ("PZero"))'
        n1 = '("NQuote" ("POutput" ("NQuote" ("PZero")) ("PZero")))'
        s1 = f'("PPar" ("POutput" {n0} {z}) ("PInput" {n0} (lam ("PDrop" ^0))) ("POutput" {n1} {z}))'
        t1 = f'("PPar" ("PDrop" {n0}) ("POutput" {n1} {z}))'
        chk("rcomm_rest", f'(prove "Proc" {s1} ~> {t1})', True)
        chk("rcomm_no_drop_rest", f'(prove "Proc" {s1} ~> ("PDrop" {n0}))', False, budget=12000)
        chk("rdrop", f'(prove "Proc" ("PDrop" {n0}) ~> {z})', True)
        chk("rcomm_then_rdrop", f'(prove "Proc" {s1} ~>* ("POutput" {n1} {z}))', True)
        s_new = f'("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("PInput" ^0 (lam ("PDrop" ^0))))))'
        chk("rnew_cong", f'(prove "Proc" {s_new} ~> ("PNew" (lam ("PDrop" {n0}))))', True)
        ext_l = f'("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("PNew" (lam ("POutput" ^0 {z}))))))'
        ext_r = f'("PNew" (lam ("PNew" (lam ("PPar" ("POutput" ^1 {z}) ("POutput" ^0 {z}))))))'
        ext_cap = f'("PNew" (lam ("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("POutput" ^0 {z}))))))'
        chk("ext_valid", f'(prove "Proc" {ext_l} = {ext_r})', True)
        chk("ext_no_capture", f'(prove "Proc" {ext_l} = {ext_cap})', False, budget=15000)
        disc_s = f'("PPar" ("PNew" (lam ("PPar" ("POutput" {n0} ("PDrop" ^0)) ("PInput" ^0 (lam {z}))))) ("PInput" {n0} (lam ("POutput" ^0 {z}))))'
        chk("ext_disclosure_comm", f'(prove "Proc" {disc_s} ~>* ("PNew" (lam {z})))', True, budget=60000)
        rep_s = f'("PPar" ("PRepl" ("PInput" {n0} (lam ("PDrop" ^0)))) ("POutput" {n0} {z}))'
        rep_t = f'("PPar" ("PRepl" ("PInput" {n0} (lam ("PDrop" ^0)))) ("PDrop" {n0}))'
        chk("prepl_comm", f'(prove "Proc" {rep_s} ~> {rep_t})', True, budget=45000)
        return fails

    fails = checker(tc, "base_Rholang")
    rep.checks = 9; rep.passed = 9 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_RComm_rest", '(PPar {(subst ^x.p (NQuote q)), ...rest});', '(subst ^x.p (NQuote q));'),
        ("drop_RDrop", 'RDrop : (PDrop (NQuote P)) ~> P;', ""),
        ("drop_RNew", 'RNew : if S ~> T then (PNew ^x.S) ~> (PNew ^x.T);', ""),
        ("drop_ScopeExtrusion", 'if x # Q then (PPar {(PNew ^x.P), Q}) == (PNew ^x.(PPar {P, Q}));', ""),
        ("drop_PRepl_unfold", '(PRepl P) == (PPar {P, (PRepl P)});', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


# =============================================================================
# GROUP 2: REPLICATION & RECURSION — BOUNDED DEPTH-K MILNER CCS
# =============================================================================

def py_ccs_norm(p):
    t = p[0]
    if t in ("Nil", "Call"): return p
    if t == "Rep": return ("Rep", py_ccs_norm(p[1]))
    if t == "Nu": return ("Nu", py_ccs_norm(p[1]))
    if t == "Sum":
        gs = tuple(sorted((g[0], g[1], py_ccs_norm(g[2])) if g[0] != "Tau" else ("Tau", py_ccs_norm(g[1])) for g in p[1]))
        return ("Sum", gs)
    if t == "Par":
        items = []
        for x in p[1]:
            xn = py_ccs_norm(x)
            if xn == ("Nil",): continue
            if xn[0] == "Par": items.extend(xn[1])
            else: items.append(xn)
        if not items: return ("Nil",)
        if len(items) == 1: return items[0]
        return ("Par", tuple(sorted(items, key=repr)))
    raise ValueError(p)


def py_ccs_steps_k(start, k: int, bodies: dict | None = None, with_rep: bool = False) -> dict[int, set]:
    bodies = bodies or {}

    def expand_sum(el):
        if el[0] == "Sum": return el[1]
        if el[0] == "Call" and el[1] in bodies:
            b = bodies[el[1]]
            if b[0] == "Sum": return b[1]
        return ()

    def step1(p, allow_rep: bool = True) -> set:
        pn = py_ccs_norm(p)
        out = set()
        if pn[0] == "Nu":
            for s in step1(pn[1], allow_rep): out.add(py_ccs_norm(("Nu", s)))
            return out
        if pn[0] in ("Sum", "Call"):
            for g in expand_sum(pn):
                if g[0] == "Tau": out.add(py_ccs_norm(g[1]))
            return out
        if with_rep and allow_rep and pn[0] == "Rep":
            return step1(py_ccs_norm(("Par", (pn[1], pn))), allow_rep=False)
        if pn[0] == "Par":
            elems = list(pn[1])
            cand_lists = [elems]
            if with_rep and allow_rep:
                for i, el in enumerate(elems):
                    if el[0] == "Rep":
                        cand_lists.append(elems[:i] + [el[1], el] + elems[i + 1:])
            for elist in cand_lists:
                flat = []
                for x in elist:
                    xn = py_ccs_norm(x)
                    if xn[0] == "Par": flat.extend(xn[1])
                    elif xn != ("Nil",): flat.append(xn)
                for i, el in enumerate(flat):
                    for e2 in step1(el, allow_rep=False):
                        out.add(py_ccs_norm(("Par", tuple(flat[:i] + [e2] + flat[i + 1:]))))
                for i in range(len(flat)):
                    gi_list = expand_sum(flat[i])
                    if not gi_list: continue
                    for j in range(len(flat)):
                        if i == j: continue
                        gj_list = expand_sum(flat[j])
                        if not gj_list: continue
                        for gi in gi_list:
                            if gi[0] != "Act": continue
                            for gj in gj_list:
                                if gj[0] == "CoAct" and gj[1] == gi[1]:
                                    rest = [flat[r] for r in range(len(flat)) if r not in (i, j)]
                                    out.add(py_ccs_norm(("Par", tuple([gi[2], gj[2]] + rest))))
        return out

    layers: dict[int, set] = {0: {py_ccs_norm(start)}}
    for d in range(1, k + 1):
        nxt = set()
        for st in layers[d - 1]:
            nxt.update(step1(st))
        layers[d] = nxt
    return layers


def test_ccs_rec(ctx: Ctx) -> LangReport:
    rep = LangReport("Group2_RepRec", "CCSRec")
    mod_path = OSLF_MODS / "CCSRec.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g2_CCSRec.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    body_table = '''
(result-sort "Na" "Name")
(result-sort "Nb" "Name")
(relation-table "Body" (sorts "Const" "Args" "Proc")
  (tuple ("CZ") ("CArgNil") ("CSum" ((HashBag "Guard") ("CTau" ("CCall" ("CS" ("CZ")) ("CArgNil"))))))
  (tuple ("CS" ("CZ")) ("CArgNil") ("CSum" ((HashBag "Guard") ("CTau" ("CCall" ("CZ") ("CArgNil"))))))
  (tuple ("CS" ("CS" ("CZ"))) ("CArgNil") ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CCall" ("CS" ("CS" ("CZ"))) ("CArgNil"))))))
  (tuple ("CS" ("CS" ("CS" ("CZ")))) ("CArgNil") ("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil")))))))))
'''
    py_bodies = {
        "K0": ("Sum", (("Tau", ("Call", "K1")),)),
        "K1": ("Sum", (("Tau", ("Call", "K0")),)),
        "K2": ("Sum", (("Act", "Na", ("Call", "K2")),)),
        "K3": ("Sum", (("CoAct", "Na", ("Sum", (("Act", "Nb", ("Nil",)),))),)),
    }
    l_cyc = py_ccs_steps_k(("Call", "K0"), 2, bodies=py_bodies)
    assert l_cyc[1] == {("Call", "K1")} and l_cyc[2] == {("Call", "K0")}
    l_cc = py_ccs_steps_k(("Par", (("Call", "K2"), ("Call", "K3"))), 1, bodies=py_bodies)
    assert ("Par", (("Call", "K2"), ("Sum", (("Act", "Nb", ("Nil",)),)))) in l_cc[1]

    k0 = '("CCall" ("CZ") ("CArgNil"))'
    k1 = '("CCall" ("CS" ("CZ")) ("CArgNil"))'
    k2 = '("CCall" ("CS" ("CS" ("CZ"))) ("CArgNil"))'
    k3 = '("CCall" ("CS" ("CS" ("CS" ("CZ")))) ("CArgNil"))'
    b0 = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
    co_a = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
    act_a = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'

    def checker(txt: str, tag: str) -> list[str]:
        tc_b = txt + body_table
        fails = []

        def chk(cid: str, goal: str, exp: bool, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_b, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp and st != "proved": fails.append(f"{cid}: exp proved, got {st}")
            elif not exp and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        chk("call_tau_1", f'(prove "Proc" {k0} ~> {k1})', True)
        chk("call_tau_2", f'(prove "Proc" {k1} ~> {k0})', True)
        chk("call_tau_no_skip", f'(prove "Proc" {k0} ~> {k0})', False, budget=12000)
        chk("call_act_rest", f'(prove "Proc" ("CPar" {k2} {co_a} {b0}) ~> ("CPar" {k2} {b0}))', True)
        chk("call_act_no_drop", f'(prove "Proc" ("CPar" {k2} {co_a} {b0}) ~> {k2})', False, budget=12000)
        chk("call_coact", f'(prove "Proc" ("CPar" {act_a} {k3}) ~> {b0})', True)
        chk("call_call", f'(prove "Proc" ("CPar" {k2} {k3}) ~> ("CPar" {k2} {b0}))', True)
        chk("res_cong_rec", '(prove "Proc" ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNu" (lam ("CNil"))))', True)
        return fails

    fails = checker(tc, "base_CCSRec")
    rep.checks = 8; rep.passed = 8 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_CallTau", '"CallTau" . K:Const, A:Args, p:Proc | "Body"(K, A, "CSum"({"CTau"(p), ...m})) |- "CCall"(K, A) ~> p;', ""),
        ("drop_CallAct_rest", '"CallAct" . K:Const, A:Args, a:Name, p:Proc, q:Proc | "Body"(K, A, "CSum"({"CAct"(a, p), ...m})) |- {"CCall"(K, A), "CSum"({"CCoAct"(a, q), ...n}), ...rest} ~> {p, q, ...rest};',
         '"CallAct" . K:Const, A:Args, a:Name, p:Proc, q:Proc | "Body"(K, A, "CSum"({"CAct"(a, p), ...m})) |- {"CCall"(K, A), "CSum"({"CCoAct"(a, q), ...n}), ...rest} ~> {p, q};'),
        ("break_CallCall", '"CallCall" . K:Const, A:Args, L:Const, B:Args, a:Name, p:Proc, q:Proc | "Body"(K, A, "CSum"({"CAct"(a, p), ...m})), "Body"(L, B, "CSum"({"CCoAct"(a, q), ...n})) |- {"CCall"(K, A), "CCall"(L, B), ...rest} ~> {p, q, ...rest};',
         '"CallCall" . K:Const, A:Args, L:Const, B:Args, a:Name, p:Proc, q:Proc | "Body"(K, A, "CSum"({"CAct"(a, p), ...m})), "Body"(L, B, "CSum"({"CCoAct"(a, q), ...n})) |- {"CCall"(K, A), "CCall"(L, B), ...rest} ~> {p, ...rest};'),
        ("drop_ResCong", 'ResCong : if S ~> T then "CNu"(^.S) ~> "CNu"(^.T);', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_ccs_rep(ctx: Ctx) -> LangReport:
    rep = LangReport("Group2_RepRec", "CCSRep")
    mod_path = OSLF_MODS / "CCSRep.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g2_CCSRep.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    nil = ("Nil",)
    act_a_b = ("Sum", (("Act", "Na", ("Sum", (("Act", "Nb", nil),))),))
    co_a = ("Sum", (("CoAct", "Na", nil),))
    py_r = py_ccs_steps_k(("Par", (("Rep", act_a_b), co_a, co_a)), 2, with_rep=True)
    b_p = ("Sum", (("Act", "Nb", nil),))
    assert ("Par", (("Rep", act_a_b), b_p, co_a)) in py_r[1]
    assert ("Par", (("Rep", act_a_b), b_p, b_p)) in py_r[2]

    def checker(txt: str, tag: str, mp: Path) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk(cid: str, goal: str, exp: bool, budget: int = 45000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp and st != "proved": fails.append(f"{cid}: exp proved, got {st}")
            elif not exp and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        s_tau = '("CSum" ((HashBag "Guard") ("CTau" ("CNil"))))'
        s_a_b = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil")))))))'
        s_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        s_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        s_cob = '("CSum" ((HashBag "Guard") ("CCoAct" ("Nb") ("CNil"))))'

        chk("rep_tau_loop", f'(prove "Proc" ("CRep" {s_tau}) ~> ("CRep" {s_tau}))', True)
        chk("rep_spawn_1", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b}))', True)
        chk("rep_spawn_2a", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_coa} {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b} {s_coa}))', True, budget=55000)
        chk("rep_spawn_2b", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_b} {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b} {s_b}))', True, budget=55000)
        chk("rep_deadlock", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_cob}) ~> ("CPar" ("CRep" {s_a_b}) {s_b}))', False, budget=15000)
        chk("rep_no_drop_rest", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_coa}) ~> {s_b})', False, budget=40000)
        chk("rep_ext_react", f'(prove "Proc" ("CPar" ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))) {s_coa}) ~> ("CNu" (lam ("CNil"))))', True)
        ms = run_modal_query(ctx, mp, "Proc", f'("CRep" {s_tau})', f'(dia (is (point "Proc" ("CRep" {s_tau}))))', f"{tag}_mrep", budget=30000)
        if ms != "yes":
            fails.append(f"modal_rep_tau: expected yes, got {ms}")
        return fails

    fails = checker(tc, "base_CCSRep", mod_path)
    rep.checks = 8; rep.passed = 8 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_RepUnfold", '"ReplicationUnfold" . P:Proc |- "CRep"(P) = {P, "CRep"(P)};', ""),
        ("drop_React_rest", '~> {p, q, ...rest};', '~> {p, q};'),
        ("drop_ScopeExtrusion", '"ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"CNu"(^x0.P), ...rest} = "CNu"(^x0. {P, ...rest});', ""),
        ("drop_Tau", '"Tau" . p:Proc |- "CSum"({"CTau"(p), ...m}) ~> p;', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker, pass_mod_path=True)
    return rep


def test_ccs_scope_rule(ctx: Ctx) -> LangReport:
    rep = LangReport("Group2_RepRec", "CCSScopeRule")
    mod_path = GSLT_MODS / "CCSScopeRule.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g2_CCSScopeRule.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def checker(txt: str, tag: str) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk(cid: str, goal: str, exp: bool, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp and st != "proved": fails.append(f"{cid}: exp proved, got {st}")
            elif not exp and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        p_act = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'
        p_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        p_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        chk("forget_rest", f'(prove "Proc" ("CPar" ("CNu" (lam {p_act})) {p_b}) ~> {p_b})', True)
        chk("forget_extrude_swallow", f'(prove "Proc" ("CPar" ("CNu" (lam {p_act})) {p_b}) ~> ("CNil"))', True)
        chk("react_rest", f'(prove "Proc" ("CPar" {p_act} {p_coa} {p_b}) ~> {p_b})', True)
        chk("react_no_drop_rest", f'(prove "Proc" ("CPar" {p_act} {p_coa} {p_b}) ~> ("CNil"))', False, budget=12000)
        chk("extruded_forget", f'(prove "Proc" ("CNu" (lam ("CPar" {p_act} {p_b}))) ~> {p_b})', True)
        return fails

    fails = checker(tc, "base_CCSScopeRule")
    rep.checks = 5; rep.passed = 5 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_Forget", '"Forget" . p:Proc, rest:HashBag(Proc) |- {"CNu"(^.p), ...rest} ~> {"CNil", ...rest};', ""),
        ("drop_Forget_rest", '{"CNu"(^.p), ...rest} ~> {"CNil", ...rest};', '{"CNu"(^.p), ...rest} ~> "CNil";'),
        ("drop_React_rest", '~> {p, q, ...rest};', '~> {p, q};'),
        ("drop_ScopeExtrusion", '"ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"CNu"(^x0.P), ...rest} = "CNu"(^x0. {P, ...rest});', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_ccs_without_extrusion(ctx: Ctx) -> LangReport:
    rep = LangReport("Group2_RepRec", "CCSWithoutExtrusion")
    mod_path = GSLT_MODS / "CCSWithoutExtrusion.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g2_CCSWithoutExtrusion.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def checker(txt: str, tag: str) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk(cid: str, goal: str, exp: bool, budget: int = 30000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if exp and st != "proved": fails.append(f"{cid}: exp proved, got {st}")
            elif not exp and st == "proved": fails.append(f"{cid}: FALSELY PROVED")

        p_a = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'
        p_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        p_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        chk("react_rest", f'(prove "Proc" ("CPar" {p_a} {p_coa} {p_b}) ~> {p_b})', True)
        chk("react_no_drop", f'(prove "Proc" ("CPar" {p_a} {p_coa} {p_b}) ~> ("CNil"))', False, budget=12000)
        chk("res_cong", f'(prove "Proc" ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNu" (lam ("CNil"))))', True)
        chk("no_extrusion_sep_neg", f'(prove "Proc" ("CPar" ("CNu" (lam {p_a})) {p_coa}) ~> ("CNu" (lam ("CNil"))))', False, budget=18000)
        return fails

    fails = checker(tc, "base_CCSWithoutExtrusion")
    rep.checks = 4; rep.passed = 4 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("add_ScopeExtrusion", '"EmptyUnit" .  |- "CSum"({}) = "CNu"(^y0."CNil");',
         '"EmptyUnit" .  |- "CSum"({}) = "CNu"(^y0."CNil");\n      "ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"CNu"(^x0.P), ...rest} = "CNu"(^x0. {P, ...rest});'),
        ("drop_React_rest", '~> {p, q, ...rest};', '~> {p, q};'),
        ("drop_ResCong", 'ResCong : if S ~> T then "CNu"(^.S) ~> "CNu"(^.T);', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


# =============================================================================
# GROUP 3: FUNCTIONS, CONTROL & ARITHMETIC
# =============================================================================

def lam_shift(e, d: int, cut: int = 0):
    t = e[0]
    if t == "V": return ("V", e[1] + d) if e[1] >= cut else e
    if t == "C": return e
    if t == "L": return ("L", lam_shift(e[1], d, cut + 1))
    if t == "A": return ("A", lam_shift(e[1], d, cut), lam_shift(e[2], d, cut))
    raise ValueError(e)


def lam_subst(e, k: int, val):
    t = e[0]
    if t == "V":
        if e[1] == k: return lam_shift(val, k, 0)
        if e[1] > k: return ("V", e[1] - 1)
        return e
    if t == "C": return e
    if t == "L": return ("L", lam_subst(e[1], k + 1, val))
    if t == "A": return ("A", lam_subst(e[1], k, val), lam_subst(e[2], k, val))
    raise ValueError(e)


def py_lam_nf(e, max_steps: int = 80):
    def step(x):
        if x[0] == "A":
            if x[1][0] == "L":
                return lam_subst(x[1][1], 0, x[2]), True
            f2, ok = step(x[1])
            if ok: return ("A", f2, x[2]), True
            a2, ok = step(x[2])
            if ok: return ("A", x[1], a2), True
            return x, False
        if x[0] == "L":
            b2, ok = step(x[1])
            return (("L", b2), True) if ok else (x, False)
        return x, False
    cur = e
    for _ in range(max_steps):
        cur, ok = step(cur)
        if not ok: break
    return cur


def lam_to_tcalc(e) -> str:
    t = e[0]
    if t == "V": return f"^{e[1]}"
    if t == "C": return f'("{e[1]}")'
    if t == "L": return f'("Lam" (lam {lam_to_tcalc(e[1])}))'
    if t == "A": return f'("App" {lam_to_tcalc(e[1])} {lam_to_tcalc(e[2])})'
    raise ValueError(e)


def test_lambda_family(
    ctx: Ctx, name: str, mod_path: Path, has_ok: bool, expect_deep_cong: bool, muts: list
) -> LangReport:
    rep = LangReport("Group3_Functions", name)
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / f"g3_{name}.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    V = lambda i: ("V", i)
    L = lambda b: ("L", b)
    A = lambda f, x: ("A", f, x)
    I = L(V(0))
    K = L(L(V(1)))
    KI = L(L(V(0)))
    S = L(L(L(A(A(V(2), V(0)), A(V(1), V(0))))))
    c0 = L(L(V(0)))
    c1 = L(L(A(V(1), V(0))))
    succ = L(L(L(A(V(1), A(A(V(2), V(1)), V(0))))))
    u0 = ("C", "Ok") if has_ok else I
    u1 = K

    cases = [
        ("id", A(I, u0)),
        ("capture_avoid_K", A(K, L(V(0)))),
        ("nested_redex_in_arg", A(I, A(I, u0))),
    ]
    if expect_deep_cong:
        cases.extend([
            ("k_sel", A(A(K, u0), u1)),
            ("ki_sel", A(A(KI, u0), u1)),
            ("skk_x", A(A(A(S, K), K), u0)),
            ("church_succ_0", A(succ, c0)),
            ("church_succ_1", A(succ, c1)),
            ("under_lam_beta", L(A(I, V(0)))),
        ])

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        for cid, expr in cases:
            nf = py_lam_nf(expr)
            st = proof_status(run_tcalc(ctx, txt, f'(prove "Term" {lam_to_tcalc(expr)} ~>* {lam_to_tcalc(nf)})', f"{tag}_{cid}", "budget=50000"))
            if st != "proved":
                fails.append(f"{cid}: expected ~>* {lam_to_tcalc(nf)}, got {st}")
        st_neg = proof_status(run_tcalc(ctx, txt, f'(prove "Term" {lam_to_tcalc(A(L(u0), u1))} ~>* {lam_to_tcalc(u1)})', f"{tag}_neg_k", "budget=20000"))
        if st_neg == "proved":
            fails.append("neg_k: FALSELY PROVED (\\x.u0) u1 ~>* u1")
        probe_out = A(A(K, u0), u1) if expect_deep_cong else A(I, u0)
        outs, fin = extract_outcomes(run_tcalc(ctx, txt, lam_to_tcalc(probe_out), f"{tag}_out_k", "budget=20000"))
        if not (fin and outs == [lam_to_tcalc(u0)]):
            fails.append(f"out_k: expected [{lam_to_tcalc(u0)}], got {outs} (fin={fin})")
        if expect_deep_cong:
            st_l = proof_status(run_tcalc(ctx, txt, f'(prove "Term" {lam_to_tcalc(L(A(I, V(0))))} ~> {lam_to_tcalc(I)})', f"{tag}_lam1", "budget=20000"))
            if st_l != "proved":
                fails.append(f"lam1: expected Lam(App(I, ^0)) ~> I, got {st_l}")
        return fails

    fails = checker(tc, f"base_{name}")
    n_chk = len(cases) + 2 + (1 if expect_deep_cong else 0)
    rep.checks = n_chk; rep.passed = n_chk - len(fails); rep.wrongs.extend(fails)
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_call_by_value_with_cek(ctx: Ctx) -> LangReport:
    mod_path = MODS_ROOT / "control/CallByValue.module"
    cbv_muts = [
        ("break_Beta_subst", '~> [argument/#0]body;', '~> argument;'),
        ("drop_Beta", '"Beta" . argument:Term |- "App"("Lam"(^.body), argument) ~> [argument/#0]body;', ""),
    ]
    rep = test_lambda_family(ctx, "CallByValue", mod_path, True, False, cbv_muts)
    if LIB_CONTROL.exists() and LIB_CEK.exists():
        mf = json.dumps(str(mod_path))
        cbv = '(evaluation (values "Lam" "Ok") (strict "App" 0 1))'
        cbn = '(evaluation (values "Lam" "Ok") (strict "App" 0))'
        drv = ctx.work / "g3_cbv_cek.metta"
        drv.write_text(
            f'!(import! &self {json.dumps(str(LIB_CONTROL))})\n'
            f'!(import! &self {json.dumps(str(LIB_CEK))})\n'
            f'!(RES "cbv_val_ctrl" (tcalc:control-observe (observe (target (term "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbv} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Lam\\"(^. #0), \\"Ok\\"))"))\n'
            f'!(RES "cbv_val_cek"  (tcalc:cek-observe     (observe (target (value "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbv} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Lam\\"(^. #0), \\"Ok\\"))"))\n'
            f'!(RES "cbv_stk_ctrl" (tcalc:control-observe (observe (target (term "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbv} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Ok\\", \\"Ok\\"))"))\n'
            f'!(RES "cbv_stk_cek"  (tcalc:cek-observe     (observe (target (value "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbv} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Ok\\", \\"Ok\\"))"))\n'
            f'!(RES "cbn_stk_ctrl" (tcalc:control-observe (observe (target (term "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbn} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Ok\\", \\"Ok\\"))"))\n'
            f'!(RES "cbn_stk_cek"  (tcalc:cek-observe     (observe (target (value "\\"Ok\\"")) (fuel 4000)) {mf} "" LNil {cbn} "Term" "\\"App\\"(\\"Lam\\"(^. \\"Ok\\"), \\"App\\"(\\"Ok\\", \\"Ok\\"))"))\n'
        )
        proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True, timeout=60)
        got = {}
        for line in proc.stdout.splitlines():
            s = line.strip()
            if s.startswith('(RES "') and s.endswith(")"):
                q2 = s.index('"', 6)
                got[s[6:q2]] = s[q2 + 2 : -1].strip()
        for k, exp in (
            ("cbv_val_ctrl", "(observed yes)"), ("cbv_val_cek", "(observed yes)"),
            ("cbv_stk_ctrl", "(observed no)"),  ("cbv_stk_cek", "(observed no)"),
            ("cbn_stk_ctrl", "(observed yes)"), ("cbn_stk_cek", "(observed yes)"),
        ):
            rep.checks += 1
            if got.get(k) == exp:
                rep.passed += 1
            else:
                rep.wrongs.append(f"CBV/CBN {k}: expected {exp}, got {got.get(k, '<MISSING>')}")
    return rep


def py_tinyml_eval(e, max_steps: int = 80):
    def subst(x, k, v):
        t = x[0]
        if t == "V": return v if x[1] == k else (("V", x[1] - 1) if x[1] > k else x)
        if t in ("BoolT", "BoolF"): return x
        if t in ("Inject", "Fst", "Snd", "Thunk"): return (t, subst(x[1], k, v))
        if t == "Lam": return ("Lam", subst(x[1], k + 1, v))
        if t in ("App", "PairV"): return (t, subst(x[1], k, v), subst(x[2], k, v))
        if t == "If": return ("If", subst(x[1], k, v), subst(x[2], k, v), subst(x[3], k, v))
        raise ValueError(x)

    def step(x):
        t = x[0]
        if t == "Inject":
            return (x[1][1], True) if x[1][0] == "Thunk" else (x, False)
        if t == "App":
            if x[1][0] == "Inject" and x[1][1][0] == "Lam" and x[2][0] == "Inject":
                return subst(x[1][1][1], 0, x[2][1]), True
            f2, ok = step(x[1])
            if ok: return ("App", f2, x[2]), True
            a2, ok = step(x[2])
            return (("App", x[1], a2), True) if ok else (x, False)
        if t == "If":
            if x[1] == ("Inject", ("BoolT",)): return x[2], True
            if x[1] == ("Inject", ("BoolF",)): return x[3], True
            c2, ok = step(x[1])
            return (("If", c2, x[2], x[3]), True) if ok else (x, False)
        if t == "Fst":
            if x[1][0] == "Inject" and x[1][1][0] == "PairV": return ("Inject", x[1][1][1]), True
            e2, ok = step(x[1])
            return (("Fst", e2), True) if ok else (x, False)
        if t == "Snd":
            if x[1][0] == "Inject" and x[1][1][0] == "PairV": return ("Inject", x[1][1][2]), True
            e2, ok = step(x[1])
            return (("Snd", e2), True) if ok else (x, False)
        return x, False

    cur = e
    for _ in range(max_steps):
        cur, ok = step(cur)
        if not ok: break
    return cur


def tinyml_to_tcalc(x) -> str:
    t = x[0]
    if t == "V": return f"^{x[1]}"
    if t in ("BoolT", "BoolF"): return f'("{t}")'
    if t in ("Inject", "Fst", "Snd", "Thunk"): return f'("{t}" {tinyml_to_tcalc(x[1])})'
    if t == "Lam": return f'("Lam" (lam {tinyml_to_tcalc(x[1])}))'
    if t in ("App", "PairV"): return f'("{t}" {tinyml_to_tcalc(x[1])} {tinyml_to_tcalc(x[2])})'
    if t == "If": return f'("If" {tinyml_to_tcalc(x[1])} {tinyml_to_tcalc(x[2])} {tinyml_to_tcalc(x[3])})'
    raise ValueError(x)


def test_tinyml(ctx: Ctx) -> LangReport:
    rep = LangReport("Group3_Functions", "TinyML")
    mod_path = OSLF_MODS / "TinyML.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g3_TinyML.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    T, F = ("Inject", ("BoolT",)), ("Inject", ("BoolF",))
    not_fn = ("Inject", ("Lam", ("If", ("Inject", ("V", 0)), F, T)))
    programs = [
        ("if_t", ("If", T, T, F)),
        ("if_f", ("If", F, T, F)),
        ("fst", ("Fst", ("Inject", ("PairV", ("BoolT",), ("BoolF",))))),
        ("snd", ("Snd", ("Inject", ("PairV", ("BoolT",), ("BoolF",))))),
        ("force", ("Inject", ("Thunk", ("If", T, F, T)))),
        ("beta_not_t", ("App", not_fn, T)),
        ("beta_not_f", ("App", not_fn, F)),
    ]

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        for cid, prog in programs:
            exp = tinyml_to_tcalc(py_tinyml_eval(prog))
            outs, fin = extract_outcomes(run_tcalc(ctx, txt, tinyml_to_tcalc(prog), f"{tag}_{cid}", "budget=30000"))
            if not (fin and outs == [exp]):
                fails.append(f"{cid}: expected [{exp}], got {outs} (fin={fin})")
        return fails

    fails = checker(tc, "base_TinyML")
    rep.checks = len(programs); rep.passed = len(programs) - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("swap_IfTrue", '"IfTrue" . t:Expr, e:Expr |- "If"("Inject"("BoolT"), t, e) ~> t;',
         '"IfTrue" . t:Expr, e:Expr |- "If"("Inject"("BoolT"), t, e) ~> e;'),
        ("swap_FstPair", '"FstPair" . a:Val, b:Val |- "Fst"("Inject"("PairV"(a, b))) ~> "Inject"(a);',
         '"FstPair" . a:Val, b:Val |- "Fst"("Inject"("PairV"(a, b))) ~> "Inject"(b);'),
        ("drop_Force", '"Force" . e:Expr |- "Inject"("Thunk"(e)) ~> e;', ""),
        ("break_Beta", '"Beta" . body:Expr, v:Val |- "App"("Inject"("Lam"(^.body)), "Inject"(v)) ~> [v/#0]body;',
         '"Beta" . body:Expr, v:Val |- "App"("Inject"("Lam"(^.body)), "Inject"(v)) ~> "Inject"(v);'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_lets(ctx: Ctx) -> LangReport:
    rep = LangReport("Group3_Functions", "Lets")
    mod_path = GSLT_MODS / "Lets.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g3_Lets.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        for cid, g, exp in (
            ("unfold_dup", '(prove "Proc" ("Let" ("One") (lam ("Pair" ^0 ^0))) = ("Pair" ("One") ("One")))', True),
            ("nested_shadow", '(prove "Proc" ("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^1 ^0))))) = ("Pair" ("Zero") ("One")))', True),
            ("nested_inner", '(prove "Proc" ("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^0 ^0))))) = ("Pair" ("One") ("One")))', True),
            ("neg_order", '(prove "Proc" ("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^1 ^0))))) = ("Pair" ("One") ("Zero")))', False),
        ):
            st = proof_status(run_tcalc(ctx, txt, g, f"{tag}_{cid}", "budget=25000"))
            if exp and st != "proved": fails.append(f"{cid}: got {st}")
            elif not exp and st == "proved": fails.append(f"{cid}: FALSELY PROVED")
        return fails

    fails = checker(tc, "base_Lets")
    rep.checks = 4; rep.passed = 4 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_Unfold", '"Unfold" . v:Proc |- "Let"(v, ^.body) = [v/#0]body;', ""),
        ("const_Unfold", '"Unfold" . v:Proc |- "Let"(v, ^.body) = [v/#0]body;', '"Unfold" . v:Proc |- "Let"(v, ^.body) = v;'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_small_control(ctx: Ctx, name: str, mod_path: Path, start: str, exp_out: str, sort: str, muts: list) -> LangReport:
    rep = LangReport("Group3_Functions", name)
    ok, tc = compile_module(ctx, mod_path, ctx.work / f"g3_{name}.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        outs, fin = extract_outcomes(run_tcalc(ctx, txt, start, f"{tag}_run", "budget=20000"))
        if not (fin and outs == [exp_out]):
            fails.append(f"direct outcomes: exp [{exp_out}], got {outs} (fin={fin})")
        st = proof_status(run_tcalc(ctx, txt, f'(prove "{sort}" {start} ~>* {exp_out})', f"{tag}_p", "budget=20000"))
        if st != "proved":
            fails.append(f"prove ~>* failed: {st}")
        return fails

    fails = checker(tc, f"base_{name}")
    rep.checks = 2; rep.passed = 2 - len(fails); rep.wrongs.extend(fails)
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_peano(ctx: Ctx) -> LangReport:
    rep = LangReport("Group3_Functions", "Peano")
    mod_path = OSLF_MODS / "Peano.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g3_Peano.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def lf_nat(n: int) -> str:
        t = '("Con" ("c:zero"))'
        for _ in range(n): t = f'("App" ("Con" ("c:succ")) {t})'
        return t

    def lf_plus(m: int, n: int) -> str:
        return f'("App" ("App" ("Con" ("c:plus")) {lf_nat(m)}) {lf_nat(n)})'

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        for m in range(4):
            for n in range(4):
                exp = lf_nat(m + n)
                outs, fin = extract_outcomes(run_tcalc(ctx, txt, lf_plus(m, n), f"{tag}_add_{m}_{n}", "budget=40000"))
                if not (fin and outs == [exp]):
                    fails.append(f"plus({m},{n}): exp {m+n}, got {outs} (fin={fin})")
        comb = f'("App" ("Lam" ("Srt" ("SortType")) (lam ("App" ("App" ("Con" ("c:plus")) ^0) {lf_nat(2)}))) {lf_nat(1)})'
        outs, fin = extract_outcomes(run_tcalc(ctx, txt, comb, f"{tag}_beta_add", "budget=40000"))
        if not (fin and outs == [lf_nat(3)]):
            fails.append(f"beta_add: expected 3, got {outs}")
        pi_c = f'("Pi" {lf_plus(1, 1)} (lam ("Srt" ("SortType"))))'
        pi_e = f'("Pi" {lf_nat(2)} (lam ("Srt" ("SortType"))))'
        if proof_status(run_tcalc(ctx, txt, f'(prove "LFTerm" {pi_c} ~>* {pi_e})', f"{tag}_pidom", "budget=30000")) != "proved":
            fails.append("pi_domain_cong failed")
        return fails

    fails = checker(tc, "base_Peano")
    rep.checks = 18; rep.passed = 18 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("break_Rule0", 'Rule0 : "App"("App"("Con"("c:plus"), x), "Con"("c:zero")) ~> x;',
         'Rule0 : "App"("App"("Con"("c:plus"), x), "Con"("c:zero")) ~> "Con"("c:zero");'),
        ("break_Rule1", 'Rule1 : "App"("App"("Con"("c:plus"), x), "App"("Con"("c:succ"), xx)) ~> "App"("Con"("c:succ"), "App"("App"("Con"("c:plus"), x), xx));',
         'Rule1 : "App"("App"("Con"("c:plus"), x), "App"("Con"("c:succ"), xx)) ~> "App"("App"("Con"("c:plus"), x), xx);'),
        ("break_Beta", 'Beta : "App"("Lam"(A, ^.B), X) ~> [X/#0]B;', 'Beta : "App"("Lam"(A, ^.B), X) ~> A;'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def test_counting(ctx: Ctx) -> LangReport:
    rep = LangReport("Group3_Functions", "Counting")
    mod_path = OSLF_MODS / "Counting.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g3_Counting.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    def c_nat(k: int) -> str:
        t = '("Zero")'
        for _ in range(k): t = f'("Succ" {t})'
        return f'("Counter" {t})'

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        for k in range(4):
            st = proof_status(run_tcalc(ctx, txt, f'(prove "State" {c_nat(k)} ~> {c_nat(k+1)})', f"{tag}_s{k}", "budget=15000"))
            if st != "proved": fails.append(f"step {k}->{k+1}: {st}")
        if proof_status(run_tcalc(ctx, txt, f'(prove "State" {c_nat(0)} ~>* {c_nat(3)})', f"{tag}_m03", "budget=20000")) != "proved":
            fails.append("0~>*3 failed")
        if proof_status(run_tcalc(ctx, txt, f'(prove "State" {c_nat(0)} ~> ("Halted"))', f"{tag}_nohalt", "budget=15000")) == "proved":
            fails.append("FALSELY PROVED Counter(0) ~> Halted")
        return fails

    fails = checker(tc, "base_Counting")
    rep.checks = 6; rep.passed = 6 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_Succ", '"Advance" . n:Nat |- "Counter"(n) ~> "Counter"("Succ"(n));', '"Advance" . n:Nat |- "Counter"(n) ~> "Counter"(n);'),
        ("halt_instead", '"Advance" . n:Nat |- "Counter"(n) ~> "Counter"("Succ"(n));', '"Advance" . n:Nat |- "Counter"(n) ~> "Halted";'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


# =============================================================================
# GROUP 4: PATTERN MATCHING & REGEX (re.fullmatch & ERLANG DISPATCH)
# =============================================================================

def rx_word(s: str) -> str:
    cur = '("rx:nil")'
    for ch in reversed(s):
        cur = f'("rx:cons" ("ch:{ch}") {cur})'
    return cur


def test_regex_core(ctx: Ctx) -> LangReport:
    rep = LangReport("Group4_PatternRegex", "RegexCore_vs_PyRe")
    mod_path = OSLF_MODS / "RegexCore.module"
    if not mod_path.exists():
        rep.wrongs.append(f"required module missing: {mod_path}"); return rep
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g4_RegexCore.tcalc", theory="RegexDerivatives")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    alpha = ("a", "b", "c")
    eq_tuples = " ".join(f'(tuple ("ch:{x}") ("ch:{x}"))' for x in alpha)
    ne_tuples = " ".join(f'(tuple ("ch:{x}") ("ch:{y}"))' for x in alpha for y in alpha if x != y)
    scalar_env = (
        "\n" + "\n".join(f'(result-sort "ch:{x}" "Scalar")' for x in alpha)
        + f'\n(relation-table "rx:scalar_eq" (sorts "Scalar" "Scalar") {eq_tuples})'
        + f'\n(relation-table "rx:scalar_ne" (sorts "Scalar" "Scalar") {ne_tuples})\n'
    )

    ZERO = '("rx:zero")'
    EPS = '("rx:epsilon")'
    ANY = '("rx:any")'
    LIT = lambda ch: f'("rx:literal" ("ch:{ch}"))'
    UNI = lambda p, q: f'("rx:union" {p} {q})'
    CAT = lambda p, q: f'("rx:concat" {p} {q})'
    STAR = lambda p: f'("rx:star" {p})'

    regexes = [
        ("zero", ZERO, None),
        ("eps", EPS, r""),
        ("lit_a", LIT("a"), r"a"),
        ("any", ANY, r"."),
        ("a_or_b", UNI(LIT("a"), LIT("b")), r"a|b"),
        ("ab", CAT(LIT("a"), LIT("b")), r"ab"),
        ("a_star", STAR(LIT("a")), r"a*"),
        ("ab_star", STAR(UNI(LIT("a"), LIT("b"))), r"(a|b)*"),
        ("a_star_b", CAT(STAR(LIT("a")), LIT("b")), r"a*b"),
        ("cat_ab_star", STAR(CAT(LIT("a"), LIT("b"))), r"(ab)*"),
        ("ends_a", CAT(STAR(UNI(LIT("a"), LIT("b"))), LIT("a")), r"(a|b)*a"),
        ("any_b", CAT(ANY, LIT("b")), r".b"),
    ]
    if ctx.full:
        words = ["", "a", "b", "c", "aa", "ab", "ac", "ba", "bb", "bc", "ca", "cb", "cc"]
        extra_len3 = [
            ("a_star", STAR(LIT("a")), r"a*", "aaa"),
            ("a_star", STAR(LIT("a")), r"a*", "aab"),
            ("a_star_b", CAT(STAR(LIT("a")), LIT("b")), r"a*b", "aab"),
            ("a_star_b", CAT(STAR(LIT("a")), LIT("b")), r"a*b", "abb"),
            ("cat_ab_star", STAR(CAT(LIT("a"), LIT("b"))), r"(ab)*", "aba"),
            ("any_b", CAT(ANY, LIT("b")), r".b", "cab"),
        ]
    else:
        words = ["", "a", "b", "c", "aa", "ab", "ba", "cb"]
        extra_len3 = [("a_star", STAR(LIT("a")), r"a*", "aaa"), ("a_star_b", CAT(STAR(LIT("a")), LIT("b")), r"a*b", "aab")]

    def check_pair(tc_env: str, tag: str, rname: str, rx_t: str, py_pat: str | None, w: str) -> str | None:
        exp_bool = False if py_pat is None else bool(re.fullmatch(py_pat, w))
        exp_t = '("rx:true")' if exp_bool else '("rx:false")'
        succs, comp = extract_successors(
            run_tcalc(ctx, tc_env, f'(successors "Bool" ("rx:match" {rx_t} {rx_word(w)}))', f"{tag}_{rname}_{w or 'emp'}", "budget=2000000")
        )
        if not (comp and succs == [exp_t]):
            return f"{rname}({w!r}): py_re={exp_bool} exp=[{exp_t}] got={succs} comp={comp}"
        return None

    def checker(txt: str, tag: str, subset: bool = False) -> list[str]:
        tc_env = txt + scalar_env
        if subset:
            for rname, rx_t, py_pat in regexes:
                for w in ("", "a", "b", "ab", "aa", "ba"):
                    err = check_pair(tc_env, tag, rname, rx_t, py_pat, w)
                    if err:
                        return [err]
            return []
        tasks = [(rname, rx_t, py_pat, w) for (rname, rx_t, py_pat) in regexes for w in words] + extra_len3
        with ThreadPoolExecutor(max_workers=4) as subpool:
            res = list(subpool.map(lambda item: check_pair(tc_env, tag, *item), tasks))
        return [e for e in res if e is not None]

    fails = checker(tc, "base_RegexCore", subset=False)
    total = len(regexes) * len(words) + len(extra_len3)
    rep.checks = total; rep.passed = total - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("flip_NULL_STAR", '"NULL-STAR". p:Regex |- "rx:nullable"("rx:star"(p)) ~> "rx:true"();',
         '"NULL-STAR". p:Regex |- "rx:nullable"("rx:star"(p)) ~> "rx:false"();'),
        ("drop_DERIV_CONCAT_NULL_dq", '"rx:union"("rx:concat"(dp, q), dq);', '"rx:concat"(dp, q);'),
        ("flip_DERIV_LIT_EQ", '"rx:derivative"(a, "rx:literal"(expected)) ~> "rx:epsilon"();',
         '"rx:derivative"(a, "rx:literal"(expected)) ~> "rx:zero"();'),
        ("flip_OR_TF", '"OR-TF".  |- "rx:or"("rx:true"(), "rx:false"()) ~> "rx:true"();',
         '"OR-TF".  |- "rx:or"("rx:true"(), "rx:false"()) ~> "rx:false"();'),
        ("flip_AND_TT", '"AND-TT".  |- "rx:and"("rx:true"(), "rx:true"()) ~> "rx:true"();',
         '"AND-TT".  |- "rx:and"("rx:true"(), "rx:true"()) ~> "rx:false"();'),
    ]
    run_mutations(ctx, rep, mod_path, muts, lambda t, tg: checker(t, tg, subset=True), theory="RegexDerivatives")
    return rep


def py_erlang_match(pair: tuple[str, str], order: tuple[str, ...]) -> str:
    l, r = pair
    for arm in order:
        if arm == "CaseA" and l == "TagA": return f'("ResA" ("{r}"))'
        if arm == "CaseB" and r == "TagB": return f'("ResB" ("{l}"))'
        if arm == "Default": return f'("ResDef" ("Pair" ("{l}") ("{r}")))'
    return "NONE"


def py_nondet_match(pair: tuple[str, str], theory: str) -> set[str]:
    l, r = pair
    out = set()
    if theory == "MatchPair":
        if l == "TagA": out.add(f'("ResA" ("{r}"))')
        if r == "TagB": out.add(f'("ResB" ("{l}"))')
        out.add(f'("ResDef" ("Pair" ("{l}") ("{r}")))')
    elif theory == "ExclusiveOk":
        if l == "TagA": out.add(f'("ResA" ("{r}"))')
        if l == "TagB": out.add(f'("ResB" ("{r}"))')
    elif theory == "NonLinear":
        if l == r: out.add('("Same")')
        out.add('("Diff")')
    return out


def test_erlang_match(ctx: Ctx) -> LangReport:
    rep = LangReport("Group4_PatternRegex", "ErlangMatch")
    mod_path = MODS_ROOT / "dispatch/ErlangMatch.module"
    pairs = [("TagA", "TagA"), ("TagA", "TagB"), ("TagB", "TagA"), ("TagB", "TagB")]

    def check_plain_and_dispatch(mp: Path, tag: str) -> list[str]:
        fails = []
        for th in ("MatchPair", "ExclusiveOk", "NonLinear"):
            ok, tc = compile_module(ctx, mp, ctx.work / f"{tag}_{th}.tcalc", theory=th)
            if not ok:
                fails.append(f"{th} compile failed: {tc}"); continue
            for l, r in pairs:
                exp = py_nondet_match((l, r), th)
                outs, fin = extract_outcomes(run_tcalc(ctx, tc, f'("Match" ("Pair" ("{l}") ("{r}")))', f"{tag}_{th}_{l}_{r}", "budget=20000"))
                if not (fin and set(outs) == exp and len(outs) == len(exp)):
                    fails.append(f"{th}({l},{r}): py={sorted(exp)} got={outs}")

        if LIB_DISPATCH.exists():
            mf = json.dumps(str(mp))
            cmds = [f'!(import! &self {json.dumps(str(LIB_DISPATCH))})']
            decl_ab = '(dispatch (head "Match") (mode first-match) (order "CaseA" "CaseB") (otherwise "Default"))'
            decl_ba = '(dispatch (head "Match") (mode first-match) (order "CaseB" "CaseA") (otherwise "Default"))'
            checks_d = []
            for dname, decl, order in (("ab", decl_ab, ("CaseA", "CaseB", "Default")), ("ba", decl_ba, ("CaseB", "CaseA", "Default"))):
                for l, r in pairs:
                    win = py_erlang_match((l, r), order)
                    if win.startswith('("ResA" '): w_s = f'\\"ResA\\"(\\"{r}\\")'
                    elif win.startswith('("ResB" '): w_s = f'\\"ResB\\"(\\"{l}\\")'
                    else: w_s = f'\\"ResDef\\"(\\"Pair\\"(\\"{l}\\", \\"{r}\\"))'
                    k = f"{dname}_{l}_{r}"
                    checks_d.append((k, "(observed yes)"))
                    cmds.append(
                        f'!(RES "{k}" (tcalc:dispatch-observe (observe (target (term "{w_s}")) (modality must)) '
                        f'{mf} "" LNil {decl} "Ans" "\\"Match\\"(\\"Pair\\"(\\"{l}\\", \\"{r}\\"))"))'
                    )
            checks_d.append(("ab_suppress_B", "(observed no)"))
            cmds.append(
                f'!(RES "ab_suppress_B" (tcalc:dispatch-observe (observe (target (term "\\"ResB\\"(\\"TagA\\")"))) '
                f'{mf} "" LNil {decl_ab} "Ans" "\\"Match\\"(\\"Pair\\"(\\"TagA\\", \\"TagB\\"))"))'
            )
            checks_d.append(("ba_suppress_A", "(observed no)"))
            cmds.append(
                f'!(RES "ba_suppress_A" (tcalc:dispatch-observe (observe (target (term "\\"ResA\\"(\\"TagB\\")"))) '
                f'{mf} "" LNil {decl_ba} "Ans" "\\"Match\\"(\\"Pair\\"(\\"TagA\\", \\"TagB\\"))"))'
            )
            drv = ctx.work / f"{tag}_disp.metta"
            drv.write_text("\n".join(cmds) + "\n")
            proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True, timeout=60)
            got = {}
            for line in proc.stdout.splitlines():
                s = line.strip()
                if s.startswith('(RES "') and s.endswith(")"):
                    q2 = s.index('"', 6)
                    got[s[6:q2]] = s[q2 + 2 : -1].strip()
            for k, exp_obs in checks_d:
                if got.get(k) != exp_obs:
                    fails.append(f"dispatch {k}: expected {exp_obs}, got {got.get(k, '<MISSING>')}")
        return fails

    fails = check_plain_and_dispatch(mod_path, "base_ErlangMatch")
    n_chk = 12 + (10 if LIB_DISPATCH.exists() else 0)
    rep.checks = n_chk; rep.passed = n_chk - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("swap_CaseA_B", 'CaseA : "Match"("Pair"("TagA", x)) ~> "ResA"(x);', 'CaseA : "Match"("Pair"("TagA", x)) ~> "ResB"(x);'),
        ("drop_Default", 'Default : "Match"(p) ~> "ResDef"(p);', ""),
        ("break_NonLinear", 'EqArm : "Match"("Pair"(x, x)) ~> "Same";', 'EqArm : "Match"("Pair"(x, y)) ~> "Same";'),
        ("drop_CaseA", 'CaseA : "Match"("Pair"("TagA", x)) ~> "ResA"(x);', ""),
    ]
    run_mutations(ctx, rep, mod_path, muts, lambda _t, tg, mp: check_plain_and_dispatch(mp, tg), theory="MatchPair", pass_mod_path=True)
    return rep


# =============================================================================
# GROUP 5: HAND-WORKED TABLES FOR 15 SMALL FIXTURES
# =============================================================================

def test_group5_fixtures(ctx: Ctx) -> LangReport:
    rep = LangReport("Group5_SmallFixtures", "SmallFixtures_15")
    gslt = GSLT_MODS
    oslf = OSLF_MODS

    specs = [
        ("Aliased", oslf / "Aliased.module", "", [
            ("prove", ('Term', '("A") ~> ("C")', True)),
            ("prove", ('Term', '("B") ~> ("C")', True)),
            ("prove", ('Term', '("C") ~> ("A")', False)),
        ], ("drop_Alias", '"Alias" .  |- "A" = "B";', "")),

        ("Coins", oslf / "Coins.module", "", [
            ("outcomes", ('("Toss")', {'("H")', '("T")'})),
            ("outcomes", ('("Show" ("H"))', {'("H")'})),
            ("outcomes", ('("Show" ("T"))', {'("T")'})),
        ], ("drop_TossT", 'TossT : "Toss" ~> "T";', "")),

        ("Courier", oslf / "Courier.module", "", [
            ("outcomes", ('("Fwd" ("A") ("Nil"))', {'("Send" ("Next" ("A")) ("Nil"))'})),
            ("outcomes", ('("Fwd" ("B") ("Nil"))', {'("Send" ("Next" ("B")) ("Nil"))'})),
        ], ("drop_Next", '"Send"("Next"(n), p);', '"Send"(n, p);')),

        ("Crashing", oslf / "Crashing.module", "", [
            ("prove", ('State', '("Counter" ("Zero")) ~> ("Halted")', True)),
            ("prove", ('State', '("Counter" ("Zero")) ~> ("Counter" ("Succ" ("Zero")))', True)),
            ("prove", ('State', '("Halted") ~> ("Counter" ("Zero"))', False)),
        ], ("drop_Crash", '"Crash" . n:Nat |- "Counter"(n) ~> "Halted";', "")),

        ("Halting", oslf / "Halting.module", "", [
            ("prove", ('State', '("Counter" ("Zero")) ~>* ("Halted")', True)),
            ("prove", ('State', '("Counter" ("Zero")) ~> ("Halted")', False)),
            ("prove", ('State', '("Counter" ("Succ" ("Succ" ("Succ" ("Zero"))))) ~> ("Halted")', True)),
        ], ("early_halt", 'StopAtThree : "Counter"("Succ"("Succ"("Succ"("Zero")))) ~> "Halted";',
            'StopAtThree : "Counter"("Zero") ~> "Halted";')),

        ("Levels", oslf / "Levels.module", "", [
            ("outcomes", ('("Low")', {'("High")'})),
            ("prove", ('Phase', '("Low") ~> ("Mid")', True)),
            ("prove", ('Phase', '("Mid") ~> ("High")', True)),
            ("prove", ('Phase', '("Low") ~> ("High")', False)),
        ], ("drop_MidHigh", 'MidHigh : "Mid" ~> "High";', "")),

        ("Spinner", oslf / "Spinner.module", "", [
            ("prove", ('State', '("Loop") ~> ("Back")', True)),
            ("prove", ('State', '("Back") ~> ("Loop")', True)),
            ("prove", ('State', '("Loop") ~> ("Grow" ("Z"))', True)),
            ("prove", ('State', '("Grow" ("Z")) ~> ("Grow" ("S" ("Z")))', True)),
        ], ("drop_Leave", 'Leave : "Loop" ~> "Grow"("Z");', "")),

        ("Wrapped", oslf / "Wrapped.module", "", [
            ("prove", ('Term', '("Pair" ("Wrap" ("Ok")) ("Err")) ~> ("Ok")', True)),
            ("prove", ('Term', '("Pair" ("Wrap" ("Ok")) ("Err")) ~> ("Err")', False)),
        ], ("swap_First", 'First : "Pair"(x, y) ~> x;', 'First : "Pair"(x, y) ~> y;')),

        ("Absorbing", gslt / "Absorbing.module", "", [
            ("prove", ('Proc', '("Par" ("Chaos") ("Zero")) = ("Chaos")', True)),
            ("prove", ('Proc', '("Tick" ("Par" ("Chaos") ("Zero"))) ~> ("Chaos")', True)),
            ("prove", ('Proc', '("Par" ("Zero") ("Zero")) = ("Chaos")', False)),
        ], ("drop_Absorb", '"Absorb" . P:Proc |- {"Chaos", P} = "Chaos";', "")),

        ("AllOk", gslt / "AllOk.module", "Scoped", [
            ("prove", ('Term', '("Check" ("Items" ("Zero") ("Zero"))) ~> ("Ok")', True)),
            ("prove", ('Term', '("Check" ("Items" ("Zero") ("Succ" ("Zero")))) ~> ("Ok")', False)),
            ("prove", ('Term', '("All" (lam ("Items" ("Zero") ("Zero")))) ~> ("Ok")', True)),
            ("prove", ('Term', '("All" (lam ("Items" ("Zero") ("Succ" ("Zero"))))) ~> ("Ok")', False)),
        ], ("drop_AllUnder", 'AllUnder : if forAll(L, x, x ~> "Ok") then "All"(^.{...L}) ~> "Ok";', "")),

        ("BinaryBag", gslt / "BinaryBag.module", "", [
            ("prove", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Zero"))) ~> ("Zero")', True)),
            ("prove", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Out" ("A"))) ("Out" ("A"))) ~> ("Bag" ("Out" ("A")) ("Out" ("A")))', True)),
            ("prove", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Zero")) ("Out" ("A"))) ~> ("Zero")', False)),
        ], ("drop_Comm_rest", '(Bag {p, ...rest});', '(Bag {p});')),

        ("Chains", gslt / "Chains.module", "Application", [
            ("prove", ('Term', '("App2" ("Lam2" (lam (lam ("Pair" ^1 ^0)))) ("A") ("B")) ~> ("Pair" ("A") ("B"))', True)),
            ("prove", ('Term', '("App2" ("Lam2" (lam (lam ("Pair" ^1 ^0)))) ("A") ("B")) ~> ("Pair" ("B") ("A"))', False)),
            ("outcomes", ('("App2" ("Lam2" (lam (lam ("Pair" ^0 ^1)))) ("A") ("B"))', {'("Pair" ("B") ("A"))'})),
            ("outcomes", ('("Invoke" ("A") ("B"))', {'("App" ("A") ("B"))'})),
        ], ("swap_Beta2_args", '(subst (subst f a) b);', '(subst (subst f b) a);')),

        ("SameDepthMatch", gslt / "SameDepthMatch.module", "", [
            ("prove", ('Term', '("L" (lam ("Pair" ("A") ("A")))) ~> ("Ok")', True)),
            ("prove", ('Term', '("L" (lam ("Pair" ^0 ^0))) ~> ("Ok")', True)),
            ("prove", ('Term', '("L" (lam ("Pair" ("A") ("Ok")))) ~> ("Ok")', False)),
            ("prove", ('Term', '("L" (lam ("Pair" ^0 ("A")))) ~> ("Ok")', False)),
        ], ("linearize_Same", '"Same" . x:Term |- "L"(^."Pair"(x, x)) ~> "Ok";',
            '"Same" . x:Term, y:Term |- "L"(^."Pair"(x, y)) ~> "Ok";')),

        ("StructuralInstance", gslt / "StructuralInstance.module", "", [
            ("outcomes", ('("Out" ("A"))', {'("Zero")'})),
            ("prove", ('Proc', '("Zero") ~> ("Out" ("A"))', False)),
        ], ("drop_Emit", '"Emit" . c:Name |- "Out"(c) ~> "Zero";', "")),

        ("CCSCapture", gslt / "CCSCapture.module", "", [
            ("prove", ('Proc', '("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNil")', True)),
            ("prove", ('Proc', '("CNu" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil"))))))))))) = ("CNu" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))))))))))', False)),
        ], ("restore_swap_Exchange", '"RestrictionExchange" . P:Proc |- "CNu"(^."CNu"(^.P)) = "CNu"(^."CNu"(^.P));',
            '"RestrictionExchange" . P:Proc |- "CNu"(^x0."CNu"(^x1.P)) = "CNu"(^x1."CNu"(^x0.P));')),
    ]

    for fname, fpath, theory, checks, (mname, mold, mnew) in specs:
        if not fpath.exists():
            rep.wrongs.append(f"{fname} required module missing: {fpath}")
            continue
        ok, tc = compile_module(ctx, fpath, ctx.work / f"g5_{fname}.tcalc", theory=theory)
        if not ok:
            rep.wrongs.append(f"{fname} compile failed: {tc}")
            continue

        def run_one(txt: str, tag: str) -> list[str]:
            fails = []
            for k, (mode, spec) in enumerate(checks):
                if mode == "outcomes":
                    start, exp_set = spec
                    outs, fin = extract_outcomes(run_tcalc(ctx, txt, start, f"{tag}_{k}", "budget=25000"))
                    if not (fin and set(outs) == exp_set and len(outs) == len(exp_set)):
                        fails.append(f"{fname}[{k}] outcomes {start}: exp={sorted(exp_set)} got={outs}")
                else:
                    sort, body, exp_ok = spec
                    st = proof_status(run_tcalc(ctx, txt, f'(prove "{sort}" {body})', f"{tag}_{k}", "budget=25000"))
                    if exp_ok and st != "proved": fails.append(f"{fname}[{k}] prove {body}: got {st}")
                    elif not exp_ok and st == "proved": fails.append(f"{fname}[{k}] FALSELY PROVED {body}")
            return fails

        ff = run_one(tc, f"base_g5_{fname}")
        rep.checks += len(checks)
        rep.passed += len(checks) - len(ff)
        rep.wrongs.extend(ff)
        if ctx.mutations:
            rep.mutations_total += 1
            orig = fpath.read_text()
            if mold not in orig:
                rep.surviving_mutants.append(f"{fname}:{mname} (target missing)")
                continue
            mm = ctx.work / f"mut_g5_{fname}_{mname}.module"
            mm.write_text(orig.replace(mold, mnew, 1))
            mok, mtc = compile_module(ctx, mm, ctx.work / f"mut_g5_{fname}_{mname}.tcalc", theory=theory)
            if not mok or run_one(mtc, f"mut_g5_{fname}"):
                rep.mutations_killed += 1
            else:
                rep.surviving_mutants.append(f"{fname}:{mname} (SURVIVED)")
    return rep


# =============================================================================
# CLI & RUNNER
# =============================================================================

def build_jobs(ctx: Ctx) -> list[tuple[str, callable]]:
    pi_muts_full = [
        ("drop_Comm_rest", '~> {[z/#0]body, ...rest};', '~> [z/#0]body;'),
        ("break_Comm_subst", '~> {[z/#0]body, ...rest};', '~> {[x/#0]body, ...rest};'),
        ("drop_ScopeExtrusion", '"ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"PiNu"(^x0.P), ...rest} = "PiNu"(^x0. {P, ...rest});', ""),
        ("identity_Exchange", '"RestrictionExchange" . P:Proc |- "PiNu"(^x0."PiNu"(^x1.P)) = "PiNu"(^x1."PiNu"(^x0.P));',
         '"RestrictionExchange" . P:Proc |- "PiNu"(^."PiNu"(^.P)) = "PiNu"(^."PiNu"(^.P));'),
        ("drop_ResCong", 'ResCong : if S ~> T then "PiNu"(^.S) ~> "PiNu"(^.T);', ""),
    ]
    pi_muts_par = [
        ("drop_Comm_rest", '~> {[z/#0]body, ...rest};', '~> [z/#0]body;'),
        ("break_Comm_subst", '~> {[z/#0]body, ...rest};', '~> {[x/#0]body, ...rest};'),
        ("drop_ResCong", 'ResCong : if S ~> T then "PiNu"(^.S) ~> "PiNu"(^.T);', ""),
        ("add_ScopeExtrusion", 'Equations {\n    }', 'Equations {\n      "ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"PiNu"(^x0.P), ...rest} = "PiNu"(^x0. {P, ...rest});\n    }'),
    ]
    pi_muts_cap = [
        ("restore_swap_Exchange", '"RestrictionExchange" . P:Proc |- "PiNu"(^."PiNu"(^.P)) = "PiNu"(^."PiNu"(^.P));',
         '"RestrictionExchange" . P:Proc |- "PiNu"(^x0."PiNu"(^x1.P)) = "PiNu"(^x1."PiNu"(^x0.P));'),
        ("drop_Comm_rest", '~> {[z/#0]body, ...rest};', '~> [z/#0]body;'),
        ("drop_ScopeExtrusion", '"ScopeExtrusion" . P:Proc, rest:HashBag(Proc) |- {"PiNu"(^x0.P), ...rest} = "PiNu"(^x0. {P, ...rest});', ""),
    ]
    lam_muts = [
        ("break_Beta_subst", '~> [arg/#0]body;', '~> arg;'),
        ("drop_Beta", '"Beta" . body:Term, arg:Term |- "App"("Lam"(^.body), arg) ~> [arg/#0]body;', ""),
    ]
    full_lam_muts = [
        ("break_Beta_subst", '~> [argument/#0]body;', '~> argument;'),
        ("drop_LamBody", 'LamBody : if x ~> y then "Lam"(^.x) ~> "Lam"(^.y);', ""),
    ]

    jobs = [
        ("Pi", lambda: test_pi_family(ctx, "Pi", GSLT_MODS / "Pi.module", True, True, True, False, pi_muts_full)),
        ("PiParallel", lambda: test_pi_family(ctx, "PiParallel", OSLF_MODS / "PiParallel.module", False, False, False, False, pi_muts_par)),
        ("PiWithoutReplication", lambda: test_pi_family(ctx, "PiWithoutReplication", GSLT_MODS / "PiWithoutReplication.module", True, True, False, False, pi_muts_full)),
        ("PiCaptureExchange", lambda: test_pi_family(ctx, "PiCaptureExchange", GSLT_MODS / "PiCaptureExchange.module", True, False, True, True, pi_muts_cap)),
        ("PiCaptureWithoutReplication", lambda: test_pi_family(ctx, "PiCaptureWithoutReplication", GSLT_MODS / "PiCaptureWithoutReplication.module", True, False, False, True, pi_muts_cap)),
        ("TwoRestrictions", lambda: test_two_restrictions(ctx)),
        ("RhoWithNew", lambda: test_rho_with_new(ctx)),
        ("CCSRec", lambda: test_ccs_rec(ctx)),
        ("CCSRep", lambda: test_ccs_rep(ctx)),
        ("CCSScopeRule", lambda: test_ccs_scope_rule(ctx)),
        ("CCSWithoutExtrusion", lambda: test_ccs_without_extrusion(ctx)),
        ("Lambda", lambda: test_lambda_family(ctx, "Lambda", OSLF_MODS / "Lambda.module", False, False, lam_muts)),
        ("FullLambda", lambda: test_lambda_family(ctx, "FullLambda", GSLT_MODS / "FullLambda.module", True, True, full_lam_muts)),
        ("CallByValue", lambda: test_call_by_value_with_cek(ctx)),
        ("TinyML", lambda: test_tinyml(ctx)),
        ("Lets", lambda: test_lets(ctx)),
        ("DelimitedLabels", lambda: test_small_control(ctx, "DelimitedLabels", GSLT_MODS / "DelimitedLabels.module", '("a:b" ("a:b" ("Zero")))', '("Zero")', "E", [("drop_unpack", 'unpack : («a:b» x) ~> x;', "")])),
        ("CekCapture", lambda: test_small_control(ctx, "CekCapture", MODS_ROOT / "cek/CekCapture.module", '("Wrap" ("Wrap" ("Val")))', '("Val")', "Exp", [("drop_Unwrap", 'Unwrap : "Wrap"(cekK) ~> cekK;', "")])),
        ("CekCollide", lambda: test_small_control(ctx, "CekCollide", MODS_ROOT / "cek/CekCollide.module", '("Wrap" ("Wrap" ("Val")))', '("Val")', "Exp", [("drop_Unwrap", 'Unwrap : "Wrap"(x) ~> x;', "")])),
        ("Peano", lambda: test_peano(ctx)),
        ("Counting", lambda: test_counting(ctx)),
        ("RegexCore_vs_PyRe", lambda: test_regex_core(ctx)),
        ("ErlangMatch", lambda: test_erlang_match(ctx)),
        ("SmallFixtures_15", lambda: test_group5_fixtures(ctx)),
    ]
    if ctx.artifacts is not None:
        jobs.insert(7, ("Rholang_Upstream", lambda: test_rholang_upstream(ctx)))
    return jobs


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent textbook outside oracles + mutation testing for GSLT -> Transform.")
    ap.add_argument("cetta", type=Path, help="Path to CeTTa binary")
    ap.add_argument("work", type=Path, help="Scratch directory for compiled modules and query files")
    ap.add_argument("--full", action="store_true", help="Run exhaustive RegexCore length 0..2 + length-3 suite")
    ap.add_argument("--mutations", action="store_true", help="Run single-rule mutations and assert 100% kill rate")
    ap.add_argument("--jobs", type=int, default=6, help="Parallel worker threads (default: 6)")
    ap.add_argument("--only", type=str, default="", help="Regex filter over oracle names")
    ap.add_argument("--artifacts-dir", type=Path, default=None, help="Explicit external artifacts directory to also check upstream Rholang.module")
    args = ap.parse_args()

    binary = args.cetta.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    artifacts = args.artifacts_dir.resolve() if args.artifacts_dir else None
    ctx = Ctx(binary=binary, work=work, artifacts=artifacts, full=args.full, mutations=args.mutations)

    jobs = build_jobs(ctx)
    if args.only:
        pat = re.compile(args.only)
        jobs = [(n, fn) for (n, fn) in jobs if pat.search(n)]

    t0 = time.perf_counter()
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        results = [f.result() for f in [pool.submit(fn) for _, fn in jobs]]
    dt = time.perf_counter() - t0

    mode = ("full" if args.full else "default") + ("+mutations" if args.mutations else "")
    print(f"GSLT outside oracles ({mode}, {dt:.1f}s):")
    tc = tp = tw = tm = tk = 0
    art_c = art_m = 0
    for r in results:
        tc += r.checks; tp += r.passed; tw += len(r.wrongs)
        tm += r.mutations_total; tk += r.mutations_killed
        if r.from_artifacts:
            art_c += r.checks; art_m += r.mutations_total
        mut_s = f", mutants_killed={r.mutations_killed:2d}/{r.mutations_total:2d}" if args.mutations else ""
        tag = " [artifacts-dir]" if r.from_artifacts else ""
        print(f"  {r.name:28s}: checks={r.passed:3d}/{r.checks:3d}, WRONG={len(r.wrongs):2d}{mut_s}{tag}")
        for w in r.wrongs[:10]:
            print(f"    [WRONG] {w}")
        if len(r.wrongs) > 10:
            print(f"    ... ({len(r.wrongs) - 10} more)")
        for sm in r.surviving_mutants:
            print(f"    [SURVIVED] {sm}")

    mut_tot = f", mutations_killed={tk}/{tm} ({100.0 * tk / tm:.1f}%)" if tm else ""
    art_s = (
        f" (includes {art_c} checks" + (f", {art_m} mutations" if args.mutations else "") + " from --artifacts-dir)"
        if ctx.artifacts is not None
        else " (standalone; pass --artifacts-dir to include upstream Rholang)"
    )
    print(f"  Total: checks={tp}/{tc}, WRONG={tw}{mut_tot}{art_s}")
    if tw or (args.mutations and tk < tm):
        return 1
    print("All outside-oracle checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
