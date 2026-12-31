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

Negative checks report decisions and finite searches separately. An unfinished
search tests only that its finite prefix has no forbidden answer. A positive
answer absent from a requested prefix is never a negative decision.

Default mode runs all 38 in-repo languages/fixtures standalone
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

from guest_derivations import display, forms

REPO = Path(__file__).resolve().parents[2]
LIB_MODAL = REPO / "lib/tcalc_gslt_modal_maps.metta"
LIB_DISPATCH = REPO / "lib/tcalc_gslt_cases.metta"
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
    decided_neg: int = 0
    finite_prefix: int = 0
    from_artifacts: bool = False
    wrongs: list[str] = field(default_factory=list)
    mutations_total: int = 0
    mutations_killed: int = 0
    surviving_mutants: list[str] = field(default_factory=list)


# =============================================================================
# LOW-LEVEL CETTA INTERFACE (ONLY SERIALIZED QUERIES — NO SHARED SEMANTICS)
# =============================================================================

def compile_module(ctx: Ctx, mod_path: Path, out_tc: Path, theory: str = "",
                   *, focus: bool = False) -> tuple[bool, str]:
    # Proof, canonicalization and outcome queries use the infer declarations.
    # The fresh-name oracle drives explicit focus continuations instead.
    compiler = "gslt:compile-transform" if focus else "gslt:compile-inferences"
    drv = out_tc.with_suffix(".compile.metta")
    drv.write_text(
        f'!(import! &self {json.dumps(str(LIB_MODAL))})\n'
        f'!(let $c ({compiler} {json.dumps(str(mod_path))} {json.dumps(theory)} LNil) '
        f'(case $c (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(out_tc))} $t) (println! (OK $r $f)))) '
        f'($e (println! (ERR $e))))))\n'
    )
    proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"compiler failed on {mod_path.name} ({proc.returncode}): {proc.stderr[:200]}")
    if "(OK " not in proc.stdout or not out_tc.exists():
        return False, (proc.stdout + proc.stderr).strip()[:240]
    return True, out_tc.read_text()


def run_tcalc(
    ctx: Ctx, program_text: str, tail: str, name: str, profile: str = "budget=40000", timeout: int = 600
) -> list[str]:
    p = ctx.work / f"{name}.tcalc"
    p.write_text(program_text + "\n" + tail + "\n")
    cmd = [str(ctx.binary), "--lang", "tcalc"]
    if profile:
        cmd.extend(["--profile", profile])
    cmd.append(str(p))
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"unresolved timeout for {name}") from exc
    if proc.returncode < 0:
        raise RuntimeError(f"signal {-proc.returncode} running {name}")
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


def targets(lines: list[str], kind: str) -> tuple[list[str], bool]:
    """Accept an entire enumeration only with its matching final marker."""
    if not lines or not re.fullmatch(rf"\({kind} complete \(work [0-9]+\)\)", lines[-1]):
        return [], False
    result = []
    for line in lines[:-1]:
        match forms(line):
            case [("successor", term, _)] if kind == "successors":
                result.append(display(term))
            case [("reached", ("prove", _, _, "~>*", term, _))] if kind == "reachable":
                result.append(display(term))
            case _:
                return [], False
    return result, True


def check_formed(ctx: Ctx, tc: str, sort: str, term: str, tag: str, cid: str, which: str) -> str | None:
    """Confirm term is well-formed at sort via (canonical ...); prevents typos or
    unknown sorts/constructors from masquerading as refused/unfinished negatives."""
    lines = run_tcalc(ctx, tc, f'(canonical "{sort}" {term})', f"{tag}_{cid}_{which}", "budget=20000")
    if any(l.startswith("(canonical checked ") for l in lines):
        return None
    tail = lines[-1][:80] if lines else "<EMPTY>"
    return f"{cid}: {which} endpoint not well-formed at sort {sort!r} ({tail})"


def check_negative_decided(
    ctx: Ctx,
    tc: str,
    sort: str,
    src: str,
    op: str,
    tgt: str,
    tag: str,
    cid: str,
    *,
    budget: int = 20000,
    counts: LangReport | None = None,
) -> str | None:
    """Require an actual negative decision: well-formed endpoints, (proof refused ...)
    PLUS complete finite enumeration ((successors complete ...) for ~> or
    (reachable complete ...) for ~>*) excluding tgt. Unfinished, errors, ill-formed
    endpoints, or incomplete sets fail loudly."""
    st = proof_status(run_tcalc(ctx, tc, f'(prove "{sort}" {src} {op} {tgt})', f"{tag}_{cid}", f"budget={budget}"))
    if st == "proved":
        return f"{cid}: FALSELY PROVED"
    if st != "refused":
        return f"{cid}: expected decided refusal, got {st}"
    for which, term in (("src", src), ("tgt", tgt)):
        err_f = check_formed(ctx, tc, sort, term, tag, cid, which)
        if err_f:
            return err_f
    if op == "~>":
        enum_lines = run_tcalc(ctx, tc, f'(successors "{sort}" {src})', f"{tag}_{cid}_succ", f"budget={budget}")
        items, comp = targets(enum_lines, "successors")
        kind = "successors"
    elif op == "~>*":
        enum_lines = run_tcalc(ctx, tc, f'(reachable "{sort}" {src})', f"{tag}_{cid}_reach", f"budget={budget}")
        items, comp = targets(enum_lines, "reachable")
        kind = "reachable"
    else:
        return f"{cid}: unsupported decided-negative op {op!r}"
    if not comp:
        tail = enum_lines[-1][:80] if enum_lines else "<EMPTY>"
        return f"{cid}: refused prove but {kind} incomplete ({tail})"
    if tgt in items:
        return f"{cid}: target unexpectedly present in complete {kind} set"
    if counts is not None:
        counts.decided_neg += 1
    return None


def check_reachable_excludes(
    ctx: Ctx,
    tc: str,
    sort: str,
    src: str,
    tgt: str,
    tag: str,
    cid: str,
    *,
    budget: int = 25000,
    ref_ok: bool,
    ref_reason: str,
    counts: LangReport | None = None,
) -> str | None:
    """A closed side excludes the other seed, even if its own class is infinite.
    Require the same equality decision in both directions and check the
    finite source component against the independent invariant."""
    if not ref_ok:
        return f"{cid}: independent reference oracle contradicts negative ({ref_reason})"
    for which, term in (("src", src), ("tgt", tgt)):
        err_f = check_formed(ctx, tc, sort, term, tag, cid, which)
        if err_f:
            return err_f
    reach_lines = run_tcalc(ctx, tc, f'(reachable "{sort}" {src})', f"{tag}_{cid}_reach", f"budget={budget}")
    items, comp = targets(reach_lines, "reachable")
    if not comp:
        tail = reach_lines[-1][:80] if reach_lines else "<EMPTY>"
        return f"{cid}: expected complete reachable closure from source, got {tail}"
    if src not in items:
        return f"{cid}: source missing from its own reachable closure: {items}"
    if tgt in items:
        return f"{cid}: FALSELY REACHED {tgt} in complete closure of {src}"
    for direction, (left, right) in enumerate(((src, tgt), (tgt, src))):
        question = f'(prove "{sort}" {left} = {right})'
        st = proof_status(run_tcalc(ctx, tc, question, f"{tag}_{cid}_eq{direction}", f"budget={budget}"))
        if st != "refused":
            return f"{cid}: expected a decision on {question}, got {st}"
    if counts is not None:
        counts.decided_neg += 1
    return None


def check_finite_prefix_safe(
    ctx: Ctx,
    tc: str,
    sort: str,
    src: str,
    op: str,
    tgt: str,
    tag: str,
    cid: str,
    *,
    budget: int,
    ref_ok: bool,
    ref_reason: str,
    counts: LangReport | None = None,
) -> str | None:
    """Bounded finite-prefix safety check where expanding bidirectional equations
    prevent the current C engine from closing the equivalence class. Distinct from
    decided negatives: requires an independent Python reference proof (ref_ok),
    verifies both endpoints are well-formed via (canonical checked ...), rejects
    proved/errors/unknown statuses, and tallies unfinished separately from refused."""
    if not ref_ok:
        return f"{cid}: independent reference oracle contradicts negative ({ref_reason})"
    st = proof_status(run_tcalc(ctx, tc, f'(prove "{sort}" {src} {op} {tgt})', f"{tag}_{cid}", f"budget={budget}"))
    if st == "proved":
        return f"{cid}: FALSELY PROVED"
    if st not in ("refused", "unfinished"):
        return f"{cid}: unexpected status during finite-prefix check: {st}"
    for which, term in (("src", src), ("tgt", tgt)):
        err_f = check_formed(ctx, tc, sort, term, tag, cid, which)
        if err_f:
            return err_f
    if st == "refused":
        if counts is not None:
            counts.decided_neg += 1
        return None
    if counts is not None:
        counts.finite_prefix += 1
    return None


def run_modal_query(
    ctx: Ctx, mod_path: Path, sort: str, term_s: str, formula_s: str, tag: str, budget: int = 30000
) -> str:
    drv = ctx.work / f"{tag}_mod.metta"
    drv.write_text(
        f'!(import! &self {json.dumps(str(LIB_MODAL))})\n'
        f'!(RES "m" (gslt:observe-transform-modal (receipts declared) '
        f'(at (stage {json.dumps(str(mod_path))} "") "{sort}" {term_s}) {formula_s} LNil {budget}))\n'
    )
    proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True)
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
    require_execution: bool = False,
    focus: bool = False,
):
    if not ctx.mutations:
        return
    orig_text = orig_mod.read_text()
    # Keep the original module-relative imports. An unavailable import
    # can otherwise make every mutation appear to have been detected.
    directory = ctx.work / f"modules_{rep.name}"
    directory.mkdir(exist_ok=True)
    for sibling in ("Rho.module", "UnivAlg.module"):
        if f'import "{sibling}"' in orig_text:
            (directory / sibling).write_bytes((orig_mod.parent / sibling).read_bytes())
    for idx, (mname, old, new) in enumerate(mutations):
        rep.mutations_total += 1
        if old not in orig_text:
            rep.surviving_mutants.append(f"{mname} (target snippet missing in {orig_mod.name})")
            continue
        m_mod = directory / f"mut_{rep.name}_{idx}_{mname}.module"
        m_tc = ctx.work / f"mut_{rep.name}_{idx}_{mname}.tcalc"
        mut_text = orig_text.replace(old, new, 1)
        m_mod.write_text(mut_text)
        ok, tc_or_err = compile_module(ctx, m_mod, m_tc, theory=theory, focus=focus)
        if not ok:
            if require_execution or "gslt:invalid" not in tc_or_err or "import of a module" in tc_or_err:
                raise RuntimeError(f"mutation {mname} did not reach its definition: {tc_or_err}")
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
    counts: LangReport | None = None,
) -> list[str]:
    tc_n = tc + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n(result-sort "Nc" "Name")\n'
    a, b, c = ("FN", "Na"), ("FN", "Nb"), ("FN", "Nc")
    v0, v1 = ("BV", 0), ("BV", 1)
    nil = ("Nil",)
    fails: list[str] = []
    decided_steps = not with_extrusion and not with_rep

    def check_step_pos(cid: str, start, target, budget: int = 35000, multi: bool = False):
        op = "~>*" if multi else "~>"
        st = proof_status(run_tcalc(ctx, tc_n, f'(prove "Proc" {pi_to_tcalc(start)} {op} {pi_to_tcalc(target)})', f"{tag}_{cid}", f"budget={budget}"))
        if st != "proved":
            fails.append(f"{cid}: expected proved, got {st}")

    def check_step_neg(cid: str, start, target, *, ref_ok: bool, ref_reason: str, budget: int = 15000):
        src_s, tgt_s = pi_to_tcalc(start), pi_to_tcalc(target)
        if decided_steps:
            if not ref_ok:
                fails.append(f"{cid}: reference oracle contradicts negative ({ref_reason})")
                return
            err = check_negative_decided(ctx, tc_n, "Proc", src_s, "~>", tgt_s, tag, cid, budget=budget, counts=counts)
        else:
            err = check_finite_prefix_safe(
                ctx, tc_n, "Proc", src_s, "~>", tgt_s, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
        if err:
            fails.append(err)

    def check_eq_pos(cid: str, lhs, rhs, budget: int = 25000):
        st = proof_status(run_tcalc(ctx, tc_n, f'(prove "Proc" {pi_to_tcalc(lhs)} = {pi_to_tcalc(rhs)})', f"{tag}_{cid}", f"budget={budget}"))
        if st != "proved":
            fails.append(f"{cid}: expected eq proved, got {st}")

    def check_eq_neg(cid: str, lhs, rhs, *, ref_ok: bool, ref_reason: str, budget: int = 18000):
        err = check_finite_prefix_safe(
            ctx, tc_n, "Proc", pi_to_tcalc(lhs), "=", pi_to_tcalc(rhs), tag, cid,
            budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
        )
        if err:
            fails.append(err)

    canon = lambda p: pi_canon(p, drop_unused_nu=with_extrusion, exchange=with_exchange) if with_extrusion else pi_norm_par(p)

    p_comm = ("Par", (("Inp", a, ("Out", v0, c)), ("Out", a, b), ("Out", b, c)))
    py_c1 = pi_steps(p_comm, with_extrusion=with_extrusion, with_exchange=with_exchange, with_rep=with_rep)
    exp_c1 = ("Par", (("Out", b, c), ("Out", b, c)))
    assert canon(exp_c1) in py_c1 or exp_c1 in py_c1
    check_step_pos("comm_subst_rest", p_comm, exp_c1)
    tgt_drop = ("Out", b, c)
    check_step_neg("comm_no_drop_rest", p_comm, tgt_drop, ref_ok=(canon(tgt_drop) not in py_c1), ref_reason="Out count preserved at 2", budget=12000)
    tgt_wrong = ("Par", (("Out", a, c), ("Out", b, c)))
    check_step_neg("comm_no_wrong_subst", p_comm, tgt_wrong, ref_ok=(canon(tgt_wrong) not in py_c1), ref_reason="free name Na absent from Comm result", budget=12000)

    p_res = ("Nu", ("Par", (("Inp", v0, ("Out", v0, c)), ("Out", v0, b))))
    check_step_pos("res_cong", p_res, ("Nu", ("Out", b, c)))

    p_mob = ("Par", (("Inp", a, ("Out", v0, b)), ("Out", a, c), ("Inp", c, ("Out", v0, a))))
    check_step_pos("mob_2step", p_mob, ("Out", b, a), multi=True)

    p_ext = ("Par", (("Nu", ("Par", (("Out", a, v0), ("Inp", v0, ("Out", v0, c))))), ("Inp", a, ("Out", v0, b))))
    exp_ext_1 = ("Nu", ("Par", (("Inp", v0, ("Out", v0, c)), ("Out", v0, b))))
    if with_extrusion:
        check_step_pos("scope_extrusion_comm", p_ext, exp_ext_1, budget=45000)
    else:
        py_ext = pi_steps(p_ext, with_extrusion=False, with_exchange=False, with_rep=False)
        check_step_neg("scope_extrusion_comm", p_ext, exp_ext_1, ref_ok=(canon(exp_ext_1) not in py_ext), ref_reason="no ScopeExtrusion in PiParallel", budget=15000)

    p_cap_trap = ("Nu", ("Par", (("Out", v0, v0), ("Nu", ("Inp", v0, nil)))))
    py_cap = pi_steps(p_cap_trap, with_extrusion=with_extrusion, with_exchange=with_exchange, with_rep=with_rep)
    check_step_neg("capture_comm_trap", p_cap_trap, ("Nu", ("Nu", nil)), ref_ok=(len(py_cap) == 0), ref_reason="distinct bound channels ^1 != ^0 deadlock", budget=15000)

    lhs_ex = ("Nu", ("Nu", ("Out", v1, v0)))
    rhs_ex = ("Nu", ("Nu", ("Out", v0, v1)))
    if with_exchange:
        check_eq_pos("restriction_exchange_pos", lhs_ex, rhs_ex)
    elif capture_exchange_neg:
        ref_sep = pi_canon(lhs_ex, drop_unused_nu=True, exchange=False) != pi_canon(rhs_ex, drop_unused_nu=True, exchange=False)
        check_eq_neg("restriction_exchange_sep_neg", lhs_ex, rhs_ex, ref_ok=ref_sep, ref_reason="capture-exchange is identity; binder order invariant", budget=18000)

    if with_rep:
        p_rep = ("Par", (("Rep", ("Inp", a, ("Out", v0, c))), ("Out", a, b)))
        exp_rep = ("Par", (("Rep", ("Inp", a, ("Out", v0, c))), ("Out", b, c)))
        check_step_pos("rep_comm", p_rep, exp_rep, budget=45000)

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
    checker = lambda txt, tag, counts=None: check_pi_suite(
        ctx, txt, tag, with_extrusion=with_ext, with_exchange=with_exch, with_rep=with_rep, capture_exchange_neg=cap_neg, counts=counts
    )
    fails = checker(tc, f"base_{name}", counts=rep)
    n_chk = 7 + (1 if (with_exch or cap_neg) else 0) + (1 if with_rep else 0) + (1 if (not with_ext and not with_rep) else 0)
    rep.checks = n_chk
    rep.passed = n_chk - len(fails)
    rep.wrongs.extend(fails)
    run_mutations(ctx, rep, mod_path, muts, checker)
    return rep


def used_channels(source: str, action: str) -> tuple[tuple[str, ...], tuple[int, ...]]:
    """Restriction order and references on a single CCS thread or parallel outputs.

    Fresh slots distinguish sibling binders at the same depth. Ignore unused
    restrictions introduced by the unit equations. Compare the order of the
    remaining slots only for a thread that uses every one of them together.
    """
    tags, uses = [], []

    def walk(t, bound):
        if not isinstance(t, tuple) or not t:
            return
        if t[0] in ('"PRepl"', '"PInput"', '"PiInp"', 'lam'):
            raise ValueError("the restriction test expects a single thread or parallel outputs")
        if t[0] in ('"CNu"', '"CNu2"', '"PNew"'):
            slot = len(tags)
            tags.append(t[0])
            assert t[1][0] == "lam"
            walk(t[1][1], [slot, *bound])
        else:
            if t[0] == action and isinstance(t[1], str) and t[1].startswith("^"):
                uses.append(bound[int(t[1][1:])])
            for term in t:
                walk(term, bound)

    term, = forms(source)
    walk(term, [])
    slots = sorted(set(uses))
    return tuple(tags[i] for i in slots), tuple(slots.index(i) for i in uses)


def unmatched_output(source: str, target: str) -> bool:
    """The quote-normal messages left by any single communication on this flat input."""
    par, = forms(source)
    tgt, = forms(target)
    assert par[0] == '"PPar"'
    inputs = [p for p in par[1:] if p[0] == '"PInput"']
    outputs = [p for p in par[1:] if p[0] == '"POutput"']
    assert len(inputs) == 1 and len(outputs) == len(par) - 2
    # The terms in these quotes are already normal (no QuoteDrop redex).
    channels = [p[1] for p in outputs]
    assert all('"PDrop"' not in display(n) for n in channels)
    return (tgt[0] == '"PDrop"' and inputs[0][1] in channels
            and any(n != inputs[0][1] for n in channels))


def test_two_restrictions(ctx: Ctx) -> LangReport:
    rep = LangReport("Group1_NamesScope", "TwoRestrictions")
    mod_path = GSLT_MODS / "TwoRestrictions.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g1_TwoRestrictions.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: expected proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 18000):
            err = check_finite_prefix_safe(
                ctx, tc_n, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        start_both = '("CPar" ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))))) ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))))))'
        ord_12 = '("CNu" (lam ("CNu2" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))))))))'
        ord_21 = '("CNu2" (lam ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^1 ("CNil")))))))))'
        chk_pos("ext_12", f'(prove "Proc" {start_both} = {ord_12})')
        chk_pos("ext_21", f'(prove "Proc" {start_both} = {ord_21})')
        c_12 = '("CNu" (lam ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))))))))))'
        c_21 = '("CNu2" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))))))))))'
        ref_cross = used_channels(c_12, '"CAct"')[0] != used_channels(c_21, '"CAct"')[0]
        chk_fp("no_cross_exchange", c_12, "=", c_21, ref_ok=ref_cross, ref_reason="used restriction tag order (CNu, CNu2) != (CNu2, CNu)", budget=18000)
        r2_s = '("CNu2" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))))'
        r2_t = '("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))))'
        chk_pos("react_under_cnu2_rest", f'(prove "Proc" {r2_s} ~> {r2_t})')
        # Independent reference: under CNu2, the only complementary pair is ^0 / ~^0; free [Na.0] cannot be dropped.
        r2_py = ("Nu", ("Par", (("Sum", (("Act", "BV0", ("Nil",)),)), ("Sum", (("CoAct", "BV0", ("Nil",)),)), ("Sum", (("Act", "Na", ("Nil",)),)))))
        ref_keep_na = ("Nu", ("Nil",)) not in py_ccs_steps_k(r2_py, 1)[1]
        chk_fp("react_no_drop_rest", r2_s, "~>", '("CNu2" (lam ("CNil")))', ref_ok=ref_keep_na, ref_reason="free CAct(Na) preserved in 1-step React", budget=12000)
        se2_s = '("CPar" ("CNu2" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))) ("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil")))))'
        chk_pos("ext2_react", f'(prove "Proc" {se2_s} ~> ("CNu2" (lam ("CNil"))))')
        return fails

    fails = checker(tc, "base_TwoRestrictions", counts=rep)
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


def py_rho_with_new_reachable(start_cfg, fresh_table: dict) -> tuple[set, set]:
    """Finite closure of the closed allocation examples modulo QuoteDrop and PPar ACU."""
    def norm_n(n):
        if n[0] == "NQuote":
            # Removing a parallel unit can expose a drop.
            p = norm_p(n[1])
            return p[1] if p[0] == "PDrop" else ("NQuote", p)
        return n

    def norm_p(p):
        t = p[0]
        if t == "PZero": return p
        if t == "PDrop": return ("PDrop", norm_n(p[1]))
        if t == "POutput": return ("POutput", norm_n(p[1]), norm_p(p[2]))
        if t == "PInput": return ("PInput", norm_n(p[1]), norm_p(p[2]))
        if t == "PNew": return ("PNew", norm_p(p[1]))
        if t == "PPar":
            items = []
            for x in p[1]:
                xn = norm_p(x)
                if xn == ("PZero",): continue
                if xn[0] == "PPar": items.extend(xn[1])
                else: items.append(xn)
            if not items: return ("PZero",)
            if len(items) == 1: return items[0]
            return ("PPar", tuple(sorted(items, key=repr)))
        raise ValueError(p)

    def subst_n(n, k: int, val):
        if n[0] == "BV":
            if n[1] == k: return val
            return ("BV", n[1] - 1) if n[1] > k else n
        if n[0] == "NQuote": return norm_n(("NQuote", subst_p(n[1], k, val)))
        return n

    def subst_p(p, k: int, val):
        t = p[0]
        if t == "PZero": return p
        if t == "PDrop": return ("PDrop", subst_n(p[1], k, val))
        if t == "POutput": return ("POutput", subst_n(p[1], k, val), subst_p(p[2], k, val))
        if t == "PInput": return ("PInput", subst_n(p[1], k, val), subst_p(p[2], k + 1, val))
        if t == "PNew": return ("PNew", subst_p(p[1], k + 1, val))
        if t == "PPar": return norm_p(("PPar", tuple(subst_p(x, k, val) for x in p[1])))
        raise ValueError(p)

    def step1(cfg) -> set:
        w, p = cfg[0], norm_p(cfg[1])
        out = set()
        fresh_names = fresh_table.get(w, ())
        if p[0] == "PNew":
            for n in fresh_names:
                out.add((("WorldExtend", w, n), norm_p(subst_p(p[1], 0, n))))
        elems = list(p[1]) if p[0] == "PPar" else [p]
        for i, el in enumerate(elems):
            if el[0] == "PNew":
                rest = elems[:i] + elems[i + 1:]
                for n in fresh_names:
                    out.add((("WorldExtend", w, n), norm_p(("PPar", tuple([subst_p(el[1], 0, n)] + rest)))))
        for i, ei in enumerate(elems):
            if ei[0] != "PInput": continue
            for j, ej in enumerate(elems):
                if i == j or ej[0] != "POutput": continue
                if norm_n(ei[1]) == norm_n(ej[1]):
                    rest = [elems[r] for r in range(len(elems)) if r not in (i, j)]
                    q_name = norm_n(("NQuote", ej[2]))
                    out.add((w, norm_p(("PPar", tuple([subst_p(ei[2], 0, q_name)] + rest)))))
        return out

    s0 = (start_cfg[0], norm_p(start_cfg[1]))
    one = step1(s0)
    seen = {s0}
    queue = [s0]
    while queue:
        cur = queue.pop(0)
        for nxt in step1(cur):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return one, seen


def test_rho_with_new(ctx: Ctx) -> LangReport:
    rep = LangReport("Group1_NamesScope", "RhoWithNew")
    mod_path = GSLT_MODS / "RhoWithNew.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g1_RhoWithNew.tcalc", focus=True)
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}")
        return rep

    py_w0 = ("World0",)
    py_w1 = ("WorldExtend", py_w0, ("N0",))
    py_fresh = {py_w0: (("N0",),), py_w1: (("N1",),)}
    py_z = ("PZero",)
    py_npub = ("NQuote", py_z)
    quoted = ("NQuote", ("PPar", (("PDrop", ("N0",)), py_z)))
    _, quoted_states = py_rho_with_new_reachable((py_w0, ("POutput", quoted, py_z)), {})
    assert quoted_states == {(py_w0, ("POutput", ("N0",), py_z))}
    # The reference chooses its own representatives. A runtime name is
    # read only in an answer. Feeding a printed label back as input would
    # turn it into guest text and lose the scope of the allocation.
    def encode(term, names=()):
        op, *args = term
        if op == "BV":
            return names[args[0]]
        if op == "PPar":
            args = list(args[0])
        fields = []
        for i, x in enumerate(args):
            if (op, i) in {("PNew", 0), ("PInput", 1)}:
                v = f"x{len(names)}"
                fields.append(f"({v}. {encode(x, (v, *names))})")
            else:
                fields.append(encode(x, names))
        return "(" + " ".join([json.dumps(op), *fields]) + ")"

    def decode(term, names=()):
        if isinstance(term, str):
            if term in names:
                return "BV", names.index(term)
            m = re.fullmatch(r"ν\[(\d+)\]", term)
            if not m:
                raise ValueError(f"unrecognized name {term}")
            return (f"N{m[1]}",)
        op, *args = term
        if op.endswith("."):
            [body] = args
            return decode(body, (op[:-1], *names))
        label = json.loads(op)
        parts = tuple(decode(x, names) for x in args)
        if label == "PPar":
            return label, tuple(sorted(parts, key=repr))
        return (label, *parts)

    def recv(channel, body):
        return "PInput", channel, body

    def send(channel, body=py_z):
        return "POutput", channel, body

    def par(*ps):
        return "PPar", tuple(ps)

    x, y = ("BV", 0), ("BV", 1)
    observer = recv(py_npub, send(py_npub))
    echo = recv(py_npub, send(x))
    examples = {
        "alloc_subst": ("PNew", send(x)),
        "alloc_two_distinct": ("PNew", ("PNew", par(send(y), send(x)))),
        "private_isolated": par(("PNew", send(x)), observer),
        "public_control": par(("PNew", send(py_npub)), observer),
        "disclosure": par(("PNew", par(send(py_npub, ("PDrop", x)), recv(x, py_z))), echo),
        "undisclosed": par(("PNew", par(send(py_npub), recv(x, py_z))), echo),
        "compute_comm": par(send(py_npub), recv(py_npub, ("PDrop", x))),
    }

    def checker(txt: str, tag: str) -> list[str]:
        fails = []
        follow = """(transform follow (take (visit $p))
            (make (focus "Configuration" $p (r. (@ (visit r))))))"""
        for cid, p in examples.items():
            first, all_states = py_rho_with_new_reachable((py_w0, p), py_fresh)
            start = encode(("Config", py_w0, p))
            for depth, want in [("one", first), ("closure", all_states)]:
                question = (f'(focus "Configuration" (e. {start}) (r. (@ (visit r))))'
                            if depth == "one" else f'{follow}\n(visit (e. {start}))')
                observe = '(transform observe (take (visit $p)) (make (answer (@apply $p unit))))'
                lines = run_tcalc(ctx, txt, observe + "\n" + question, f"{tag}_{cid}_{depth}")
                outs, finished = extract_outcomes(lines)
                got = set()
                if not finished:
                    raise RuntimeError(f"{tag}/{cid}/{depth} incomplete: {lines[-1:]}")
                try:
                    for value in outs:
                        match forms(value):
                            case [("answer", ('"Config"', world, process))]:
                                got.add((decode(world), decode(process)))
                            case [("focus", *_)]:
                                pass
                            case _:
                                raise ValueError(value)
                except (ValueError, KeyError) as err:
                    raise RuntimeError(f"{tag}/{cid}/{depth} malformed: {str(err)[:160]}") from err
                if got != want:
                    fails.append(f"{cid}/{depth} missing {want - got}, extra {got - want}")
        return fails

    fails = checker(tc, "base_RhoWithNew")
    rep.checks = 2 * len(examples)
    rep.passed = rep.checks - len(fails)
    rep.wrongs.extend(fails)
    muts = [
        # A bare output parameter would ask for the entire (infinite)
        # Name sort. Give the faulty allocator one actual public value,
        # so the oracle must distinguish it by execution.
        ("public_root",
         '"Allocate" . w:World, p:Proc, n:Name | "FreshAtom"(w,n) |-\n'
         '        "Config"(w,"PNew"(^.p)) ~> "Config"("WorldExtend"(w,n),[n/#0]p);',
         '"Allocate" . w:World, p:Proc |-\n'
         '        "Config"(w,"PNew"(^.p)) ~> "Config"("WorldExtend"(w,"NQuote"("PZero")),["NQuote"("PZero")/#0]p);'),
        ("drop_AllocatePar_rest", '"Config"("WorldExtend"(w,n),{[n/#0]p,...r});', '"Config"("WorldExtend"(w,n),[n/#0]p);'),
        ("drop_Compute", 'Compute : if p ~> q then "Config"(w,p) ~> "Config"(w,q);', ""),
        ("break_Allocate_subst", '"Config"("WorldExtend"(w,n),[n/#0]p);', '"Config"("WorldExtend"(w,n),"PZero");'),
    ]
    run_mutations(ctx, rep, mod_path, muts, checker, require_execution=True, focus=True)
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

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 40000):
            st = proof_status(run_tcalc(ctx, txt, goal, f"{tag}_{cid}", f"budget={budget}"))
            # A bounded miss is inconclusive. Keep the small first cut and
            # retry positive paths with increasing work before judging them.
            while st == "unfinished" and budget < 1_000_000:
                budget *= 2
                st = proof_status(run_tcalc(ctx, txt, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: expected proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 15000):
            err = check_finite_prefix_safe(
                ctx, txt, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        z = '("PZero")'
        n0 = '("NQuote" ("PZero"))'
        n1 = '("NQuote" ("POutput" ("NQuote" ("PZero")) ("PZero")))'
        s1 = f'("PPar" ("POutput" {n0} {z}) ("PInput" {n0} (lam ("PDrop" ^0))) ("POutput" {n1} {z}))'
        t1 = f'("PPar" ("PDrop" {n0}) ("POutput" {n1} {z}))'
        chk_pos("rcomm_rest", f'(prove "Proc" {s1} ~> {t1})')
        chk_fp("rcomm_no_drop_rest", s1, "~>", f'("PDrop" {n0})',
               ref_ok=unmatched_output(s1, f'("PDrop" {n0})'), ref_reason="unmatched POutput(n1, 0) survives 1-step RComm on n0", budget=12000)
        chk_pos("rdrop", f'(prove "Proc" ("PDrop" {n0}) ~> {z})')
        chk_pos("rcomm_then_rdrop", f'(prove "Proc" {s1} ~>* ("POutput" {n1} {z}))')
        s_new = f'("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("PInput" ^0 (lam ("PDrop" ^0))))))'
        chk_pos("rnew_cong", f'(prove "Proc" {s_new} ~> ("PNew" (lam ("PDrop" {n0}))))')
        ext_l = f'("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("PNew" (lam ("POutput" ^0 {z}))))))'
        ext_r = f'("PNew" (lam ("PNew" (lam ("PPar" ("POutput" ^1 {z}) ("POutput" ^0 {z}))))))'
        ext_cap = f'("PNew" (lam ("PNew" (lam ("PPar" ("POutput" ^0 {z}) ("POutput" ^0 {z}))))))'
        chk_pos("ext_valid", f'(prove "Proc" {ext_l} = {ext_r})')
        chk_fp("ext_no_capture", ext_l, "=", ext_cap,
               ref_ok=len(used_channels(ext_l, '"POutput"')[0]) != len(used_channels(ext_cap, '"POutput"')[0]), ref_reason="distinct bound output channels (2) != aliased channel (1)", budget=15000)
        disc_s = f'("PPar" ("PNew" (lam ("PPar" ("POutput" {n0} ("PDrop" ^0)) ("PInput" ^0 (lam {z}))))) ("PInput" {n0} (lam ("POutput" ^0 {z}))))'
        chk_pos("ext_disclosure_comm", f'(prove "Proc" {disc_s} ~>* ("PNew" (lam {z})))', budget=60000)
        rep_s = f'("PPar" ("PRepl" ("PInput" {n0} (lam ("PDrop" ^0)))) ("POutput" {n0} {z}))'
        rep_t = f'("PPar" ("PRepl" ("PInput" {n0} (lam ("PDrop" ^0)))) ("PDrop" {n0}))'
        chk_pos("prepl_comm", f'(prove "Proc" {rep_s} ~> {rep_t})', budget=45000)
        return fails

    fails = checker(tc, "base_Rholang", counts=rep)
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

    py_k2_rest = py_ccs_steps_k(("Par", (("Call", "K2"), ("Sum", (("CoAct", "Na", ("Nil",)),)), ("Sum", (("Act", "Nb", ("Nil",)),)))), 1, bodies=py_bodies)
    ref_call_no_skip = ("Call", "K0") not in l_cyc[1]
    ref_call_no_drop = ("Call", "K2") not in py_k2_rest[1]

    k0 = '("CCall" ("CZ") ("CArgNil"))'
    k1 = '("CCall" ("CS" ("CZ")) ("CArgNil"))'
    k2 = '("CCall" ("CS" ("CS" ("CZ"))) ("CArgNil"))'
    k3 = '("CCall" ("CS" ("CS" ("CS" ("CZ")))) ("CArgNil"))'
    b0 = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
    co_a = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
    act_a = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        tc_b = txt + body_table
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_b, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: exp proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 12000):
            err = check_finite_prefix_safe(
                ctx, tc_b, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        chk_pos("call_tau_1", f'(prove "Proc" {k0} ~> {k1})')
        chk_pos("call_tau_2", f'(prove "Proc" {k1} ~> {k0})')
        chk_fp("call_tau_no_skip", k0, "~>", k0, ref_ok=ref_call_no_skip, ref_reason="K0 uniquely steps via CallTau to K1", budget=12000)
        chk_pos("call_act_rest", f'(prove "Proc" ("CPar" {k2} {co_a} {b0}) ~> ("CPar" {k2} {b0}))')
        chk_fp("call_act_no_drop", f'("CPar" {k2} {co_a} {b0})', "~>", k2, ref_ok=ref_call_no_drop, ref_reason="free CAct(Nb) preserved in 1-step CallAct", budget=12000)
        chk_pos("call_coact", f'(prove "Proc" ("CPar" {act_a} {k3}) ~> {b0})')
        chk_pos("call_call", f'(prove "Proc" ("CPar" {k2} {k3}) ~> ("CPar" {k2} {b0}))')
        chk_pos("res_cong_rec", '(prove "Proc" ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNu" (lam ("CNil"))))')
        return fails

    fails = checker(tc, "base_CCSRec", counts=rep)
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
    co_b = ("Sum", (("CoAct", "Nb", nil),))
    py_r = py_ccs_steps_k(("Par", (("Rep", act_a_b), co_a, co_a)), 2, with_rep=True)
    b_p = ("Sum", (("Act", "Nb", nil),))
    assert ("Par", (("Rep", act_a_b), b_p, co_a)) in py_r[1]
    assert ("Par", (("Rep", act_a_b), b_p, b_p)) in py_r[2]
    ref_rep_deadlock = len(py_ccs_steps_k(("Par", (("Rep", act_a_b), co_b)), 1, with_rep=True)[1]) == 0
    ref_rep_no_drop = b_p not in py_ccs_steps_k(("Par", (("Rep", act_a_b), co_a)), 1, with_rep=True)[1]

    def checker(txt: str, tag: str, mp: Path, counts: LangReport | None = None) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 45000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: exp proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 40000):
            err = check_finite_prefix_safe(
                ctx, tc_n, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        s_tau = '("CSum" ((HashBag "Guard") ("CTau" ("CNil"))))'
        s_a_b = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil")))))))'
        s_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        s_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        s_cob = '("CSum" ((HashBag "Guard") ("CCoAct" ("Nb") ("CNil"))))'

        chk_pos("rep_tau_loop", f'(prove "Proc" ("CRep" {s_tau}) ~> ("CRep" {s_tau}))')
        chk_pos("rep_spawn_1", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b}))')
        chk_pos("rep_spawn_2a", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_coa} {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b} {s_coa}))', budget=55000)
        chk_pos("rep_spawn_2b", f'(prove "Proc" ("CPar" ("CRep" {s_a_b}) {s_b} {s_coa}) ~> ("CPar" ("CRep" {s_a_b}) {s_b} {s_b}))', budget=55000)
        chk_fp("rep_deadlock", f'("CPar" ("CRep" {s_a_b}) {s_cob})', "~>", f'("CPar" ("CRep" {s_a_b}) {s_b})',
               ref_ok=ref_rep_deadlock, ref_reason="top-level acts {Na} disjoint from coacts {Nb}, no tau", budget=15000)
        chk_fp("rep_no_drop_rest", f'("CPar" ("CRep" {s_a_b}) {s_coa})', "~>", s_b,
               ref_ok=ref_rep_no_drop, ref_reason="CRep(a.b.0) survives 1-step React", budget=40000)
        chk_pos("rep_ext_react", f'(prove "Proc" ("CPar" ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil")))))) {s_coa}) ~> ("CNu" (lam ("CNil"))))')
        ms = run_modal_query(ctx, mp, "Proc", f'("CRep" {s_tau})', f'(dia (is (point "Proc" ("CRep" {s_tau}))))', f"{tag}_mrep", budget=30000)
        if ms != "yes":
            fails.append(f"modal_rep_tau: expected yes, got {ms}")
        return fails

    fails = checker(tc, "base_CCSRep", mod_path, counts=rep)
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

    # Reference check for react_cont_no_drop: { a.(c.0), ~a.0, b.0 } cannot reach c.0
    # in 1 step because React preserves ...rest = b.0 and Forget can only delete
    # sub-bags without uncovering guarded continuation c.0.
    nil = ("Nil",)
    py_c0 = ("Sum", (("Act", "Nc", nil),))
    py_ac = ("Sum", (("Act", "Na", py_c0),))
    py_coa = ("Sum", (("CoAct", "Na", nil),))
    py_b0 = ("Sum", (("Act", "Nb", nil),))
    py_react_1 = py_ccs_steps_k(("Par", (py_ac, py_coa, py_b0)), 1)[1]
    py_forget_1 = {nil, py_ac, py_coa, py_b0, ("Par", (py_ac, py_coa)), ("Par", (py_ac, py_b0)), ("Par", (py_coa, py_b0))}
    ref_cont_no_drop = py_c0 not in (py_react_1 | py_forget_1)

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n(result-sort "Nc" "Name")\n'
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 35000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: exp proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 25000):
            err = check_finite_prefix_safe(
                ctx, tc_n, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        p_act = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'
        p_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        p_c = '("CSum" ((HashBag "Guard") ("CAct" ("Nc") ("CNil"))))'
        p_ac = f'("CSum" ((HashBag "Guard") ("CAct" ("Na") {p_c})))'
        p_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        chk_pos("forget_rest", f'(prove "Proc" ("CPar" ("CNu" (lam {p_act})) {p_b}) ~> {p_b})')
        chk_pos("forget_extrude_swallow", f'(prove "Proc" ("CPar" ("CNu" (lam {p_act})) {p_b}) ~> ("CNil"))')
        # Provable via reverse RestrictionNil + ScopeExtrusion + Forget (at ~47,607 work).
        chk_pos("forget_vacuous_swallow", f'(prove "Proc" ("CPar" {p_act} {p_coa} {p_b}) ~> ("CNil"))', budget=100000)
        chk_pos("react_rest", f'(prove "Proc" ("CPar" {p_act} {p_coa} {p_b}) ~> {p_b})')
        chk_pos("react_cont_rest", f'(prove "Proc" ("CPar" {p_ac} {p_coa} {p_b}) ~> ("CPar" {p_c} {p_b}))')
        chk_fp("react_cont_no_drop", f'("CPar" {p_ac} {p_coa} {p_b})', "~>", p_c,
               ref_ok=ref_cont_no_drop, ref_reason="1-step React preserves b.0 and Forget cannot uncover guarded c.0", budget=25000)
        chk_pos("extruded_forget", f'(prove "Proc" ("CNu" (lam ("CPar" {p_act} {p_b}))) ~> {p_b})')
        return fails

    fails = checker(tc, "base_CCSScopeRule", counts=rep)
    rep.checks = 7; rep.passed = 7 - len(fails); rep.wrongs.extend(fails)
    muts = [
        ("drop_Forget", '"Forget" . p:Proc, rest:HashBag(Proc) |- {"CNu"(^.p), ...rest} ~> {"CNil", ...rest};', ""),
        # Dropping the rest is equivalent via ParCong and ScopeExtrusion.
        # Keeping the restriction changes the step while remaining well scoped.
        ("keep_restriction", '{"CNu"(^.p), ...rest} ~> {"CNil", ...rest};', '{"CNu"(^.p), ...rest} ~> {"CNu"(^.p), ...rest};'),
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

    nil = ("Nil",)
    py_a = ("Sum", (("Act", "Na", nil),))
    py_coa = ("Sum", (("CoAct", "Na", nil),))
    py_b = ("Sum", (("Act", "Nb", nil),))
    ref_no_drop = nil not in py_ccs_steps_k(("Par", (py_a, py_coa, py_b)), 1)[1]
    ref_no_ext = len(py_ccs_steps_k(("Par", (("Nu", py_a), py_coa)), 1)[1]) == 0

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        tc_n = txt + '\n(result-sort "Na" "Name")\n(result-sort "Nb" "Name")\n'
        fails = []

        def chk_pos(cid: str, goal: str, budget: int = 30000):
            st = proof_status(run_tcalc(ctx, tc_n, goal, f"{tag}_{cid}", f"budget={budget}"))
            if st != "proved": fails.append(f"{cid}: exp proved, got {st}")

        def chk_fp(cid: str, src: str, op: str, tgt: str, *, ref_ok: bool, ref_reason: str, budget: int = 18000):
            err = check_finite_prefix_safe(
                ctx, tc_n, "Proc", src, op, tgt, tag, cid,
                budget=budget, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
            )
            if err: fails.append(err)

        p_a = '("CSum" ((HashBag "Guard") ("CAct" ("Na") ("CNil"))))'
        p_coa = '("CSum" ((HashBag "Guard") ("CCoAct" ("Na") ("CNil"))))'
        p_b = '("CSum" ((HashBag "Guard") ("CAct" ("Nb") ("CNil"))))'
        chk_pos("react_rest", f'(prove "Proc" ("CPar" {p_a} {p_coa} {p_b}) ~> {p_b})')
        chk_fp("react_no_drop", f'("CPar" {p_a} {p_coa} {p_b})', "~>", '("CNil")',
               ref_ok=ref_no_drop, ref_reason="free CAct(Nb) preserved in 1-step React", budget=12000)
        chk_pos("res_cong", f'(prove "Proc" ("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNu" (lam ("CNil"))))')
        chk_fp("no_extrusion_sep_neg", f'("CPar" ("CNu" (lam {p_a})) {p_coa})', "~>", '("CNu" (lam ("CNil")))',
               ref_ok=ref_no_ext, ref_reason="no ScopeExtrusion traps CAct(Na) inside CNu", budget=18000)
        return fails

    fails = checker(tc, "base_CCSWithoutExtrusion", counts=rep)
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

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        fails = []
        for cid, expr in cases:
            nf = py_lam_nf(expr)
            st = proof_status(run_tcalc(ctx, txt, f'(prove "Term" {lam_to_tcalc(expr)} ~>* {lam_to_tcalc(nf)})', f"{tag}_{cid}", "budget=50000"))
            if st != "proved":
                fails.append(f"{cid}: expected ~>* {lam_to_tcalc(nf)}, got {st}")
        assert py_lam_nf(A(L(u0), u1)) != u1
        err_neg = check_negative_decided(
            ctx, txt, "Term", lam_to_tcalc(A(L(u0), u1)), "~>*", lam_to_tcalc(u1),
            tag, "neg_k", budget=20000, counts=counts,
        )
        if err_neg:
            fails.append(err_neg)
        probe_out = A(A(K, u0), u1) if expect_deep_cong else A(I, u0)
        outs, fin = extract_outcomes(run_tcalc(ctx, txt, lam_to_tcalc(probe_out), f"{tag}_out_k", "budget=20000"))
        if not (fin and outs == [lam_to_tcalc(u0)]):
            fails.append(f"out_k: expected [{lam_to_tcalc(u0)}], got {outs} (fin={fin})")
        if expect_deep_cong:
            st_l = proof_status(run_tcalc(ctx, txt, f'(prove "Term" {lam_to_tcalc(L(A(I, V(0))))} ~> {lam_to_tcalc(I)})', f"{tag}_lam1", "budget=20000"))
            if st_l != "proved":
                fails.append(f"lam1: expected Lam(App(I, ^0)) ~> I, got {st_l}")
        return fails

    fails = checker(tc, f"base_{name}", counts=rep)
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
        proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True)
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


def py_lets_unfold_nf(e):
    """Confluent, terminating normal form for Lets.module (Unfold: Let(v, ^.b) -> [v/#0]b)."""
    def shift(x, d: int, cut: int = 0):
        t = x[0]
        if t == "V": return ("V", x[1] + d) if x[1] >= cut else x
        if t in ("Zero", "One"): return x
        if t == "Pair": return ("Pair", shift(x[1], d, cut), shift(x[2], d, cut))
        if t == "Let": return ("Let", shift(x[1], d, cut), shift(x[2], d, cut + 1))
        raise ValueError(x)

    def subst(x, k: int, val):
        t = x[0]
        if t == "V":
            if x[1] == k: return shift(val, k)
            return ("V", x[1] - 1) if x[1] > k else x
        if t in ("Zero", "One"): return x
        if t == "Pair": return ("Pair", subst(x[1], k, val), subst(x[2], k, val))
        if t == "Let": return ("Let", subst(x[1], k, val), subst(x[2], k + 1, val))
        raise ValueError(x)

    t = e[0]
    if t in ("Zero", "One", "V"): return e
    if t == "Pair": return ("Pair", py_lets_unfold_nf(e[1]), py_lets_unfold_nf(e[2]))
    if t == "Let":
        v_nf = py_lets_unfold_nf(e[1])
        return py_lets_unfold_nf(subst(e[2], 0, v_nf))
    raise ValueError(e)


def test_lets(ctx: Ctx) -> LangReport:
    rep = LangReport("Group3_Functions", "Lets")
    mod_path = GSLT_MODS / "Lets.module"
    ok, tc = compile_module(ctx, mod_path, ctx.work / "g3_Lets.tcalc")
    if not ok:
        rep.wrongs.append(f"compile failed: {tc}"); return rep

    py_lhs = ("Let", ("Zero",), ("Let", ("One",), ("Pair", ("V", 1), ("V", 0))))
    py_rhs_bad = ("Pair", ("One",), ("Zero",))
    ref_neg_order = py_lets_unfold_nf(py_lhs) != py_lets_unfold_nf(py_rhs_bad)

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        fails = []
        for cid, g in (
            ("unfold_dup", '(prove "Proc" ("Let" ("One") (lam ("Pair" ^0 ^0))) = ("Pair" ("One") ("One")))'),
            ("nested_shadow", '(prove "Proc" ("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^1 ^0))))) = ("Pair" ("Zero") ("One")))'),
            ("nested_inner", '(prove "Proc" ("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^0 ^0))))) = ("Pair" ("One") ("One")))'),
        ):
            st = proof_status(run_tcalc(ctx, txt, g, f"{tag}_{cid}", "budget=25000"))
            if st != "proved": fails.append(f"{cid}: got {st}")
        err_neg = check_finite_prefix_safe(
            ctx, txt, "Proc",
            '("Let" ("Zero") (lam ("Let" ("One") (lam ("Pair" ^1 ^0)))))', "=", '("Pair" ("One") ("Zero"))',
            tag, "neg_order", budget=25000, ref_ok=ref_neg_order,
            ref_reason="confluent Let-unfold normal form Pair(Zero, One) != Pair(One, Zero)",
            counts=counts,
        )
        if err_neg: fails.append(err_neg)
        return fails

    fails = checker(tc, "base_Lets", counts=rep)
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

    def checker(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
        fails = []
        for k in range(4):
            st = proof_status(run_tcalc(ctx, txt, f'(prove "State" {c_nat(k)} ~> {c_nat(k+1)})', f"{tag}_s{k}", "budget=15000"))
            if st != "proved": fails.append(f"step {k}->{k+1}: {st}")
        if proof_status(run_tcalc(ctx, txt, f'(prove "State" {c_nat(0)} ~>* {c_nat(3)})', f"{tag}_m03", "budget=20000")) != "proved":
            fails.append("0~>*3 failed")
        err_nohalt = check_negative_decided(
            ctx, txt, "State", c_nat(0), "~>", '("Halted")', tag, "nohalt", budget=15000, counts=counts
        )
        if err_nohalt:
            fails.append(err_nohalt)
        return fails

    fails = checker(tc, "base_Counting", counts=rep)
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
        succs, comp = targets(
            run_tcalc(ctx, tc_env, f'(successors "Bool" ("rx:match" {rx_t} {rx_word(w)}))', f"{tag}_{rname}_{w or 'emp'}", "budget=2000000"), "successors"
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
            proc = subprocess.run([str(ctx.binary), str(drv)], capture_output=True, text=True)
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

def py_wrapped_erase(t):
    """Confluent, terminating normal form for Wrapped.module (Unwrap: Wrap(x) -> x)."""
    if t[0] == "Wrap": return py_wrapped_erase(t[1])
    if t[0] == "Pair": return ("Pair", py_wrapped_erase(t[1]), py_wrapped_erase(t[2]))
    return t


def py_wrapped_first_steps(t) -> set:
    """Unwrap applies everywhere. First applies only at the root."""
    en = py_wrapped_erase(t)
    return {en[1]} if en[0] == "Pair" else set()


def py_absorbing_has_chaos(t) -> bool:
    """Invariant of Absorbing.module's Absorb ({Chaos, P} = Chaos): whether Chaos occurs."""
    if t == ("Chaos",): return True
    if t[0] == "Par": return any(py_absorbing_has_chaos(x) for x in t[1])
    if t[0] == "Tick": return py_absorbing_has_chaos(t[1])
    return False


def test_group5_fixtures(ctx: Ctx) -> LangReport:
    rep = LangReport("Group5_SmallFixtures", "SmallFixtures_15")
    gslt = GSLT_MODS
    oslf = OSLF_MODS

    inner = ("Pair", ("Ok",), ("Err",))
    assert py_wrapped_first_steps(("Pair", ("Wrap", inner), ("Err",))) == {inner}
    ref_wrapped_neg = py_wrapped_erase(("Err",)) not in py_wrapped_first_steps(("Pair", ("Wrap", ("Ok",)), ("Err",)))
    ref_absorbing_neg = py_absorbing_has_chaos(("Par", (("Zero",), ("Zero",)))) != py_absorbing_has_chaos(("Chaos",))
    # Capture-exchange in CCSCapture is identity; outer CAct binder depth (1 vs 0) is invariant on single-thread CSum.
    thread = '("CNu" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))))))))))'
    exchanged = '("CNu" (lam ("CNu" (lam ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CSum" ((HashBag "Guard") ("CAct" ^1 ("CNil")))))))))))'
    ref_ccs_capture_neg = used_channels(thread, '"CAct"')[1] != used_channels(exchanged, '"CAct"')[1]

    specs = [
        ("Aliased", oslf / "Aliased.module", "", [
            ("prove_pos", ('Term', '("A") ~> ("C")')),
            ("prove_pos", ('Term', '("B") ~> ("C")')),
            ("neg_decided", ('Term', '("C")', '~>', '("A")')),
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
            ("prove_pos", ('State', '("Counter" ("Zero")) ~> ("Halted")')),
            ("prove_pos", ('State', '("Counter" ("Zero")) ~> ("Counter" ("Succ" ("Zero")))')),
            ("neg_decided", ('State', '("Halted")', '~>', '("Counter" ("Zero"))')),
        ], ("drop_Crash", '"Crash" . n:Nat |- "Counter"(n) ~> "Halted";', "")),

        ("Halting", oslf / "Halting.module", "", [
            ("prove_pos", ('State', '("Counter" ("Zero")) ~>* ("Halted")')),
            ("neg_decided", ('State', '("Counter" ("Zero"))', '~>', '("Halted")')),
            ("prove_pos", ('State', '("Counter" ("Succ" ("Succ" ("Succ" ("Zero"))))) ~> ("Halted")')),
        ], ("early_halt", 'StopAtThree : "Counter"("Succ"("Succ"("Succ"("Zero")))) ~> "Halted";',
            'StopAtThree : "Counter"("Zero") ~> "Halted";')),

        ("Levels", oslf / "Levels.module", "", [
            ("outcomes", ('("Low")', {'("High")'})),
            ("prove_pos", ('Phase', '("Low") ~> ("Mid")')),
            ("prove_pos", ('Phase', '("Mid") ~> ("High")')),
            ("neg_decided", ('Phase', '("Low")', '~>', '("High")')),
        ], ("drop_MidHigh", 'MidHigh : "Mid" ~> "High";', "")),

        ("Spinner", oslf / "Spinner.module", "", [
            ("prove_pos", ('State', '("Loop") ~> ("Back")')),
            ("prove_pos", ('State', '("Back") ~> ("Loop")')),
            ("prove_pos", ('State', '("Loop") ~> ("Grow" ("Z"))')),
            ("prove_pos", ('State', '("Grow" ("Z")) ~> ("Grow" ("S" ("Z")))')),
        ], ("drop_Leave", 'Leave : "Loop" ~> "Grow"("Z");', "")),

        ("Wrapped", oslf / "Wrapped.module", "", [
            ("prove_pos", ('Term', '("Pair" ("Wrap" ("Ok")) ("Err")) ~> ("Ok")')),
            ("neg_finite_prefix", ('Term', '("Pair" ("Wrap" ("Ok")) ("Err"))', '~>', '("Err")', ref_wrapped_neg,
                                   'confluent Unwrap normal form Pair(Ok, Err) uniquely First-steps to Ok')),
        ], ("swap_First", 'First : "Pair"(x, y) ~> x;', 'First : "Pair"(x, y) ~> y;')),

        ("Absorbing", gslt / "Absorbing.module", "", [
            ("prove_pos", ('Proc', '("Par" ("Chaos") ("Zero")) = ("Chaos")')),
            ("prove_pos", ('Proc', '("Tick" ("Par" ("Chaos") ("Zero"))) ~> ("Chaos")')),
            ("neg_reachable", ('Proc', '("Par" ("Zero") ("Zero"))', '("Chaos")', ref_absorbing_neg,
                               'has_chaos invariant False != True; source reachable closure is complete singleton')),
        ], ("drop_Absorb", '"Absorb" . P:Proc |- {"Chaos", P} = "Chaos";', "")),

        ("AllOk", gslt / "AllOk.module", "Scoped", [
            ("prove_pos", ('Term', '("Check" ("Items" ("Zero") ("Zero"))) ~> ("Ok")')),
            ("neg_decided", ('Term', '("Check" ("Items" ("Zero") ("Succ" ("Zero"))))', '~>', '("Ok")')),
            ("prove_pos", ('Term', '("All" (lam ("Items" ("Zero") ("Zero")))) ~> ("Ok")')),
            ("neg_decided", ('Term', '("All" (lam ("Items" ("Zero") ("Succ" ("Zero")))))', '~>', '("Ok")')),
        ], ("drop_AllUnder", 'AllUnder : if forAll(L, x, x ~> "Ok") then "All"(^.{...L}) ~> "Ok";', "")),

        ("BinaryBag", gslt / "BinaryBag.module", "", [
            ("prove_pos", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Zero"))) ~> ("Zero")')),
            ("prove_pos", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Out" ("A"))) ("Out" ("A"))) ~> ("Bag" ("Out" ("A")) ("Out" ("A")))')),
            ("neg_decided", ('Proc', '("Bag" ("Out" ("A")) ("In" ("A") ("Zero")) ("Out" ("A")))', '~>', '("Zero")')),
        ], ("drop_Comm_rest", '(Bag {p, ...rest});', '(Bag {p});')),

        ("Chains", gslt / "Chains.module", "Application", [
            ("prove_pos", ('Term', '("App2" ("Lam2" (lam (lam ("Pair" ^1 ^0)))) ("A") ("B")) ~> ("Pair" ("A") ("B"))')),
            ("neg_decided", ('Term', '("App2" ("Lam2" (lam (lam ("Pair" ^1 ^0)))) ("A") ("B"))', '~>', '("Pair" ("B") ("A"))')),
            ("outcomes", ('("App2" ("Lam2" (lam (lam ("Pair" ^0 ^1)))) ("A") ("B"))', {'("Pair" ("B") ("A"))'})),
            ("outcomes", ('("Invoke" ("A") ("B"))', {'("App" ("A") ("B"))'})),
        ], ("swap_Beta2_args", '(subst (subst f a) b);', '(subst (subst f b) a);')),

        ("SameDepthMatch", gslt / "SameDepthMatch.module", "", [
            ("prove_pos", ('Term', '("L" (lam ("Pair" ("A") ("A")))) ~> ("Ok")')),
            ("prove_pos", ('Term', '("L" (lam ("Pair" ^0 ^0))) ~> ("Ok")')),
            ("neg_decided", ('Term', '("L" (lam ("Pair" ("A") ("Ok"))))', '~>', '("Ok")')),
            ("neg_decided", ('Term', '("L" (lam ("Pair" ^0 ("A"))))', '~>', '("Ok")')),
        ], ("linearize_Same", '"Same" . x:Term |- "L"(^."Pair"(x, x)) ~> "Ok";',
            '"Same" . x:Term, y:Term |- "L"(^."Pair"(x, y)) ~> "Ok";')),

        ("StructuralInstance", gslt / "StructuralInstance.module", "", [
            ("outcomes", ('("Out" ("A"))', {'("Zero")'})),
            ("neg_decided", ('Proc', '("Zero")', '~>', '("Out" ("A"))')),
        ], ("drop_Emit", '"Emit" . c:Name |- "Out"(c) ~> "Zero";', "")),

        ("CCSCapture", gslt / "CCSCapture.module", "", [
            ("prove_pos", ('Proc', '("CNu" (lam ("CPar" ("CSum" ((HashBag "Guard") ("CAct" ^0 ("CNil")))) ("CSum" ((HashBag "Guard") ("CCoAct" ^0 ("CNil"))))))) ~> ("CNil")')),
            ("neg_finite_prefix", ('Proc',
                                   thread, '=', exchanged, ref_ccs_capture_neg,
                                   'capture-exchange is identity; outer CAct binder order invariant')),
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

        def run_one(txt: str, tag: str, counts: LangReport | None = None) -> list[str]:
            fails = []
            for k, (mode, spec) in enumerate(checks):
                if mode == "outcomes":
                    start, exp_set = spec
                    outs, fin = extract_outcomes(run_tcalc(ctx, txt, start, f"{tag}_{k}", "budget=25000"))
                    if not (fin and set(outs) == exp_set and len(outs) == len(exp_set)):
                        fails.append(f"{fname}[{k}] outcomes {start}: exp={sorted(exp_set)} got={outs}")
                elif mode == "prove_pos":
                    sort, body = spec
                    st = proof_status(run_tcalc(ctx, txt, f'(prove "{sort}" {body})', f"{tag}_{k}", "budget=25000"))
                    if st != "proved": fails.append(f"{fname}[{k}] prove {body}: got {st}")
                elif mode == "neg_decided":
                    sort, src, op, tgt = spec
                    err = check_negative_decided(ctx, txt, sort, src, op, tgt, tag, f"{fname}_{k}", budget=25000, counts=counts)
                    if err: fails.append(f"{fname}[{k}] {err}")
                elif mode == "neg_reachable":
                    sort, src, tgt, ref_ok, ref_reason = spec
                    err = check_reachable_excludes(
                        ctx, txt, sort, src, tgt, tag, f"{fname}_{k}",
                        budget=25000, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
                    )
                    if err: fails.append(f"{fname}[{k}] {err}")
                elif mode == "neg_finite_prefix":
                    sort, src, op, tgt, ref_ok, ref_reason = spec
                    err = check_finite_prefix_safe(
                        ctx, txt, sort, src, op, tgt, tag, f"{fname}_{k}",
                        budget=25000, ref_ok=ref_ok, ref_reason=ref_reason, counts=counts,
                    )
                    if err: fails.append(f"{fname}[{k}] {err}")
                else:
                    fails.append(f"{fname}[{k}] unknown mode {mode!r}")
            return fails

        ff = run_one(tc, f"base_g5_{fname}", counts=rep)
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
    tc = tp = tw = tm = tk = td = tfp = 0
    art_c = art_m = 0
    for r in results:
        tc += r.checks; tp += r.passed; tw += len(r.wrongs)
        tm += r.mutations_total; tk += r.mutations_killed
        td += r.decided_neg; tfp += r.finite_prefix
        if r.from_artifacts:
            art_c += r.checks; art_m += r.mutations_total
        mut_s = f", mutants_killed={r.mutations_killed:2d}/{r.mutations_total:2d}" if args.mutations else ""
        neg_s = f", neg={r.decided_neg:2d}d/{r.finite_prefix:2d}fp" if (r.decided_neg or r.finite_prefix) else ""
        tag = " [artifacts-dir]" if r.from_artifacts else ""
        print(f"  {r.name:28s}: checks={r.passed:3d}/{r.checks:3d}, WRONG={len(r.wrongs):2d}{neg_s}{mut_s}{tag}")
        for w in r.wrongs[:10]:
            print(f"    [WRONG] {w}")
        if len(r.wrongs) > 10:
            print(f"    ... ({len(r.wrongs) - 10} more)")
        for sm in r.surviving_mutants:
            print(f"    [SURVIVED] {sm}")

    mut_tot = f", mutations_killed={tk}/{tm} ({100.0 * tk / tm:.1f}%)" if tm else ""
    neg_tot = f", negatives={td} decided + {tfp} unfinished prefixes"
    art_s = (
        f" (includes {art_c} checks" + (f", {art_m} mutations" if args.mutations else "") + " from --artifacts-dir)"
        if ctx.artifacts is not None
        else " (standalone; pass --artifacts-dir to include upstream Rholang)"
    )
    print(f"  Total: checks={tp}/{tc}, WRONG={tw}{neg_tot}{mut_tot}{art_s}")
    if tw or (args.mutations and tk < tm):
        return 1
    print("All outside-oracle checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
