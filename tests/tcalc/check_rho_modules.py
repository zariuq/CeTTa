#!/usr/bin/env python3
"""Verify the modular langdef/rho/ stack against native cetta --lang rhocalc.

Covers all five modules under langdef/rho/:
  - RhoCore.module       (space-program reflective & reflective-await; byte parity with Rho.module)
  - RhoPersistent.module (space-program persistent read & whenever lowering + runtime parity)
  - RhoCost.module       (ordered occurrence-preserving cover, twin-slot COMM-only dequotation,
                          composite/duplicate diagonal controls, funded persistent contacts,
                          proof replay & forged-proof rejection, open-space RhoCostSpace)
  - RhoReceipts.module   (observer-transparent causal pomset receipts, duplicate cause arcs,
                          producer-tag separation, diagonal controls, funded persistent negative)
  - RhoMeTTa.module      (open evalPayload boundary + closed langdef/basis composition,
                          sibling-isolated copy-on-write World store, affine OwnHandle export,
                          raised host errors, Branch/Failure/OrderedChoice, topValues)
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from check_rho_cost import (  # noqa: E402
    CDrop,
    CNil,
    CPar,
    CPurse,
    CSigned,
    NBound,
    NQuote,
    NSig,
    PNil,
    PPar,
    PRecv,
    PSend,
    SCons,
    SEmpty,
    SigMul,
    SymSig,
    mk_cpar,
    mk_ppar,
    mk_sigmul,
    parse_mrho_cost,
    parse_rho_cost,
)
from transform_program import check_program, trees  # noqa: E402

ROOT = THIS_DIR.parents[1]
LIB_TRANSFORM = ROOT / "lib/tcalc_gslt_proofs.metta"
LIB_SPACE_PROGRAM = ROOT / "lib/tcalc_gslt_space_program.metta"
RHO_DIR = ROOT / "langdef/rho"
COST_RUN_DIR = ROOT / "tests/rhocalc_cost_run"
COST_EXAMPLES_DIR = ROOT / "examples/rho/cost"
REJECT_DEQUOTE_PATH = ROOT / "tests/rhocalc_cost/reject_dequote.rho"
PERSIST_TWO_MSG_PATH = ROOT / "tests/rhometta_run/persistent_receive_two_messages.metta"


def run_cmd(binary: Path, *args: object) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(binary), *(str(a) for a in args)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )


def show_tree(term: object) -> str:
    if isinstance(term, list):
        return "(" + " ".join(show_tree(x) for x in term) + ")"
    return str(term)


# ---------------------------------------------------------------------------
# Dual-reader compilation helpers (PeTTa == HE byte identity)
# ---------------------------------------------------------------------------

def compile_space_dual(
    binary: Path, work: Path, module_path: Path, theory: str, mode: str
) -> str:
    outputs: Dict[str, str] = {}
    for dialect in ("petta", "he"):
        dest = work / f"sp_{theory}_{mode}.{dialect}.tcalc"
        dest.unlink(missing_ok=True)
        driver = work / f"drv_sp_{theory}_{mode}.{dialect}.metta"
        driver.write_text(
            f"!(import! &self {json.dumps(str(LIB_SPACE_PROGRAM))})\n"
            f"!(case (space-program:compile-theory {mode} {json.dumps(str(module_path))} {json.dumps(theory)})\n"
            f"   (((SpaceCompiled $s $r $t) (let $_ (fs:write {json.dumps(str(dest))} $t) (ok)))\n"
            f"    ($e (err $e))))\n",
            encoding="utf-8",
        )
        proc = run_cmd(binary, "--profile", "extended", "--lang", dialect, "--no-results", driver)
        assert proc.returncode == 0 and not proc.stderr and dest.is_file(), (
            theory,
            mode,
            dialect,
            proc.returncode,
            proc.stdout[:300],
            proc.stderr[:300],
        )
        text = dest.read_text(encoding="utf-8")
        if mode == "reflective-await":
            forms = trees(text)
            allowed = {"transform", "step", "native-binder", "space", "collection", "normal-carrier", "normal-cancel"}
            assert forms and all(f[0] in allowed for f in forms), text[:300]
            names = [f[1] for f in forms if f[0] == "transform"]
            assert len(set(names)) == len(names), (theory, names)
        else:
            check_program(text, module_path, f"{theory}:{mode}")
        outputs[dialect] = text
    assert outputs["petta"] == outputs["he"], (
        f"space-program PeTTa vs HE mismatch for {theory} ({mode})"
    )
    return outputs["petta"]


def compile_transform_dual(
    binary: Path,
    work: Path,
    module_path: Path,
    theory: str,
    projections: Sequence[str] = ("values", "transform"),
) -> Dict[str, str]:
    per_dialect: Dict[str, Dict[str, str]] = {}
    for dialect in ("petta", "he"):
        driver = work / f"drv_tr_{theory}.{dialect}.metta"
        lines = [f"!(import! &self {json.dumps(str(LIB_TRANSFORM))})"]
        paths: Dict[str, Path] = {}
        for proj in projections:
            dest = work / f"tr_{theory}_{proj}.{dialect}.tcalc"
            dest.unlink(missing_ok=True)
            paths[proj] = dest
            lines.append(
                f"!(case (gslt:compile-{proj} {json.dumps(str(module_path))} {json.dumps(theory)} LNil)\n"
                f"   (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(dest))} $t) (ok {proj} $r $f)))\n"
                f"    ($e (err {proj} $e))))"
            )
        driver.write_text("\n".join(lines) + "\n", encoding="utf-8")
        proc = run_cmd(binary, "--profile", "extended", "--lang", dialect, "--no-results", driver)
        assert proc.returncode == 0 and not proc.stderr, (
            theory,
            dialect,
            proc.returncode,
            proc.stdout[:300],
            proc.stderr[:300],
        )
        imgs: Dict[str, str] = {}
        for proj, dest in paths.items():
            assert dest.is_file(), (theory, proj, dialect, proc.stdout[:300])
            text = dest.read_text(encoding="utf-8")
            check_program(text, module_path, f"{theory}:{proj}")
            imgs[proj] = text
        per_dialect[dialect] = imgs
    assert per_dialect["petta"] == per_dialect["he"], (
        f"compile-transform PeTTa vs HE mismatch for {theory}"
    )
    return per_dialect["petta"]


# ---------------------------------------------------------------------------
# Transform execution helpers
# ---------------------------------------------------------------------------

def run_tcalc(
    binary: Path, work: Path, tag: str, program: str, footer: str, profile: Optional[str] = "outcomes=answer"
) -> Tuple[List[List[object]], bool, str]:
    path = work / f"{tag}.tcalc"
    path.write_text(program + "\n" + footer + "\n", encoding="utf-8")
    if profile is not None:
        proc = run_cmd(binary, "--lang", "tcalc", "--profile", profile, path)
    else:
        proc = run_cmd(binary, "--lang", "tcalc", path)
    assert proc.returncode == 0 and not proc.stderr, (tag, proc.returncode, proc.stderr[:300])
    parsed = trees(proc.stdout)
    intro, *rows, log = parsed
    assert intro[0] == "interpretation" and log[0] == "explored", (tag, intro, log)
    finished = ["finished", "true"] in log
    if profile is not None and profile.startswith("outcomes=answer"):
        answers = []
        for row in rows:
            assert len(row) == 2 and row[0] == "outcome" and row[1][0] == "answer", row
            answers.append(row[1][1:])
        return answers, finished, show_tree(log)
    return rows, finished, show_tree(log)


def assemble_values(binary: Path, work: Path, tag: str, values_img: str, fields: str) -> str:
    rows, complete, _ = run_tcalc(
        binary, work, f"{tag}_val", values_img, f"(assemble (values {fields}))"
    )
    assert complete and len(rows) == 1, (tag, rows, complete)
    [[head_and_vals]] = rows
    assert isinstance(head_and_vals, list) and head_and_vals[0] == "values", head_and_vals
    return " ".join(show_tree(v) for v in head_and_vals[1:])


def query_goal(
    binary: Path,
    work: Path,
    tag: str,
    run_img: str,
    values_img: Optional[str],
    relation: str,
    args_str: str,
    *,
    record: bool = False,
    budget: Optional[int] = None,
) -> Tuple[List[List[object]], bool, str]:
    fields = (
        assemble_values(binary, work, tag, values_img, args_str)
        if values_img is not None
        else args_str
    )
    reply = "$proof $value" if record else "$value"
    profile = "outcomes=answer" + (f",budget={budget}" if budget is not None else "")
    return run_tcalc(
        binary,
        work,
        tag,
        run_img,
        f"(goal ({relation} {fields} {reply}) (@ (answer {reply})))",
        profile=profile,
    )


def replay_proof(
    binary: Path,
    work: Path,
    tag: str,
    check_img: str,
    relation: str,
    fields: str,
    proof: str,
    result: str,
    *,
    expect_valid: bool = True,
) -> None:
    rows, complete, _ = run_tcalc(
        binary,
        work,
        tag,
        check_img,
        f"(goal ({relation} {proof} {fields} {result}) (@ (answer checked)))",
    )
    expected = [["checked"]] if expect_valid else []
    assert complete and rows == expected, (tag, expect_valid, rows, complete)


# ---------------------------------------------------------------------------
# Cost AST <-> langdef/rho/RhoCost.module term encoding & decoding
# ---------------------------------------------------------------------------

def enc_sig_list(node: object) -> str:
    if isinstance(node, SymSig):
        return f'("SOne" {json.dumps(node.name)})'
    if isinstance(node, SigMul):
        items = list(node.items)
        assert items, "empty signature is unrepresentable"
        acc = f'("SOne" {json.dumps(items[-1].name)})'
        for item in reversed(items[:-1]):
            acc = f'("SConsSig" {json.dumps(item.name)} {acc})'
        return acc
    raise TypeError(node)


def enc_cost_name(node: object, depth: int) -> str:
    if isinstance(node, NSig):
        return f'("NSig" {enc_sig_list(node.sig)})'
    if isinstance(node, NBound):
        return f"n{depth - 1 - node.index}"
    if isinstance(node, NQuote):
        if isinstance(node.term, CDrop) and isinstance(node.term.name, NBound):
            return f'("NQuote" ("CDrop" n{depth - 1 - node.term.name.index}))'
        return f'("NQuote" {enc_cost_term(node.term, depth, inside_quote=True)})'
    raise TypeError(node)


def enc_cost_stack(node: object) -> str:
    if isinstance(node, SEmpty):
        return '("SEmpty")'
    if isinstance(node, SCons):
        return f'("SCons" {enc_sig_list(node.head)} {enc_cost_stack(node.tail)})'
    raise TypeError(node)


def enc_cost_proc(node: object, depth: int) -> str:
    if isinstance(node, PNil):
        return '("PNil")'
    if isinstance(node, PPar):
        assert len(node.items) == 2, f"expected binary PPar in signed redex, got {node}"
        return f'("PPar" {enc_cost_proc(node.items[0], depth)} {enc_cost_proc(node.items[1], depth)})'
    if isinstance(node, PSend):
        return f'("PSend" {enc_cost_name(node.chan, depth)} {enc_cost_term(node.payload, depth, inside_quote=False)})'
    if isinstance(node, PRecv):
        nv, pv = f"n{depth}", f"p{depth}"
        body = enc_cost_term(node.body, depth + 1, inside_quote=False)
        return f'("PRecv" {enc_cost_name(node.chan, depth)} ({nv}. ({pv}. {body})))'
    raise TypeError(node)


def enc_cost_term(node: object, depth: int = 0, *, inside_quote: bool = False) -> str:
    if isinstance(node, CNil):
        return '("CNil")'
    if isinstance(node, CDrop):
        if isinstance(node.name, NBound):
            return f"p{depth - 1 - node.name.index}"
        return f'("CDrop" {enc_cost_name(node.name, depth)})'
    if isinstance(node, CSigned):
        return f'("CSigned" {enc_cost_proc(node.proc, depth)} {enc_sig_list(node.sig)})'
    if isinstance(node, CPurse):
        return f'("CPurse" {enc_cost_name(node.chan, depth)} {enc_cost_stack(node.stack)})'
    if isinstance(node, CPar):
        if inside_quote:
            return '("CPar" ' + " ".join(enc_cost_term(x, depth, inside_quote=True) for x in node.items) + ")"
        assert node.items
        acc = enc_cost_term(node.items[-1], depth, inside_quote=False)
        for item in reversed(node.items[:-1]):
            acc = f'("CJoin" {enc_cost_term(item, depth, inside_quote=False)} {acc})'
        return acc
    raise TypeError(node)


def enc_cost_config(node: object) -> str:
    if isinstance(node, CNil):
        items: Tuple[object, ...] = ()
    elif isinstance(node, CPar):
        items = node.items
    else:
        items = (node,)
    acc = '("CNilCfg")'
    for item in reversed(items):
        acc = f'("CConsCfg" {enc_cost_term(item, 0, inside_quote=False)} {acc})'
    return acc


def decode_cost_sig(expr: object) -> object:
    assert isinstance(expr, list) and expr
    tag = json.loads(expr[0])
    if tag == "SOne":
        return SymSig(json.loads(expr[1]))
    if tag == "SConsSig":
        return mk_sigmul([SymSig(json.loads(expr[1])), decode_cost_sig(expr[2])])
    raise ValueError(f"bad sig: {expr!r}")


def decode_cost_term(expr: object, env: Tuple[Tuple[str, str], ...] = ()) -> object:
    if isinstance(expr, str):
        for idx, (nv, pv) in enumerate(env):
            if expr == pv:
                return CDrop(NBound(idx))
            if expr == nv:
                return NBound(idx)
        raise ValueError(f"unbound var {expr!r} in {env!r}")
    assert isinstance(expr, list) and expr
    tag = json.loads(expr[0])
    if tag == "SEmpty":
        return SEmpty()
    if tag == "SCons":
        return SCons(decode_cost_sig(expr[1]), decode_cost_term(expr[2], env))
    if tag == "NSig":
        return NSig(decode_cost_sig(expr[1]))
    if tag == "NQuote":
        return NQuote(decode_cost_term(expr[1], env))
    if tag == "PNil":
        return PNil()
    if tag == "PPar":
        return mk_ppar([decode_cost_term(a, env) for a in expr[1:]])
    if tag == "PSend":
        return PSend(decode_cost_term(expr[1], env), decode_cost_term(expr[2], env))
    if tag == "PRecv":
        outer = expr[2]
        assert isinstance(outer, list) and len(outer) == 2 and str(outer[0]).endswith(".")
        inner = outer[1]
        assert isinstance(inner, list) and len(inner) == 2 and str(inner[0]).endswith(".")
        nv, pv = str(outer[0])[:-1], str(inner[0])[:-1]
        return PRecv(decode_cost_term(expr[1], env), decode_cost_term(inner[1], ((nv, pv), *env)))
    if tag == "CNil":
        return CNil()
    if tag == "CDrop":
        return CDrop(decode_cost_term(expr[1], env))
    if tag == "CSigned":
        return CSigned(decode_cost_term(expr[1], env), decode_cost_sig(expr[2]))
    if tag == "CPurse":
        return CPurse(decode_cost_term(expr[1], env), decode_cost_term(expr[2], env))
    if tag == "CPar":
        return mk_cpar([decode_cost_term(a, env) for a in expr[1:]])
    if tag == "CJoin":
        return mk_cpar([decode_cost_term(expr[1], env), decode_cost_term(expr[2], env)])
    raise ValueError(f"unrecognized cost term: {expr!r}")


def decode_cost_config_as_bag(expr: object) -> object:
    items: List[object] = []
    cur = expr
    while True:
        assert isinstance(cur, list) and cur
        tag = json.loads(cur[0])
        if tag == "CNilCfg":
            return mk_cpar(items)
        if tag == "CConsCfg":
            items.append(decode_cost_term(cur[1]))
            cur = cur[2]
            continue
        raise ValueError(f"bad config: {cur!r}")


def normalize_quote_drop_ast(node: object) -> object:
    if isinstance(node, NQuote):
        inner = normalize_quote_drop_ast(node.term)
        if isinstance(inner, CDrop):
            return inner.name
        return NQuote(inner)
    if isinstance(node, CDrop):
        return CDrop(normalize_quote_drop_ast(node.name))
    if isinstance(node, PSend):
        return PSend(normalize_quote_drop_ast(node.chan), normalize_quote_drop_ast(node.payload))
    if isinstance(node, PRecv):
        return PRecv(normalize_quote_drop_ast(node.chan), normalize_quote_drop_ast(node.body))
    if isinstance(node, PPar):
        return mk_ppar([normalize_quote_drop_ast(x) for x in node.items])
    if isinstance(node, CSigned):
        return CSigned(normalize_quote_drop_ast(node.proc), node.sig)
    if isinstance(node, CPurse):
        return CPurse(normalize_quote_drop_ast(node.chan), node.stack)
    if isinstance(node, CPar):
        return mk_cpar([normalize_quote_drop_ast(x) for x in node.items])
    return node


def native_cost_quiescence(binary: Path, path: Path) -> object:
    proc = run_cmd(binary, "--lang", "rhocalc", "--profile", "cost", path)
    assert proc.returncode == 0 and not proc.stderr, (path, proc.returncode, proc.stderr)
    out = proc.stdout.strip()
    ast = parse_mrho_cost(out) if path.suffix == ".mrho" else parse_rho_cost(out)
    return normalize_quote_drop_ast(ast)


def step_cost_quiescence(
    binary: Path, work: Path, tag: str, values_img: str, run_img: str, ast: object
) -> Tuple[object, int]:
    cur_cfg = assemble_values(binary, work, f"{tag}_init", values_img, enc_cost_config(ast))
    steps = 0
    while steps < 32:
        rows, complete, _ = query_goal(
            binary, work, f"{tag}_s{steps}", run_img, None, "stepConfig", cur_cfg
        )
        assert complete, (tag, steps)
        if not rows:
            obs_rows, obs_ok, _ = query_goal(
                binary, work, f"{tag}_obs", run_img, None, "observeBag", cur_cfg
            )
            assert obs_ok and len(obs_rows) == 1, (tag, obs_rows)
            return normalize_quote_drop_ast(decode_cost_term(obs_rows[0][0])), steps
        cur_cfg = show_tree(rows[0][0])
        steps += 1
    raise AssertionError(f"exceeded step bound on {tag}")


# ---------------------------------------------------------------------------
# Helpers for building low-level terms in Cost / Receipts / RhoMeTTa tests
# ---------------------------------------------------------------------------

def sig_s(*atoms: str) -> str:
    acc = f'("SOne" {json.dumps(atoms[-1])})'
    for a in reversed(atoms[:-1]):
        acc = f'("SConsSig" {json.dumps(a)} {acc})'
    return acc


def stack_s(*sigs: str) -> str:
    acc = '("SEmpty")'
    for s in reversed(sigs):
        acc = f'("SCons" {s} {acc})'
    return acc


def cfg_s(*terms: str) -> str:
    acc = '("CNilCfg")'
    for t in reversed(terms):
        acc = f'("CConsCfg" {t} {acc})'
    return acc


def ocfg_s(*pairs: Tuple[str, str]) -> str:
    acc = '("OCNil")'
    for p, t in reversed(pairs):
        acc = f'("OCCons" {p} {t} {acc})'
    return acc


def nat_id(n: int) -> str:
    acc = '("EZ")'
    for _ in range(n):
        acc = f'("ES" {acc})'
    return acc


def decode_nat_id(expr: object) -> int:
    n = 0
    cur = expr
    while True:
        assert isinstance(cur, list) and cur
        tag = json.loads(cur[0])
        if tag == "EZ":
            return n
        if tag == "ES":
            n += 1
            cur = cur[1]
            continue
        raise ValueError(cur)


def parse_obs_receipt(expr: object) -> Tuple[int, Counter, Counter, object, object]:
    assert isinstance(expr, list) and json.loads(expr[0]) == "ObsReceipt", expr
    ev, residual = expr[1], expr[2]
    assert isinstance(ev, list) and json.loads(ev[0]) == "ObsEvent", ev
    ev_id = decode_nat_id(ev[1])
    causes_node, funds_node, consumed_node = ev[2], ev[3], ev[4]
    assert isinstance(causes_node, list) and json.loads(causes_node[0]) == "ObsCauseBag"
    causes = Counter(decode_nat_id(c) for c in causes_node[1:])
    assert isinstance(funds_node, list) and json.loads(funds_node[0]) == "ObsFundBag"
    funds: Counter = Counter()
    for f in funds_node[1:]:
        assert isinstance(f, list) and json.loads(f[0]) == "Fund"
        funds[(decode_cost_term(f[1]), decode_cost_sig(f[2]))] += 1
    return ev_id, causes, funds, decode_cost_sig(consumed_node), decode_cost_term(residual)


# ---------------------------------------------------------------------------
# Suite A: RhoCore & RhoPersistent
# ---------------------------------------------------------------------------

def run_suite_core_and_persistent(binary: Path, work: Path) -> None:
    print("\n=== Suite A: RhoCore & RhoPersistent ===")
    for mode in ("reflective", "reflective-await"):
        orig = compile_space_dual(
            binary, work, ROOT / "tests/tcalc/modules/gslt/Rho.module", "RhoCalc", mode
        )
        core = compile_space_dual(binary, work, RHO_DIR / "RhoCore.module", "RhoCore", mode)
        assert core == orig, f"RhoCore != RhoCalc under {mode}"
        print(f"  [PASS] RhoCore == Rho.module ({mode}, PeTTa==HE)")

    pers_refl = compile_space_dual(
        binary, work, RHO_DIR / "RhoPersistent.module", "RhoPersistent", "reflective"
    )
    pers_await = compile_space_dual(
        binary, work, RHO_DIR / "RhoPersistent.module", "RhoPersistent", "reflective-await"
    )
    assert "(read (PInputPersist " in pers_refl, pers_refl
    assert "(transform " not in pers_await, pers_await
    print("  [PASS] RhoPersistent compiled with (read ...) & 0-transform (whenever ...) (PeTTa==HE)")

    # Parity on tests/rhometta_run/persistent_receive_two_messages.metta:
    # persistent recv on @(0) with two distinct sends @(0)!(m1) | @(0)!(m2)
    native = run_cmd(binary, "--lang", "rhocalc", "--profile", "rhometta", PERSIST_TWO_MSG_PATH)
    assert native.returncode == 0 and not native.stderr, native.stderr
    assert "first" in native.stdout and "second" in native.stdout and "rho:recv-persistent" in native.stdout, native.stdout

    # Run equivalent closed encoding in reflective and reflective-await
    m1 = "(POutput (NQuote (PZero)) (PZero))"
    m2 = "(POutput (NQuote (POutput (NQuote (PZero)) (PZero))) (PZero))"
    chan_recv = "(NQuote (PZero))"
    chan_out1 = "(NQuote (PDrop (NQuote (PZero))))"
    # Use distinct observable outputs on channels d1, d2 so both messages visibly fire.
    d1 = "(NQuote (POutput (NQuote (PZero)) (PZero)))"
    d2 = "(NQuote (POutput (NQuote (POutput (NQuote (PZero)) (PZero))) (PZero)))"
    recv_refl = f"(PInputPersist {chan_recv} (x0. (x1. x1)))"
    recv_await = f"(whenever (x0. (clauses (take (POutput {chan_recv} x0)) (make x0))))"
    sends = f"(POutput {chan_recv} (POutput {d1} (PZero)))\n(POutput {chan_recv} (POutput {d2} (PZero)))"

    rows_r, fin_r, _ = run_tcalc(
        binary, work, "pers_two_refl", pers_refl, f"{recv_refl}\n{sends}", profile=None
    )
    rows_a, fin_a, _ = run_tcalc(
        binary, work, "pers_two_await", pers_await, f"{recv_await}\n{sends}", profile=None
    )
    assert fin_r and fin_a and len(rows_r) == 1 and len(rows_a) == 1, (rows_r, rows_a)
    out_r, out_a = show_tree(rows_r[0]), show_tree(rows_a[0])
    assert f"(POutput {d1} (PZero))" in out_r and f"(POutput {d2} (PZero))" in out_r, out_r
    assert "PInputPersist" in out_r, out_r
    assert f"(POutput {d1} (PZero))" in out_a and f"(POutput {d2} (PZero))" in out_a, out_a
    assert "whenever" in out_a, out_a
    print("  [PASS] RhoPersistent two-message delivery matches native (both reflective & whenever)")

    # Negative controls: 0 sends stays inert; 1 send fires once and terminates cleanly
    rows_0, fin_0, _ = run_tcalc(
        binary, work, "pers_zero_refl", pers_refl, recv_refl, profile=None
    )
    assert fin_0 and len(rows_0) == 1 and "PInputPersist" in show_tree(rows_0[0])
    rows_1, fin_1, _ = run_tcalc(
        binary,
        work,
        "pers_one_await",
        pers_await,
        f"{recv_await}\n(POutput {chan_recv} (POutput {d1} (PZero)))",
        profile=None,
    )
    assert fin_1 and len(rows_1) == 1 and f"(POutput {d1} (PZero))" in show_tree(rows_1[0])
    print("  [PASS] RhoPersistent negative controls (0 sends inert, 1 send terminates)")


# ---------------------------------------------------------------------------
# Suite B: RhoCost + RhoCostSpace
# ---------------------------------------------------------------------------

def run_suite_cost(binary: Path, work: Path) -> Tuple[Dict[str, str], str]:
    print("\n=== Suite B: RhoCost & RhoCostSpace ===")
    imgs = compile_transform_dual(
        binary,
        work,
        RHO_DIR / "RhoCost.module",
        "RhoCost",
        projections=("values", "transform", "recording", "with-proofs"),
    )
    assert '(normal-cancel ("NQuote" ("CDrop" $x)) $x)' in imgs["values"]
    print("  [PASS] RhoCost compiled all 4 projections (values/transform/recording/with-proofs, PeTTa==HE)")

    # Verify empty signature head is syntactically unrepresentable in RhoCost.module
    mod_txt = (RHO_DIR / "RhoCost.module").read_text(encoding="utf-8")
    assert "SOne ." in mod_txt and "SConsSig ." in mod_txt and ": Sig;" in mod_txt
    assert "SEmptySig" not in mod_txt

    cost_space = compile_space_dual(
        binary, work, RHO_DIR / "RhoCost.module", "RhoCostSpace", "reflective"
    )
    compile_space_dual(
        binary, work, RHO_DIR / "RhoCost.module", "RhoCostSpace", "reflective-await"
    )
    print("  [PASS] RhoCostSpace compiled (reflective & reflective-await, PeTTa==HE)")

    # 1. Full 15-file corpus + examples + reject_dequote.rho parity against native --profile cost
    files = sorted(
        [*COST_RUN_DIR.glob("*.rho"), *COST_RUN_DIR.glob("*.mrho"),
         *COST_EXAMPLES_DIR.glob("*.rho"), *COST_EXAMPLES_DIR.glob("*.mrho"),
         REJECT_DEQUOTE_PATH]
    )
    assert len(files) == 18, [f.name for f in files]
    for path in files:
        text = path.read_text(encoding="utf-8")
        ast = parse_mrho_cost(text) if path.suffix == ".mrho" else parse_rho_cost(text)
        expected = native_cost_quiescence(binary, path)
        got, nsteps = step_cost_quiescence(
            binary, work, f"corpus_{path.stem}", imgs["values"], imgs["transform"], ast
        )
        assert got == expected, (path.name, "\n  got:", got, "\n  exp:", expected)
    print(f"  [PASS] 18/18 corpus + example + reject_dequote.rho exact parity with native --profile cost")

    # 2. Reflective COMM-only dequotation negative control + nested-receiver-depth-shift + binder-beside-purse
    C = f'("NSig" {sig_s("pay")})'
    BASE = f'("NSig" {sig_s("base")})'
    DONE = f'("CSigned" ("PNil") {sig_s("done")})'
    PAY = f'("CSigned" ("PNil") {sig_s("payload")})'
    SEND_PAY = f'("PSend" {C} {PAY})'
    RECV_DONE = f'("PRecv" {C} (x. (px. {DONE})))'
    WHOLE = lambda s: f'("CSigned" ("PPar" {RECV_DONE} {SEND_PAY}) {s})'
    PURSE = lambda *st: f'("CPurse" {C} {stack_s(*st)})'

    # Static *@{payload} stays stuck
    recv_static = f'("PRecv" {C} (x. (px. ("CDrop" ("NQuote" {PAY})))))'
    c_static = cfg_s(f'("CSigned" ("PPar" {recv_static} {SEND_PAY}) {sig_s("a")})', PURSE(sig_s("a")))
    rows, ok, _ = query_goal(binary, work, "cost_static_drop", imgs["transform"], imgs["values"], "stepObserved", c_static)
    assert ok and len(rows) == 1 and '("CDrop" ("NQuote"' in show_tree(rows[0][0]), rows

    # nested-receiver-depth-shift: inner binder preserved, outer *x dequotes
    recv_nested = (
        f'("PRecv" {C} (x. (px. ("CSigned" ("PRecv" {BASE} (y. (py. ("CJoin" py px)))) {sig_s("seal")}))))'
    )
    c_nested = cfg_s(f'("CSigned" ("PPar" {recv_nested} {SEND_PAY}) {sig_s("alice")})', PURSE(sig_s("alice")))
    rows, ok, _ = query_goal(binary, work, "cost_nested_shift", imgs["transform"], imgs["values"], "stepObserved", c_nested)
    assert ok and len(rows) == 1
    dec_nested = decode_cost_term(rows[0][0])
    expected_nested = mk_cpar([
        CPurse(NSig(SymSig("pay")), SEmpty()),
        CSigned(PRecv(NSig(SymSig("base")), mk_cpar([CDrop(NBound(0)), CSigned(PNil(), SymSig("payload"))])), SymSig("seal")),
    ])
    assert dec_nested == expected_nested, (dec_nested, expected_nested)

    # Binder-bearing term sitting beside covered purses stays intact
    bystander = f'("CSigned" ("PRecv" {BASE} (z. (pz. pz))) {sig_s("keep")})'
    c_byst = cfg_s(WHOLE(sig_s("a")), bystander, PURSE(sig_s("a")))
    rows, ok, _ = query_goal(binary, work, "cost_bystander", imgs["transform"], imgs["values"], "stepObserved", c_byst)
    assert ok and len(rows) == 1
    dec_byst = decode_cost_term(rows[0][0])
    assert CSigned(PRecv(NSig(SymSig("base")), CDrop(NBound(0))), SymSig("keep")) in dec_byst.items
    print("  [PASS] Reflective COMM-only dequotation, nested-receiver-depth-shift & bystander binder preservation")

    # 3. Diagonal Control #1: demand {a,b,c}, purses [{a*b}, {c}] AND [{c}, {a*b}] -> exact count = 1 each + proof replay
    d_abc = sig_s("a", "b", "c")
    p_ab, p_c, p_d = PURSE(sig_s("a", "b")), PURSE(sig_s("c")), PURSE(sig_s("d"))
    for label, plist in [("diag1_ab_c", [p_ab, p_c]), ("diag1_c_ab", [p_c, p_ab])]:
        c_in = cfg_s(WHOLE(d_abc), *plist)
        fields = assemble_values(binary, work, f"cost_{label}", imgs["values"], c_in)
        rows_rec, ok_rec, _ = query_goal(
            binary, work, f"cost_{label}_rec", imgs["recording"], None, "stepConfig", fields, record=True
        )
        assert ok_rec and len(rows_rec) == 1, (label, len(rows_rec))
        proof_s, val_s = show_tree(rows_rec[0][0]), show_tree(rows_rec[0][1])
        replay_proof(binary, work, f"cost_{label}_chk", imgs["with-proofs"], "stepConfig", fields, proof_s, val_s, expect_valid=True)
        # Forged-conclusion & forged-proof rejection
        forged_val = val_s.replace('"done"', '"forged"')
        replay_proof(binary, work, f"cost_{label}_forge_val", imgs["with-proofs"], "stepConfig", fields, proof_s, forged_val, expect_valid=False)
        forged_proof = proof_s.replace('"done"', '"forged"')
        replay_proof(binary, work, f"cost_{label}_forge_prf", imgs["with-proofs"], "stepConfig", fields, forged_proof, val_s, expect_valid=False)
    # Negative control: {a,b,c} with [{a*b}, {d}] -> 0 covers
    c_miss = cfg_s(WHOLE(d_abc), p_ab, p_d)
    rows_miss, ok_miss, _ = query_goal(binary, work, "cost_diag1_miss", imgs["transform"], imgs["values"], "stepConfig", c_miss)
    assert ok_miss and len(rows_miss) == 0, rows_miss
    print("  [PASS] Diagonal Control #1: {a,b,c} with [{a*b},{c}] & [{c},{a*b}] exact count=1 + proof replay & forgery rejection")

    # 4. Diagonal Control #2: demand {a,a,b}, purses: two {a*b} + one {a} -> exact count = 2 (no duplicate a choice)
    d_aab = sig_s("a", "a", "b")
    c_d2_dist = cfg_s(WHOLE(d_aab), PURSE(sig_s("a", "b"), sig_s("m0")), PURSE(sig_s("a", "b"), sig_s("m1")), PURSE(sig_s("a"), sig_s("m2")))
    rows_s, ok_s, _ = query_goal(binary, work, "cost_d2_dist_s", imgs["transform"], imgs["values"], "stepConfig", c_d2_dist)
    rows_o, ok_o, _ = query_goal(binary, work, "cost_d2_dist_o", imgs["transform"], imgs["values"], "stepObserved", c_d2_dist)
    assert ok_s and ok_o and len(rows_s) == 2 and len(rows_o) == 2, (len(rows_s), len(rows_o))

    c_d2_eq = cfg_s(WHOLE(d_aab), PURSE(sig_s("a", "b")), PURSE(sig_s("a", "b")), PURSE(sig_s("a")))
    rows_es, ok_es, _ = query_goal(binary, work, "cost_d2_eq_s", imgs["transform"], imgs["values"], "stepConfig", c_d2_eq)
    rows_eo, ok_eo, _ = query_goal(binary, work, "cost_d2_eq_o", imgs["transform"], imgs["values"], "stepObserved", c_d2_eq)
    assert ok_es and ok_eo and len(rows_es) == 2 and len(rows_eo) == 1, (len(rows_es), len(rows_eo))
    print("  [PASS] Diagonal Control #2: {a,a,b} with 2*{a*b}+1*{a} exact count=2 occurrences (1 erased multiset when tails match)")

    # 5. Duplicate purses, duplicate factors a*a, empty purse negative, and FundedPersistentContacts negative
    c_dup = cfg_s(WHOLE(sig_s("a")), PURSE(sig_s("a")), PURSE(sig_s("a")))
    r_dup_s, _, _ = query_goal(binary, work, "cost_dup_s", imgs["transform"], imgs["values"], "stepConfig", c_dup)
    r_dup_o, _, _ = query_goal(binary, work, "cost_dup_o", imgs["transform"], imgs["values"], "stepObserved", c_dup)
    assert len(r_dup_s) == 2 and len(r_dup_o) == 1

    c_aa_two = cfg_s(WHOLE(sig_s("a", "a")), PURSE(sig_s("a")), PURSE(sig_s("a")))
    c_aa_one = cfg_s(WHOLE(sig_s("a", "a")), PURSE(sig_s("a", "a")))
    c_empty = cfg_s(WHOLE(sig_s("a")), f'("CPurse" {C} ("SEmpty"))')
    assert len(query_goal(binary, work, "cost_aa_two", imgs["transform"], imgs["values"], "stepConfig", c_aa_two)[0]) == 1
    assert len(query_goal(binary, work, "cost_aa_one", imgs["transform"], imgs["values"], "stepConfig", c_aa_one)[0]) == 1
    assert len(query_goal(binary, work, "cost_empty_neg", imgs["transform"], imgs["values"], "stepConfig", c_empty)[0]) == 0

    # FundedPersistentContacts: 1st contact pays coin & succeeds, 2nd contact blocked on empty purse
    recv_p = f'("PRecvPersist" {C} (x. (px. {DONE})))'
    send_p1 = f'("PSend" {C} ("CSigned" ("PNil") {sig_s("m1")}))'
    send_p2 = f'("PSend" {C} ("CSigned" ("PNil") {sig_s("m2")}))'
    c_fp = cfg_s(f'("CSigned" {recv_p} {sig_s("a")})', f'("CSigned" {send_p1} {sig_s("b")})', f'("CSigned" {send_p2} {sig_s("b")})', PURSE(sig_s("a", "b")))
    fp1, ok1, _ = query_goal(binary, work, "cost_fp1", imgs["transform"], imgs["values"], "stepConfig", c_fp)
    assert ok1 and len(fp1) == 2, len(fp1)
    fp2, ok2, _ = query_goal(binary, work, "cost_fp2", imgs["transform"], None, "stepConfig", show_tree(fp1[0][0]))
    assert ok2 and len(fp2) == 0, fp2
    print("  [PASS] Duplicate purses, a*a factors, empty purse negative, and FundedPersistentContacts 2nd-contact block")

    # 6. Exact-cover frontier counts C(6,3)=20, C(8,4)=70, C(10,5)=252
    for n, k, expected_cnt in [(6, 3, 20), (8, 4, 70), (10, 5, 252)]:
        purses = cfg_s(*[PURSE(sig_s("a"), sig_s(f"id{i}")) for i in range(n)])
        demand = sig_s(*(["a"] * k))
        t0 = time.monotonic()
        rows_c, ok_c, log_c = query_goal(
            binary, work, f"cost_c_{n}_{k}", imgs["transform"], None, "coverConfig", f"{C} {purses} {demand}", budget=2000000
        )
        ms = (time.monotonic() - t0) * 1000.0
        assert ok_c and len(rows_c) == expected_cnt, (n, k, len(rows_c), ok_c)
        print(f"  [PASS] coverConfig C({n},{k}) = {len(rows_c)} exact covers in {ms:.1f}ms ({log_c})")

    # 7. RhoCostSpace fast-path parity on parallel_settlement.mrho (8 settlements)
    atoms = []
    for i in range(1, 9):
        ch = f'(NSig (SymSig "ledger{i}"))'
        bk = f'(SymSig "bank{i}")'
        atoms.append(f'(CSignedWhole {ch} (x0. (x1. (CSignedNil (SymSig "settled{i}")))) (CSignedNil (SymSig "pay{i}")) {bk})')
        atoms.append(f'(CPurse {ch} (SCons {bk} (SEmpty)))')
    rows_sp, fin_sp, _ = run_tcalc(
        binary, work, "cost_space_settle8", cost_space, "\n".join(atoms), profile=None
    )
    assert fin_sp and len(rows_sp) == 1
    out_sp = show_tree(rows_sp[0])
    for i in range(1, 9):
        assert f'(CSignedNil (SymSig "settled{i}"))' in out_sp
        assert f'(CPurse (NSig (SymSig "ledger{i}")) (SEmpty))' in out_sp
    print("  [PASS] RhoCostSpace fast path matches parallel_settlement.mrho (8/8 settlements)")

    return imgs, cost_space


# ---------------------------------------------------------------------------
# Suite C: RhoReceipts
# ---------------------------------------------------------------------------

def run_suite_receipts(binary: Path, work: Path, cost_imgs: Dict[str, str]) -> None:
    print("\n=== Suite C: RhoReceipts ===")
    imgs = compile_transform_dual(binary, work, RHO_DIR / "RhoReceipts.module", "RhoReceipts")
    print("  [PASS] RhoReceipts compiled (values & transform, PeTTa==HE)")

    C = f'("NSig" {sig_s("c")})'
    MARKET = f'("NSig" {sig_s("market")})'
    SPOT = f'("NSig" {sig_s("spot")})'
    FWD = f'("NSig" {sig_s("forward")})'
    DONE = f'("CSigned" ("PNil") {sig_s("done")})'
    PAY = f'("CSigned" ("PNil") {sig_s("pay")})'
    RECV_DONE = f'("PRecv" {C} (x. (px. {DONE})))'
    SEND_PAY = f'("PSend" {C} {PAY})'
    WHOLE = lambda s: f'("CSigned" ("PPar" {RECV_DONE} {SEND_PAY}) {s})'
    PURSE = lambda *st: f'("CPurse" {C} {stack_s(*st)})'

    # 1. Observer transparency: eraseState(stepReceipt(initState(cfg))) == stepConfig(cfg)
    def check_transparency(label: str, config_str: str) -> None:
        st_rows, ok_i, _ = query_goal(binary, work, f"rcpt_init_{label}", imgs["transform"], imgs["values"], "initState", config_str)
        assert ok_i and len(st_rows) == 1
        st0 = show_tree(st_rows[0][0])
        r_steps, ok_r, _ = query_goal(binary, work, f"rcpt_st_{label}", imgs["transform"], None, "stepReceipt", st0)
        assert ok_r
        erased_cfgs = []
        for idx, row in enumerate(r_steps):
            er, ok_e, _ = query_goal(binary, work, f"rcpt_er_{label}_{idx}", imgs["transform"], None, "eraseState", show_tree(row[0]))
            assert ok_e and len(er) == 1
            erased_cfgs.append(show_tree(er[0][0]))
        c_steps, ok_c, _ = query_goal(binary, work, f"cost_tr_{label}", cost_imgs["transform"], cost_imgs["values"], "stepConfig", config_str)
        assert ok_c
        direct_cfgs = [show_tree(r[0]) for r in c_steps]
        assert Counter(erased_cfgs) == Counter(direct_cfgs), (label, erased_cfgs, direct_cfgs)

    check_transparency("whole", cfg_s(WHOLE(sig_s("a")), PURSE(sig_s("a"))))
    check_transparency("split", cfg_s(f'("CSigned" {RECV_DONE} {sig_s("a")})', f'("CSigned" {SEND_PAY} {sig_s("b")})', PURSE(sig_s("a")), PURSE(sig_s("b"))))
    check_transparency("dup_purses", cfg_s(WHOLE(sig_s("a")), PURSE(sig_s("a")), PURSE(sig_s("a"))))
    check_transparency("diag1", cfg_s(WHOLE(sig_s("a", "b", "c")), PURSE(sig_s("c")), PURSE(sig_s("a", "b"))))
    check_transparency("diag2", cfg_s(WHOLE(sig_s("a", "a", "b")), PURSE(sig_s("a", "b"), sig_s("m0")), PURSE(sig_s("a", "b"), sig_s("m1")), PURSE(sig_s("a"), sig_s("m2"))))
    print("  [PASS] Observer transparency (eraseState . stepReceipt . initState == stepConfig) across 5 shapes")

    # 2. 3-stage notary_chain: exact duplicate cause arcs () -> (0,0) -> (1,1)
    stage2 = f'("CSigned" ("PPar" ("PRecv" {MARKET} (x2. (px2. ("CSigned" ("PNil") {sig_s("espresso")})))) ("PSend" {MARKET} ("CSigned" ("PNil") {sig_s("brewed")}))) {sig_s("cafe")})'
    stage1 = f'("CSigned" ("PPar" ("PRecv" {MARKET} (x1. (px1. {stage2}))) ("PSend" {MARKET} ("CSigned" ("PNil") {sig_s("roasted")}))) {sig_s("roaster")})'
    stage0 = f'("CSigned" ("PPar" ("PRecv" {MARKET} (x0. (px0. {stage1}))) ("PSend" {MARKET} ("CSigned" ("PNil") {sig_s("harvest")}))) {sig_s("farm")})'
    purse_m = f'("CPurse" {MARKET} {stack_s(sig_s("farm"), sig_s("roaster"), sig_s("cafe"))})'
    PINIT = '("PInit")'
    PFROM0 = '("PFrom" ("EZ"))'
    st_cur = f'("TState" ("EZ") {ocfg_s((PINIT, stage0), (PINIT, purse_m))} ("LogNil"))'
    expected_causes = [Counter(), Counter({0: 2}), Counter({1: 2})]
    expected_sigs = [SymSig("farm"), SymSig("roaster"), SymSig("cafe")]
    for step_idx in range(3):
        obs_rows, ok_o, _ = query_goal(binary, work, f"notary_obs_{step_idx}", imgs["transform"], None, "stepReceiptObserved", st_cur)
        step_rows, ok_s, _ = query_goal(binary, work, f"notary_st_{step_idx}", imgs["transform"], None, "stepReceipt", st_cur)
        assert ok_o and ok_s and len(obs_rows) == 1 and len(step_rows) == 1
        ev_id, causes, funds, consumed, _ = parse_obs_receipt(obs_rows[0][0])
        assert ev_id == step_idx and causes == expected_causes[step_idx] and consumed == expected_sigs[step_idx], (
            step_idx, ev_id, causes, consumed
        )
        assert funds == Counter({(NSig(SymSig("market")), expected_sigs[step_idx]): 1})
        st_cur = show_tree(step_rows[0][0])
    # Quiescent after 3 stages
    done_rows, ok_d, _ = query_goal(binary, work, "notary_done", imgs["transform"], None, "stepReceipt", st_cur)
    assert ok_d and len(done_rows) == 0
    print("  [PASS] 3-stage notary_chain receipts: exact duplicate causes {}, {0:2}, {1:2}")

    # 3. Two independent settlements: no false causal arc
    ind_a = f'("CSigned" ("PPar" ("PRecv" {SPOT} (x. (px. ("CSigned" ("PNil") {sig_s("spot-done")})))) ("PSend" {SPOT} ("CSigned" ("PNil") {sig_s("spot-pay")}))) {sig_s("trader-a")})'
    ind_b = f'("CSigned" ("PPar" ("PRecv" {FWD} (x. (px. ("CSigned" ("PNil") {sig_s("fwd-done")})))) ("PSend" {FWD} ("CSigned" ("PNil") {sig_s("fwd-pay")}))) {sig_s("trader-b")})'
    purse_spot = f'("CPurse" {SPOT} {stack_s(sig_s("trader-a"))})'
    purse_fwd = f'("CPurse" {FWD} {stack_s(sig_s("trader-b"))})'
    st_ind = f'("TState" ("EZ") {ocfg_s((PINIT, ind_a), (PINIT, ind_b), (PINIT, purse_spot), (PINIT, purse_fwd))} ("LogNil"))'
    r1_obs, _, _ = query_goal(binary, work, "ind_obs_0", imgs["transform"], None, "stepReceiptObserved", st_ind)
    r1_st, _, _ = query_goal(binary, work, "ind_st_0", imgs["transform"], None, "stepReceipt", st_ind)
    assert len(r1_obs) == 2 and len(r1_st) == 2
    for row in r1_obs:
        _, causes, _, _, _ = parse_obs_receipt(row[0])
        assert causes == Counter(), causes
    r2_obs, _, _ = query_goal(binary, work, "ind_obs_1", imgs["transform"], None, "stepReceiptObserved", show_tree(r1_st[0][0]))
    assert len(r2_obs) == 1
    ev2_id, causes2, _, _, _ = parse_obs_receipt(r2_obs[0][0])
    assert ev2_id == 1 and causes2 == Counter(), (ev2_id, causes2)
    print("  [PASS] Two independent settlements: zero false causal arcs across both steps")

    # 4. Duplicate purses: identical producer (1 ObsReceipt) vs distinct producers PInit/PFrom(0) (2 distinct ObsReceipts)
    st_same = f'("TState" ("EZ") {ocfg_s((PINIT, WHOLE(sig_s("a"))), (PINIT, PURSE(sig_s("a"))), (PINIT, PURSE(sig_s("a"))))} ("LogNil"))'
    st_diff = f'("TState" ("ES" ("EZ")) {ocfg_s((PINIT, WHOLE(sig_s("a"))), (PINIT, PURSE(sig_s("a"))), (PFROM0, PURSE(sig_s("a"))))} ("LogNil"))'
    obs_same, _, _ = query_goal(binary, work, "rcpt_same", imgs["transform"], None, "stepReceiptObserved", st_same)
    obs_diff, _, _ = query_goal(binary, work, "rcpt_diff", imgs["transform"], None, "stepReceiptObserved", st_diff)
    assert len(obs_same) == 1 and len(obs_diff) == 2
    diff_causes = sorted([sorted(parse_obs_receipt(r[0])[1].elements()) for r in obs_diff])
    assert diff_causes == [[], [0]], diff_causes
    print("  [PASS] Producer-tag separation: same producer collapses to 1 receipt; PInit vs PFrom(0) yields 2 distinct receipts")

    # 5. Diagonal Control #1 & #2 on RhoReceipts
    for label, plist in [("d1_ab_c", [PURSE(sig_s("a", "b")), PURSE(sig_s("c"))]),
                         ("d1_c_ab", [PURSE(sig_s("c")), PURSE(sig_s("a", "b"))])]:
        st = f'("TState" ("EZ") {ocfg_s((PINIT, WHOLE(sig_s("a", "b", "c"))), *[(PINIT, p) for p in plist])} ("LogNil"))'
        o, ok, _ = query_goal(binary, work, f"rcpt_{label}", imgs["transform"], None, "stepReceiptObserved", st)
        assert ok and len(o) == 1
        _, causes, funds, _, _ = parse_obs_receipt(o[0][0])
        assert causes == Counter() and funds == Counter({(NSig(SymSig("c")), mk_sigmul([SymSig("a"), SymSig("b")])): 1, (NSig(SymSig("c")), SymSig("c")): 1})

    st_d2 = f'("TState" ("ES" ("EZ")) {ocfg_s((PINIT, WHOLE(sig_s("a", "a", "b"))), (PINIT, PURSE(sig_s("a", "b"))), (PFROM0, PURSE(sig_s("a", "b"))), (PINIT, PURSE(sig_s("a"))))} ("LogNil"))'
    o_d2, ok_d2, _ = query_goal(binary, work, "rcpt_d2", imgs["transform"], None, "stepReceiptObserved", st_d2)
    assert ok_d2 and len(o_d2) == 2
    d2_causes = sorted([sorted(parse_obs_receipt(r[0])[1].elements()) for r in o_d2])
    assert d2_causes == [[], [0]], d2_causes
    print("  [PASS] RhoReceipts Diagonal Controls #1 (both orders=1) & #2 (exact 2 distinct causal receipts)")

    # 6. Funded persistent negative repeated-empty-purse control on RhoReceipts
    recv_p = f'("PRecvPersist" {C} (x. (px. {DONE})))'
    fp_recv = f'("CSigned" {recv_p} {sig_s("a")})'
    fp_send = f'("CSigned" {SEND_PAY} {sig_s("b")})'
    st_fp = f'("TState" ("EZ") {ocfg_s((PINIT, fp_recv), (PINIT, fp_send), (PINIT, fp_send), (PINIT, PURSE(sig_s("a", "b"))))} ("LogNil"))'
    r_fp1, ok1, _ = query_goal(binary, work, "rcpt_fp1", imgs["transform"], None, "stepReceipt", st_fp)
    assert ok1 and len(r_fp1) >= 1
    r_fp2, ok2, _ = query_goal(binary, work, "rcpt_fp2", imgs["transform"], None, "stepReceipt", show_tree(r_fp1[0][0]))
    assert ok2 and len(r_fp2) == 0
    print("  [PASS] RhoReceipts FundedPersistentContacts negative repeated-empty-purse control")


# ---------------------------------------------------------------------------
# Suite D: RhoMeTTa
# ---------------------------------------------------------------------------

def plist_s(*procs: str) -> str:
    acc = '("ProcNil")'
    for p in reversed(procs):
        acc = f'("ProcCons" {p} {acc})'
    return acc


def run_suite_rhometta(binary: Path, work: Path) -> None:
    print("\n=== Suite D: RhoMeTTa ===")
    imgs = compile_transform_dual(binary, work, RHO_DIR / "RhoMeTTa.module", "RhoMeTTaClosed")
    print("  [PASS] RhoMeTTaClosed compiled (values & transform, PeTTa==HE)")

    CH0 = '("NQuote" ("PZero"))'
    CH1 = '("NQuote" ("POutput" ("NQuote" ("PZero")) ("PZero")))'
    WEMPTY = '("WEmpty")'
    WBASE = '("WAdd" ("WSym" "base") ("WEmpty"))'

    def step(tag: str, world: str, procs: str) -> List[str]:
        rows, ok, _ = query_goal(
            binary, work, f"rm_{tag}", imgs["transform"], imgs["values"], "rmStepIn", f"{world} {procs}"
        )
        assert ok, (tag, rows)
        return [show_tree(r[0]) for r in rows]

    # 1. Pure reflective COMM dequotation + static drop stuck + nested binder + inside quote
    # Verify open seam: RhoMeTTaOf has zero authored inferences for evalPayload
    rm_src = (RHO_DIR / "RhoMeTTa.module").read_text(encoding="utf-8")
    assert "evalPayload(Term) -> (HostOutcome);" in rm_src
    assert "|- evalPayload(" not in rm_src
    assert "(evalPayload " in imgs["transform"]
    o1 = step("deq", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PVal" ("WSym" "ok")))'))
    assert o1 == ['("StepOk" ("ProcCons" ("PVal" ("WSym" "ok")) ("ProcNil")))'], o1

    o2 = step("static", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" ("NQuote" ("PVal" ("WSym" "stay"))))))', f'("POutput" {CH0} ("PZero"))'))
    assert o2 == ['("StepOk" ("ProcCons" ("PDrop" ("NQuote" ("PVal" ("WSym" "stay")))) ("ProcNil")))'], o2

    o3 = step("nested", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PInput" x (y. ("PJoin" ("PDrop" y) ("PDrop" x))))))', f'("POutput" {CH0} ("PVal" ("WSym" "v")))'))
    assert len(o3) == 1 and '("PDrop" v)' in o3[0] and '("PVal" ("WSym" "v"))' in o3[0], o3

    o4 = step("inquote", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("POutput" ("NQuote" ("POutput" x ("PZero"))) ("PZero"))))', f'("POutput" {CH0} ("PVal" ("WSym" "q")))'))
    assert o4 == ['("StepOk" ("ProcCons" ("POutput" ("NQuote" ("POutput" ("NQuote" ("PVal" ("WSym" "q"))) ("PZero"))) ("PZero")) ("ProcNil")))'], o4
    print("  [PASS] Reflective COMM-only dequotation, static drop stuck, nested binder & quoted substitution")

    # 2. Persistent receive + deferred PEval payload across two messages
    pers_in = f'("PInputPersist" {CH0} (x. ("PDrop" x)))'
    p_s1 = f'("POutput" {CH0} ("PEval" ("WVal" ("WSym" "m1"))))'
    p_s2 = f'("POutput" {CH0} ("PEval" ("WVal" ("WSym" "m2"))))'
    o_p1 = step("pers1", WEMPTY, plist_s(pers_in, p_s1, p_s2))
    assert len(o_p1) == 2 and all("PInputPersist" in s for s in o_p1), o_p1
    # Take one successor and step again; both m1 and m2 should now be delivered
    ps_after1 = o_p1[0][len('("StepOk" '):-1]
    o_p2 = step("pers2", WEMPTY, ps_after1)
    assert len(o_p2) == 1 and '"m1"' in o_p2[0] and '"m2"' in o_p2[0] and "PInputPersist" in o_p2[0], o_p2
    print("  [PASS] Persistent receive + deferred PEval across 2 messages")

    # 3. Zero-answer payloads (WNone and langdef/basis/Failure.Empty) leave COMM stuck
    for tag, expr in [("wnone", '("WNone")'), ("basis_empty", '("Empty")')]:
        o0 = step(tag, WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" {expr}))'))
        assert o0 == [], (tag, o0)
    print("  [PASS] Zero-answer payloads (WNone & Failure.Empty) leave COMM redex stuck")

    # 4. Multi-answer payloads (WEither & OrderedChoice.Superpose) + Branch.If
    o_e = step("weither", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("WEither" ("WVal" ("WSym" "a")) ("WVal" ("WSym" "b")))))'))
    assert len(o_e) == 2 and any('"a"' in s for s in o_e) and any('"b"' in s for s in o_e), o_e

    sup_expr = '("Superpose" ("Cons" ("WSym" "x") ("Cons" ("WSym" "y") ("Nil"))))'
    o_sup = step("basis_sup", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" {sup_expr}))'))
    assert len(o_sup) == 2 and any('"x"' in s for s in o_sup) and any('"y"' in s for s in o_sup), o_sup

    o_if_t = step("basis_if_t", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("If" ("True") ("WSym" "yes") ("WSym" "no"))))'))
    o_if_f = step("basis_if_f", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("If" ("False") ("WSym" "yes") ("WSym" "no"))))'))
    assert o_if_t == ['("StepOk" ("ProcCons" ("PVal" ("WSym" "yes")) ("ProcNil")))'], o_if_t
    assert o_if_f == ['("StepOk" ("ProcCons" ("PVal" ("WSym" "no")) ("ProcNil")))'], o_if_f
    print("  [PASS] Multi-answer branching (WEither, OrderedChoice.Superpose) & Branch.If")

    # 5. Sibling isolation: writer's WPut("secret", WReadAll) never leaks into sibling reader's WReadAll
    writer_ps = plist_s(
        f'("PInput" {CH0} (x. ("PDrop" x)))',
        f'("POutput" {CH0} ("PEval" ("WPut" ("WSym" "secret") ("WReadAll"))))',
        f'("PInput" {CH1} (y. ("PDrop" y)))',
        f'("POutput" {CH1} ("PEval" ("WReadAll")))',
    )
    o_sib1 = step("sib1", WBASE, writer_ps)
    # 3 step outcomes: 2 from writer seeing {secret, base}, 1 from reader seeing {base}
    assert len(o_sib1) == 3, o_sib1
    # Pick the branch where writer already ran and emitted PVal("secret"), then run sibling reader against same frozen WBASE
    writer_ran = [s for s in o_sib1 if '("PVal" ("WSym" "secret"))' in s]
    assert len(writer_ran) == 1, writer_ran
    ps_after_writer = writer_ran[0][len('("StepOk" '):-1]
    o_sib2 = step("sib2", WBASE, ps_after_writer)
    # Reader sees ONLY "base", NEVER a second "secret"!
    assert len(o_sib2) == 1 and o_sib2[0].count('("PVal" ("WSym" "secret"))') == 1 and o_sib2[0].count('("PVal" ("WSym" "base"))') == 1, o_sib2
    print("  [PASS] Sibling isolation: writer scratch WPut never leaks to sibling reader")

    # 6. hostToProc embedding vs inert PVal wrapping
    emb_proc = f'("HostProc" ("POutput" {CH1} ("PVal" ("WSym" "delivered"))))'
    ps_emb = plist_s(
        f'("PInput" {CH0} (x. ("PDrop" x)))',
        f'("POutput" {CH0} ("PEval" ("WVal" {emb_proc})))',
        f'("PInput" {CH1} (y. ("PDrop" y)))',
    )
    o_emb1 = step("emb1", WEMPTY, ps_emb)
    assert len(o_emb1) == 1 and "POutput" in o_emb1[0] and "HostProc" not in o_emb1[0], o_emb1
    o_emb2 = step("emb2", WEMPTY, o_emb1[0][len('("StepOk" '):-1])
    assert o_emb2 == ['("StepOk" ("ProcCons" ("PVal" ("WSym" "delivered")) ("ProcNil")))'], o_emb2
    print("  [PASS] hostToProc embeds active HostProc directly (participates in next COMM) while data wraps in PVal")

    # 7. Affine OwnHandle export (single & distinct succeed; duplicate -> StepAliasFault) + StepRaised
    o_own1 = step("own1", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("WVal" ("OwnHandle" "h1"))))'))
    assert len(o_own1) == 1 and o_own1[0].startswith('("StepOk"'), o_own1
    o_own_pair = step("own2_ok", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("WEither" ("WVal" ("OwnHandle" "h1")) ("WVal" ("OwnHandle" "h2")))))'))
    assert len(o_own_pair) == 2 and all(s.startswith('("StepOk"') for s in o_own_pair), o_own_pair
    o_own_bad = step("own_alias", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("WEither" ("WVal" ("OwnHandle" "h1")) ("WVal" ("OwnHandle" "h1")))))'))
    assert o_own_bad == ['("StepAliasFault")'], o_own_bad
    o_raise = step("raised", WEMPTY, plist_s(f'("PInput" {CH0} (x. ("PDrop" x)))', f'("POutput" {CH0} ("PEval" ("WVal" ("RaiseHost" ("WSym" "boom")))))'))
    assert o_raise == ['("StepRaised" ("WSym" "boom"))'], o_raise
    print("  [PASS] Affine OwnHandle export (single/distinct OK, duplicate -> StepAliasFault) & StepRaised")

    # 8. topValues preserves occurrence order & multiplicity without re-evaluating
    ps_tv = plist_s(
        '("PVal" ("WSym" "first"))',
        f'("POutput" {CH0} ("PEval" ("RaiseHost" ("WSym" "never-eval"))))',
        '("PVal" ("WSym" "first"))',
        f'("PDrop" {CH0})',
        '("PVal" ("WSym" "second"))',
    )
    tv_rows, ok_tv, _ = query_goal(binary, work, "rm_topvals", imgs["transform"], imgs["values"], "topValues", ps_tv)
    assert ok_tv and len(tv_rows) == 1
    assert show_tree(tv_rows[0][0]) == '("HCons" ("WSym" "first") ("HCons" ("WSym" "first") ("HCons" ("WSym" "second") ("HNil"))))'
    print("  [PASS] topValues preserves exact order & multiplicity without re-evaluating")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="Path to cetta binary")
    parser.add_argument("work", type=Path, help="Scratch directory for compiled images")
    args = parser.parse_args()
    binary = args.binary.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    t0 = time.monotonic()
    run_suite_core_and_persistent(binary, work)
    cost_imgs, _ = run_suite_cost(binary, work)
    run_suite_receipts(binary, work, cost_imgs)
    run_suite_rhometta(binary, work)
    dt = time.monotonic() - t0
    print(f"\nALL RHO MODULE SUITES PASSED (RhoCore, RhoPersistent, RhoCost, RhoReceipts, RhoMeTTa) in {dt:.1f}s.")


if __name__ == "__main__":
    main()
