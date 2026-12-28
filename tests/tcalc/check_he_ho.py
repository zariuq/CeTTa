#!/usr/bin/env python3
"""Compile, verify, replay-check, and differentially test HE on Higher-Order Transform.

Uses `cetta --lang he --print-syntax atoms FILE` (no hand-written parser) to
translate HE `.metta` programs into `HEHO.module` `runProgram` queries, executes
them on Higher-Order Transform, independently replay-checks every derivation with
`read-judgment`, and compares per-query answers (as bags up to variable
alpha-renaming and unobserved space handles), printed output bytes, and early
stop-on-Error behavior against `cetta --lang he --run-observation`.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_petta_ho as ho

ROOT = ho.ROOT
HO_DIR = ho.HO_DIR
DEF_HE_DIR = ROOT / "tests/definitions/he"
OPEN_HE_DIR = ROOT / "tests/definitions/open/he"
GROWTH_HE_DIR = ROOT / "tests/definitions/growth/he"

HE_NAME_TO_BUILTIN = {
    "Empty": "nEmptySym",
    "Error": "nError",
    "NotReducible": "nNotReducible",
    "ErrorType": "nErrorType",
    "BadType": "nBadType",
    "BadArgType": "nBadArgType",
    "IncorrectNumberOfArguments": "nIncorrectNumArgs",
    "DivisionByZero": "nDivisionByZero",
    "Atom": "nAtom",
    "Symbol": "nSymbol",
    "Variable": "nVariable",
    "Expression": "nExpression",
    "Grounded": "nGrounded",
    "Number": "nNumber",
    "String": "nString",
    "Bool": "nBool",
    "SpaceType": "nSpaceType",
    "%Undefined%": "nUndefined",
    "=": "nEqDef",
    ":": "nColon",
    "->": "nArrow",
    "&self": "nSelf",
    "+": "nAdd",
    "-": "nSub",
    "*": "nMul",
    "/": "nDiv",
    "%": "nMod",
    "<": "nLt",
    "<=": "nLe",
    ">": "nGt",
    ">=": "nGe",
    "==": "nEq",
    "not": "nNot",
    "and": "nAnd",
    "or": "nOr",
    "if": "nIf",
    "let": "nLet",
    "let*": "nLetStar",
    "case": "nCase",
    "unify": "nUnify",
    "chain": "nChain",
    "superpose": "nSuperpose",
    "collapse": "nCollapse",
    "empty": "nEmpty",
    "quote": "nQuote",
    "unquote": "nUnquote",
    "match": "nMatch",
    "eval": "nEval",
    "evalc": "nEvalc",
    "cons-atom": "nConsAtom",
    "decons-atom": "nDeconsAtom",
    "car-atom": "nCarAtom",
    "cdr-atom": "nCdrAtom",
    "size-atom": "nSizeAtom",
    "get-metatype": "nGetMetatype",
    "get-type": "nGetType",
    "get-type-space": "nGetTypeSpace",
    "new-space": "nNewSpace",
    "add-atom": "nAddAtom",
    "remove-atom": "nRemoveAtom",
    "get-atoms": "nGetAtoms",
    "println!": "nPrintln",
    "assertEqual": "nAssertEqual",
    "assertEqualToResult": "nAssertEqualToResult",
    "first-from-pair": "nFirstFromPair",
}

HE_BUILTIN_SPELLING = {f'"{v}"': k for k, v in HE_NAME_TO_BUILTIN.items()}


def compile_he_ho(binary: Path, compiler_root: Path, work: Path):
    out = work / "HEHO.tcalc"
    rules, frames, dt_ms, prog_text = ho.compile_module(
        binary, HO_DIR / "HEHO.module", out, work, compiler_root=compiler_root
    )
    return rules, frames, dt_ms, out, prog_text


# ── Automatic `--print-syntax atoms` -> HEHO term translator ─────────────────

def unquote_str(tok: str) -> str:
    return json.loads(tok)


def is_sym(node) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and node[0] == "sym"


def is_var(node) -> bool:
    return isinstance(node, tuple) and len(node) == 3 and node[0] == "var"


def var_key(node):
    return (unquote_str(node[1]), int(node[2]))


def is_gnd(node) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and node[0] == "gnd"


def is_str(node) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and node[0] == "str"


def is_expr_list(node) -> bool:
    if not isinstance(node, tuple):
        return False
    if len(node) == 0:
        return True
    return node[0] not in ("sym", "var", "gnd", "str", "run")


def enc_he_name(name: str) -> str:
    if name in HE_NAME_TO_BUILTIN:
        return f'("{HE_NAME_TO_BUILTIN[name]}")'
    return ho.uname(name)


def enc_he_gnd(text: str) -> str:
    if text == "True":
        return '("val" ("vBool" ("tt")))'
    if text == "False":
        return '("val" ("vBool" ("ff")))'
    if re.fullmatch(r"-?[0-9]+", text):
        return ho.vint(int(text))
    return f'("val" ("vOpaque" {ho.enc_text(text)}))'


def collect_vars(node, out: list):
    if is_var(node):
        vk = var_key(node)
        if vk not in out:
            out.append(vk)
    elif is_expr_list(node):
        for ch in node:
            collect_vars(ch, out)


def tr_he_atom(node, env: dict) -> str:
    if is_sym(node):
        return f'("sym" {enc_he_name(unquote_str(node[1]))})'
    if is_var(node):
        return f'("var" {env[var_key(node)]})'
    if is_gnd(node):
        return enc_he_gnd(unquote_str(node[1]))
    if is_str(node):
        return ho.vstr(unquote_str(node[1]))
    if is_expr_list(node):
        return ho.expr([tr_he_atom(ch, env) for ch in node])
    raise ValueError(f"Unsupported HE syntax node: {node}")


def fresh_var_env(node) -> tuple[dict, list[str]]:
    vks: list = []
    collect_vars(node, vks)
    env: dict = {}
    hnames: list[str] = []
    for idx, vk in enumerate(vks, start=1):
        base = "".join(ch if ch.isalnum() else "_" for ch in vk[0]) or "v"
        if base[0].isdigit():
            base = "v" + base
        hn = f"v_{base}_{idx}"
        env[vk] = hn
        hnames.append(hn)
    return env, hnames


def translate_entry(node) -> str:
    env, hnames = fresh_var_env(node)
    ent = ho.item(tr_he_atom(node, env))
    for hn in reversed(hnames):
        ent = ho.item_bind(hn, ent)
    return ent


def translate_query(node) -> str:
    env, hnames = fresh_var_env(node)
    bd = ho.body(tr_he_atom(node, env))
    for hn in reversed(hnames):
        bd = ho.body_fresh(hn, bd)
    return bd


def parse_he_program(binary: Path, prog_path: Path):
    proc = subprocess.run(
        [str(binary), "--lang", "he", "--print-syntax", "atoms", str(prog_path)],
        capture_output=True, text=True, timeout=30, check=True,
    )
    forms = ho.parse_sexpr(proc.stdout)
    entries = []
    queries = []
    for form in forms:
        if isinstance(form, tuple) and len(form) == 2 and form[0] == "run":
            queries.append(translate_query(form[1]))
        else:
            entries.append(translate_entry(form))
    return entries, queries


def enc_he_store(entries, next_space: int = 1) -> str:
    return f'("store" {ho.entries_list(entries)} {ho.enc_z(next_space)} ("sNil"))'


def enc_bodies(bodies) -> str:
    res = '("bsNil")'
    for bd in reversed(bodies):
        res = f'("bsCons" {bd} {res})'
    return res


# ── Decoding HEHO answers & rendering printed bytes ──────────────────────────

def dec_he_name(node) -> str:
    if node[0] == '"uName"':
        return ho.dec_text(node[1])
    if node[0] in HE_BUILTIN_SPELLING:
        return HE_BUILTIN_SPELLING[node[0]]
    return node[0].strip('"')


def obs_tokens_of_answer(node, env=(), seen=None) -> tuple:
    if seen is None:
        seen = {}
    if node[0] == '"ansVal"':
        return obs_tokens_of_atom(node[1], env, seen)
    if node[0] == '"ansFresh"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return obs_tokens_of_answer(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return obs_tokens_of_answer(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown Answer: {node}")


def obs_tokens_of_atom(node, env, seen: dict) -> tuple:
    head = node[0]
    if head == '"sym"':
        return (("symbol", dec_he_name(node[1])),)
    if head == '"var"':
        arg = node[1]
        if isinstance(arg, tuple) and len(arg) == 2 and arg[0] == "bound":
            idx = int(arg[1])
            vname = env[idx] if idx < len(env) else f"b{idx}"
        else:
            vname = str(arg)
        if vname not in seen:
            seen[vname] = len(seen)
        return (("variable", seen[vname]),)
    if head == '"val"':
        inner = node[1]
        if inner[0] == '"vInt"':
            return (("integer", str(ho.dec_z(inner[1]))),)
        if inner[0] == '"vStr"':
            return (("string", ho.dec_text(inner[1])),)
        if inner[0] == '"vBool"':
            return (("boolean", inner[1][0] == '"tt"'),)
        if inner[0] == '"vSpace"':
            return (("hole", ""),)
        if inner[0] == '"vOpaque"':
            return (("opaque", ho.dec_text(inner[1])),)
        raise ValueError(f"Unknown Value in HEHO answer: {inner}")
    if head == '"expr"':
        items = []
        cur = node[1]
        while cur[0] == '"aCons"':
            items.append(cur[1])
            cur = cur[2]
        assert cur[0] == '"aNil"', cur
        toks = [("expression", len(items))]
        for it in items:
            toks.extend(obs_tokens_of_atom(it, env, seen))
        return tuple(toks)
    raise ValueError(f"Unknown Atom in HEHO answer: {node}")


def render_he_atom_for_print(node, env, seen: dict, top_level: bool = False) -> str:
    head = node[0]
    if head == '"sym"':
        return dec_he_name(node[1])
    if head == '"var"':
        arg = node[1]
        if isinstance(arg, tuple) and len(arg) == 2 and arg[0] == "bound":
            idx = int(arg[1])
            vname = env[idx] if idx < len(env) else f"b{idx}"
        else:
            vname = str(arg)
        if vname not in seen:
            seen[vname] = len(seen)
        return f"$v{seen[vname]}"
    if head == '"val"':
        inner = node[1]
        if inner[0] == '"vInt"':
            return str(ho.dec_z(inner[1]))
        if inner[0] == '"vStr"':
            text = ho.dec_text(inner[1])
            return text if top_level else json.dumps(text, ensure_ascii=False)
        if inner[0] == '"vBool"':
            return "True" if inner[1][0] == '"tt"' else "False"
        if inner[0] == '"vSpace"':
            return f"&space({ho.dec_z(inner[1])})"
        if inner[0] == '"vOpaque"':
            return ho.dec_text(inner[1])
        raise ValueError(f"Unexpected Value in HE print: {inner}")
    if head == '"expr"':
        items = []
        cur = node[1]
        while cur[0] == '"aCons"':
            items.append(render_he_atom_for_print(cur[1], env, seen, top_level=False))
            cur = cur[2]
        assert cur[0] == '"aNil"', cur
        return "(" + " ".join(items) + ")"
    raise ValueError(f"Unknown Atom in HE print: {node}")


def render_out_answer_bytes(node, env=(), seen=None) -> bytes:
    if seen is None:
        seen = {}
    if node[0] == '"ansVal"':
        return (render_he_atom_for_print(node[1], env, seen, top_level=True) + "\n").encode("utf-8")
    if node[0] == '"ansFresh"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return render_out_answer_bytes(lam[1], (v,) + env, seen)
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return render_out_answer_bytes(lam[1], (v,) + env, seen)
    raise ValueError(f"Unknown out Answer: {node}")


def dec_answers_raw(node) -> list:
    out = []
    cur = node
    while cur[0] == '"ansCons"':
        out.append(cur[1])
        cur = cur[2]
    assert cur[0] == '"ansNil"', cur
    return out


def dec_query_results(ans_line: str, der_line: str):
    out_args, nsteps = ho.shared_root_output(ans_line, der_line)
    assert len(out_args) == 1, out_args
    cur = out_args[0]
    results = []
    while cur[0] == '"qrCons"':
        qr = cur[1]
        if qr[0] == '"qOk"':
            ans_toks = [obs_tokens_of_answer(a) for a in dec_answers_raw(qr[1])]
            out_bytes = b"".join(render_out_answer_bytes(o) for o in dec_answers_raw(qr[2]))
            results.append(("ok", ans_toks, out_bytes, None))
        elif qr[0] == '"qOpen"':
            reason = qr[1][0].strip('"')
            out_bytes = b"".join(render_out_answer_bytes(o) for o in dec_answers_raw(qr[2]))
            results.append(("open", [], out_bytes, reason))
        else:
            raise ValueError(f"Unknown QueryResult: {qr}")
        cur = cur[2]
    assert cur[0] == '"qrNil"', cur
    return results, nsteps


# ── Engine observation & bag-up-to-alpha comparison ──────────────────────────

def normalize_engine_answer(raw_tokens) -> tuple:
    seen: dict = {}
    out = []
    for kind, val in raw_tokens:
        if kind == "symbol":
            out.append(("symbol", bytes.fromhex(val).decode("utf-8")))
        elif kind == "string":
            out.append(("string", bytes.fromhex(val).decode("utf-8")))
        elif kind == "integer":
            out.append(("integer", str(val)))
        elif kind == "big-integer":
            out.append(("integer", bytes.fromhex(val).decode("ascii")))
        elif kind == "boolean":
            out.append(("boolean", bool(val)))
        elif kind == "variable":
            if val not in seen:
                seen[val] = len(seen)
            out.append(("variable", seen[val]))
        elif kind in ("unobserved-grounded", "space"):
            out.append(("hole", ""))
        elif kind == "expression":
            out.append(("expression", int(val)))
        else:
            out.append((kind, val))
    return tuple(out)


def run_engine_observation(binary: Path, prog_path: Path, work: Path):
    obs_path = work / f"{prog_path.stem}.he.obs.ndjson"
    if obs_path.exists():
        obs_path.unlink()
    subprocess.run(
        [str(binary), "--lang", "he", "--run-observation", str(obs_path), str(prog_path)],
        capture_output=True, text=True, timeout=60,
    )
    queries = []
    cur_ans = []
    cur_out = bytearray()
    for line in obs_path.read_text().splitlines():
        if not line.strip():
            continue
        ev = json.loads(line)
        kind = ev.get("event")
        if kind == "begin":
            cur_ans = []
            cur_out = bytearray()
        elif kind == "answer":
            cur_ans.append(normalize_engine_answer(ev["value"]))
        elif kind == "effect":
            cur_out.extend(bytes.fromhex(ev["bytes"]))
        elif kind == "end":
            stop = int(ev["stop"])
            queries.append((stop == 0, cur_ans, bytes(cur_out), stop))
    return queries


def compare_runs(engine_qs, ho_qs):
    order_exact = True
    matched = 0
    for idx, ((e_ok, e_ans, e_out, e_stop), (h_kind, h_ans, h_out, h_reason)) in enumerate(
        zip(engine_qs, ho_qs), start=1
    ):
        if h_kind == "open":
            if e_out.startswith(h_out):
                return ("open", matched, f"q{idx} open({h_reason})")
            return ("differ", matched, f"q{idx} output-before-open engine={e_out!r} ho={h_out!r}")
        if not e_ok:
            return ("differ", matched, f"q{idx} status engine_stop={e_stop} ho=ok")
        if e_out != h_out:
            return ("differ", matched, f"q{idx} output engine={e_out!r} ho={h_out!r}")
        if Counter(e_ans) != Counter(h_ans):
            return ("differ", matched, f"q{idx} answers engine={e_ans} ho={h_ans}")
        if e_ans != h_ans:
            order_exact = False
        matched += 1
    if len(engine_qs) != len(ho_qs):
        return (
            "differ",
            matched,
            f"query_count engine={len(engine_qs)} ho={len(ho_qs)}",
        )
    return ("agree" if order_exact else "agree-up-to-order", matched, "")


def run_tcalc_he(binary: Path, program: str, queries: str, budget: int, timeout: int = 60):
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
            input=program + "\n" + queries + "\n",
            cwd=ROOT, text=True, capture_output=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return None, (time.perf_counter() - t0) * 1000
    dt_ms = (time.perf_counter() - t0) * 1000
    if proc.returncode != 0:
        raise RuntimeError(f"tcalc failed (rc={proc.returncode}): {proc.stderr[-400:]}")
    return proc.stdout.splitlines(), dt_ms


def run_one_file(binary: Path, he_prog: str, prog_path: Path, work: Path, budget: int, timeout: int = 60):
    engine_qs = run_engine_observation(binary, prog_path, work)
    entries, queries = parse_he_program(binary, prog_path)
    q = f"(derive runProgram {enc_he_store(entries)} {enc_bodies(queries)} (shared))"
    lines, dt_ms = run_tcalc_he(binary, he_prog, q, budget=budget, timeout=timeout)
    if lines is None:
        return {
            "file": prog_path.name,
            "status": "timeout",
            "matched": f"0/{len(engine_qs)}",
            "steps": 0,
            "ms": dt_ms,
            "replay_ms": None,
            "detail": f"timeout({timeout}s)",
        }
    q_lines = [l for l in lines if l.startswith("(queried ")]
    if q_lines != ["(queried runProgram answered)"]:
        status_tok = q_lines[0] if q_lines else "no-queried-line"
        return {
            "file": prog_path.name,
            "status": "budget-ceiling" if "incomplete" in status_tok else "error",
            "matched": f"0/{len(engine_qs)}",
            "steps": 0,
            "ms": dt_ms,
            "replay_ms": None,
            "detail": f"{status_tok} (budget={budget})",
        }
    ans_lines = [l for l in lines if l.startswith("(answer ")]
    der_lines = [l for l in lines if l.startswith("(derivation ")]
    assert len(ans_lines) == 1 and len(der_lines) == 1, (prog_path.name, len(ans_lines), len(der_lines))

    ho_qs, nsteps = dec_query_results(ans_lines[0], der_lines[0])
    verdict, matched, detail = compare_runs(engine_qs, ho_qs)

    replay_ms, _ = ho.replay_check(binary, he_prog, der_lines[0], budget=max(budget, 5000000))
    return {
        "file": prog_path.name,
        "status": verdict,
        "matched": f"{matched}/{len(engine_qs)}",
        "steps": nsteps,
        "ms": dt_ms,
        "replay_ms": replay_ms,
        "detail": detail,
        "derivation": der_lines[0],
    }


# ── Focused HEHO differential unit & edge-case suite ─────────────────────────

HE_UNIT_REGRESSIONS = [
    (
        "unit_signed_rem_div",
        """!(% 10 7)
!(% -10 7)
!(% 10 -7)
!(% -10 -7)
!(/ 10 2)
!(/ 7 2)
!(/ -7 2)
!(/ 7 -2)
!(/ -7 -2)
""",
    ),
    (
        "unit_div_zero_error",
        """!(/ 10 0)
!(+ 1 1)
""",
    ),
    (
        "unit_nominal_bindings_and_fresh",
        """(= (f 1) one)
(= (mk) (A $x))
!((f $x) $x)
!((f $x) (+ $x 1))
!((mk) (mk))
!(unify ($x 1) $x yes no)
!(unify ($x 1) (2 $y) ($x $y) no)
!((unify $x 1 ok no) $x)
!(let $x $y (let $y 5 $x))
!(let $x 5 (let $x 6 ok))
!(let $x 5 (let $x 5 ok))
""",
    ),
    (
        "unit_case_and_chain",
        """!(case (+ 1 1) ((1 a) (2 b) (Empty c)))
!(case (empty) ((1 a) (Empty c)))
!(case 3 ((1 a) (Empty c)))
!(case (superpose (1 2)) ((1 a) (2 b) (Empty c)))
!(case (superpose (1 3)) ((1 a) (Empty c)))
!(case (Error x y) (((Error $a $b) (caught $a $b)) ($z (other $z))))
!(chain (+ 1 2) $x (+ $x 10))
!(chain (superpose (1 2)) $x (+ $x 10))
!(chain (empty) $x (quote $x))
!(chain (empty) $x 42)
!(collapse (chain (empty) $x (got $x)))
""",
    ),
    (
        "unit_spaces_and_mutation",
        """!(let $s (new-space) (let () (add-atom $s (fact 42)) (match $s (fact $x) $x)))
!(let $s (new-space) (let () (add-atom $s (p 1)) (let () (add-atom $s (p 2)) (collapse (get-atoms $s)))))
!(let $s (new-space) (let () (add-atom $s (k 1)) (let () (add-atom $s (k 1)) (let () (remove-atom $s (k 1)) (collapse (match $s (k $x) $x))))))
!(let $s (new-space) (remove-atom $s (missing 1)))
!(add-atom &self (= (dyn 1) 100))
!(dyn 1)
!(add-atom &self (: dyn2 (-> Number Number)))
!(get-type dyn2)
!(remove-atom &self (= (dyn 1) 100))
!(dyn 1)
""",
    ),
    (
        "unit_atoms_reflection_eval_println",
        """(= (same_ $_ $_) yes)
(= (step_f $x) (+ $x 1))
(= (step_g $x) (step_f $x))
!(same_ 1 1)
!(same_ 1 2)
!(get-metatype &self)
!(get-metatype 1)
!(get-metatype "s")
!(get-metatype True)
!(get-metatype foo)
!(get-metatype $x)
!(get-metatype (a b))
!(get-type 1)
!(get-type "s")
!(get-type True)
!(get-type &self)
!(get-type foo)
!(get-type (Error a b))
!(get-type (+ 1 "a"))
!(cons-atom (+ 1 1) ((+ 2 2)))
!(decons-atom (1 2 3))
!(car-atom (1 2 3))
!(cdr-atom (1 2 3))
!(size-atom (1 2 3))
!(size-atom ())
!(eval (step_g 1))
!(eval (+ 1 2))
!(eval (quote (+ 1 2)))
!(unquote (quote (+ 1 2)))
!(let $s (new-space) (let () (add-atom $s (= (q 1) (+ 2 3))) (evalc (q 1) $s)))
!(let $s (new-space) (let () (add-atom $s (: zzz Bar)) (get-type-space $s zzz)))
!(println! "hello")
!(println! (a "hello"))
!(println! True)
!(assertEqual (+ 1 2) 3)
!(assertEqualToResult (superpose (1 2)) (2 1))
""",
    ),
    (
        "unit_var_head_sym_blocked",
        """(= (h 1) 10)
(= (h $x) (+ $x 1))
(: h (-> Number Number))
!($v 1)
!(eval ($v 1))
!(match &self (= (h $x) $y) ($x $y))
""",
    ),
    (
        "unit_var_head_wildcard_eq",
        """(= ((curried $x) $y) (+ $x $y))
(= ($f 1) 99)
!((curried 2) 3)
!($v 1)
!(eval ($v 1))
!(($v 1) 2)
!(eval (($v 1) 2))
!(foo 1)
""",
    ),
    (
        "unit_var_unif_eval_unquote_letstar",
        """!(eval (if $x 1 2))
!(eval (if True 1))
!(eval (if False 1))
!(eval (if $x 1))
!(unquote $x)
!(eval (unquote $x))
!((unquote $x) $x)
!(let* $x 1)
!((let* $x 1) $x)
!(first-from-pair $x)
!(eval (first-from-pair $x))
!((first-from-pair $x) $x)
""",
    ),
    (
        "unit_poly_badtype_deref",
        """(: my-id (-> $t $t))
(= (my-id $x) $x)
(: want-num (-> Atom Number))
(= (want-num $x) (my-id "s"))
!(want-num 1)
""",
    ),
    (
        "unit_malformed_case_and_arity",
        """(= (bad-sp 0) 99)
!(case 1 $x)
!(case 1 (a))
!(case 1 ((1)))
!(case 1 ((1 2 3)))
!(case 1 (a (1 ok)))
!(case 1 ((a) (1 ok)))
!(case 1 ((1 2 3) (1 ok)))
!(empty 1)
!(first-from-pair 1 2)
!(match (bad-sp 0) $x $x)
""",
    ),
    (
        "unit_eval_wrong_arity_unreduced",
        """!(eval (+ 1))
!(eval (get-atoms 1))
!(eval (collapse))
!(eval (new-space 1))
!(eval (== 1))
!(eval (superpose))
!(eval (car-atom))
!(eval (cdr-atom))
!(eval (size-atom))
!(eval (get-type))
!(eval (if True 1))
!(eval (let $x 1))
!(eval (unquote))
!(eval (empty 1))
!(eval (case 1))
!(eval (let* 1))
!(eval (assertEqual 1))
!(eval (assertEqualToResult 1))
!(eval (match 1 2))
!(eval (add-atom 1))
!(eval (remove-atom 1))
!(eval (get-type-space 1))
!(eval (first-from-pair 1 2))
""",
    ),
    ("unit_eval_arity_err_unify", "!(eval (unify a b c))\n"),
    ("unit_eval_arity_err_chain", "!(eval (chain a b))\n"),
    ("unit_eval_arity_err_println", "!(eval (println!))\n"),
    ("unit_eval_arity_err_not", "!(eval (not))\n"),
    ("unit_eval_arity_err_and", "!(eval (and True))\n"),
    ("unit_eval_arity_err_or", "!(eval (or True))\n"),
    ("unit_eval_arity_err_cons", "!(eval (cons-atom 1))\n"),
    ("unit_eval_arity_err_decons", "!(eval (decons-atom))\n"),
    ("unit_eval_arity_err_gm", "!(eval (get-metatype))\n"),
    ("unit_eval_arity_err_eval", "!(eval (eval))\n"),
    ("unit_eval_arity_err_evalc", "!(eval (evalc 1))\n"),
]

HE_TOTALITY_PROBES = [
    ("tot_letstar_sym", "!(let* (a) 1)\n", "error-same-call"),
    ("tot_letstar_one", "!(let* ((x)) 1)\n", "error-same-call"),
    ("tot_letstar_three", "!(let* ((x 1 2)) 1)\n", "error-same-call"),
    ("tot_ffp_int", "!(first-from-pair 1)\n", "error-exact"),
    ("tot_ffp_empty", "!(first-from-pair ())\n", "error-exact"),
    ("tot_ffp_one", "!(first-from-pair (1))\n", "error-exact"),
    ("tot_ffp_three", "!(first-from-pair (1 2 3))\n", "error-exact"),
    ("tot_eval_ffp", "!(eval (first-from-pair (1)))\n", "error-exact"),
    ("tot_evalc_var", "!(evalc 1 $s)\n", "error-same-call"),
    ("tot_eval_evalc", "!(eval (evalc a 1))\n", "error-same-call"),
    ("tot_eval_match", "!(eval (match 1 $x $x))\n", "error-same-call"),
    ("tot_eval_add", "!(eval (add-atom 1 a))\n", "error-same-call"),
    ("tot_eval_rem", "!(eval (remove-atom 1 a))\n", "error-same-call"),
    ("tot_eval_gts", "!(eval (get-type-space 1 a))\n", "error-same-call"),
    ("tot_aetr_int", "!(assertEqualToResult 1 2)\n", "open-failed-assert"),
    ("tot_aetr_var", "!(assertEqualToResult 1 $x)\n", "open-failed-assert"),
    ("tot_badsp_match", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(match (bad-sp 0) $x $x)\n", "error-any"),
    ("tot_badsp_add", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(add-atom (bad-sp 0) (a 1))\n", "error-any"),
    ("tot_badsp_rem", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(remove-atom (bad-sp 0) (a 1))\n", "error-any"),
    ("tot_badsp_ga", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(get-atoms (bad-sp 0))\n", "total-1"),
    ("tot_badsp_gts", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(get-type-space (bad-sp 0) a)\n", "error-any"),
    ("tot_badsp_evalc", "(: bad-sp (-> Number %Undefined%))\n(= (bad-sp 0) 99)\n!(evalc a (bad-sp 0))\n", "error-any"),
]


def split_error_call_tokens(toks: tuple):
    """If `toks` encodes `(Error <call> <reason>)`, return `<call>` tokens."""
    if len(toks) < 3 or toks[0] != ("expression", 3) or toks[1] != ("symbol", "Error"):
        return None
    pos = 2
    need = 1
    while need > 0 and pos < len(toks):
        kind, val = toks[pos]
        pos += 1
        need -= 1
        if kind == "expression":
            need += int(val)
    if need != 0:
        return None
    return toks[2:pos]


def run_totality_probe(binary: Path, he_prog: str, name: str, src: str, mode: str, work: Path, budget: int):
    prog_path = work / f"{name}.metta"
    prog_path.write_text(src)
    engine_qs = run_engine_observation(binary, prog_path, work)
    entries, queries = parse_he_program(binary, prog_path)
    q = f"(derive runProgram {enc_he_store(entries)} {enc_bodies(queries)} (shared))"
    lines, dt_ms = run_tcalc_he(binary, he_prog, q, budget=budget)
    if lines is None:
        return {"file": name, "status": "timeout", "matched": "0/1", "steps": 0, "ms": dt_ms, "replay_ms": None, "detail": "timeout"}
    q_lines = [l for l in lines if l.startswith("(queried ")]
    if q_lines != ["(queried runProgram answered)"]:
        return {"file": name, "status": "error", "matched": "0/1", "steps": 0, "ms": dt_ms, "replay_ms": None, "detail": q_lines[0] if q_lines else "no-queried-line"}
    ans_lines = [l for l in lines if l.startswith("(answer ")]
    der_lines = [l for l in lines if l.startswith("(derivation ")]
    ho_qs, nsteps = dec_query_results(ans_lines[0], der_lines[0])
    replay_ms, _ = ho.replay_check(binary, he_prog, der_lines[0], budget=max(budget, 5000000))

    assert len(engine_qs) == 1 and len(ho_qs) == 1, (name, len(engine_qs), len(ho_qs))
    _, e_ans, _, _ = engine_qs[0]
    h_kind, h_ans, _, h_reason = ho_qs[0]

    ok = False
    detail = ""
    if mode in ("error-same-call", "error-exact"):
        if h_kind == "ok" and len(h_ans) == 1 and len(e_ans) == 1:
            e_call = split_error_call_tokens(e_ans[0])
            h_call = split_error_call_tokens(h_ans[0])
            ok = e_call is not None and h_call is not None and e_call == h_call
            if not ok:
                detail = f"call mismatch engine={e_call} ho={h_call}"
            elif mode == "error-exact" and e_ans[0] != h_ans[0]:
                ok = False
                detail = f"diagnostic mismatch engine={e_ans[0]} ho={h_ans[0]}"
        else:
            detail = f"shape engine_n={len(e_ans)} ho=({h_kind}, n={len(h_ans)})"
    elif mode == "error-any":
        ok = h_kind == "ok" and len(h_ans) == 1 and split_error_call_tokens(h_ans[0]) is not None
        if not ok:
            detail = f"expected Error, got ({h_kind}, {h_ans})"
    elif mode == "open-failed-assert":
        ok = h_kind == "open" and h_reason == "openFailedAssert"
        if not ok:
            detail = f"expected open(openFailedAssert), got ({h_kind}, {h_reason})"
    elif mode == "total-1":
        ok = h_kind == "ok" and len(h_ans) == 1
        if not ok:
            detail = f"expected 1 answer, got ({h_kind}, n={len(h_ans)})"
    else:
        raise ValueError(f"Unknown totality probe mode: {mode}")

    return {
        "file": name,
        "status": "total-ok" if ok else "differ",
        "matched": "1/1" if ok else "0/1",
        "steps": nsteps,
        "ms": dt_ms,
        "replay_ms": replay_ms,
        "detail": detail,
    }


def print_row(row):
    replay_str = f"{row['replay_ms']:.1f}ms" if row["replay_ms"] is not None else "-"
    extra = f"  [{row['detail']}]" if row["detail"] else ""
    print(
        f"  {row['status']:<18} {row['file']:<38} q={row['matched']:<6} "
        f"steps={row['steps']:<7} run={row['ms']:7.1f}ms  replay={replay_str:<9}{extra}",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    parser.add_argument("--compiler-root", type=Path, default=ROOT, help="root containing lib/tcalc_gslt_transform.metta")
    parser.add_argument("--budget", type=int, default=200000000, help="tcalc budget per program")
    parser.add_argument("--growth-budget", type=int, default=2000000, help="tcalc budget for growth/he probes")
    parser.add_argument("--filter", type=str, default="", help="only run files containing substring")
    args = parser.parse_args()

    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler_root = args.compiler_root.resolve(strict=True)

    he_files = sorted(DEF_HE_DIR.glob("*.metta"))
    open_files = sorted(OPEN_HE_DIR.glob("*.metta"))
    growth_files = sorted(GROWTH_HE_DIR.glob("*.metta"))
    if args.filter:
        he_files = [f for f in he_files if args.filter in f.name]
        open_files = [f for f in open_files if args.filter in f.name]
        growth_files = [f for f in growth_files if args.filter in f.name]

    rules, frames, c_ms, tcalc_path, he_prog = compile_he_ho(binary, compiler_root, work)
    print(
        f"COMPILED HEHO.module: {rules} rules, {frames} frames, {len(he_prog)}B in {c_ms:.1f}ms",
        flush=True,
    )

    # Negative replay check on zRem(-10, 7) = -3
    zrem_q = f"(derive zRem {ho.enc_z(-10)} {ho.enc_z(7)} (shared))"
    zlines, _ = run_tcalc_he(binary, he_prog, zrem_q, budget=500000)
    zder = [l for l in zlines if l.startswith("(derivation ")][0]
    ho.replay_check(binary, he_prog, zder, budget=500000)
    ho.replay_must_reject(
        binary,
        he_prog,
        zder,
        f"(zRem {ho.enc_z(-10)} {ho.enc_z(7)} {ho.enc_zopt(4)})",
        budget=500000,
    )
    print("PASS forged-conclusion replay rejection: zRem(-10, 7) = zSome(4) rejected", flush=True)

    print(f"\n=== tests/definitions/he ({len(he_files)} files) ===", flush=True)
    he_rows = []
    for f in he_files:
        row = run_one_file(binary, he_prog, f, work, budget=args.budget)
        he_rows.append(row)
        print_row(row)

    print(f"\n=== tests/definitions/open/he ({len(open_files)} files) ===", flush=True)
    open_rows = []
    for f in open_files:
        row = run_one_file(binary, he_prog, f, work, budget=args.budget)
        open_rows.append(row)
        print_row(row)

    print(f"\n=== tests/definitions/growth/he ({len(growth_files)} files) ===", flush=True)
    growth_rows = []
    for f in growth_files:
        row = run_one_file(binary, he_prog, f, work, budget=args.growth_budget, timeout=30)
        growth_rows.append(row)
        print_row(row)

    unit_rows = []
    tot_rows = []
    if not args.filter:
        print(f"\n=== HEHO unit/differential regressions ({len(HE_UNIT_REGRESSIONS)} suites) ===", flush=True)
        for name, src in HE_UNIT_REGRESSIONS:
            upath = work / f"{name}.metta"
            upath.write_text(src)
            row = run_one_file(binary, he_prog, upath, work, budget=args.budget)
            unit_rows.append(row)
            print_row(row)

        print(f"\n=== HEHO totality & diagnostic-error probes ({len(HE_TOTALITY_PROBES)} probes) ===", flush=True)
        for name, src, mode in HE_TOTALITY_PROBES:
            row = run_totality_probe(binary, he_prog, name, src, mode, work, budget=args.budget)
            tot_rows.append(row)
            print_row(row)

    he_ok = sum(1 for r in he_rows if r["status"] in ("agree", "agree-up-to-order"))
    open_closed = [r["file"] for r in open_rows if r["status"] in ("agree", "agree-up-to-order")]
    open_still = [r["file"] for r in open_rows if r["status"] == "open"]
    unit_ok = sum(1 for r in unit_rows if r["status"] in ("agree", "agree-up-to-order"))
    tot_ok = sum(1 for r in tot_rows if r["status"] == "total-ok")

    print(f"\nSUMMARY tests/definitions/he:      {he_ok}/{len(he_rows)} agree")
    print(f"SUMMARY tests/definitions/open/he: {len(open_closed)}/{len(open_rows)} CLOSED ({', '.join(open_closed)}), {len(open_still)} open ({', '.join(open_still)})")
    print(f"SUMMARY tests/definitions/growth:  {', '.join(r['file'] + '=' + r['status'] for r in growth_rows)}")
    if unit_rows:
        print(f"SUMMARY HEHO unit regressions:     {unit_ok}/{len(unit_rows)} agree")
    if tot_rows:
        print(f"SUMMARY HEHO totality probes:      {tot_ok}/{len(tot_rows)} total-ok (0 refused)")

    required_closed = {
        "pair_function.metta",
        "variable_made_anew.metta",
        "space_changed.metta",
        "match_binds_the_argument.metta",
        "unification_of_one_variable.metta",
    }
    closed_ok = required_closed.issubset(set(open_closed)) if not args.filter else True
    return 0 if (he_ok == len(he_rows) and unit_ok == len(unit_rows) and tot_ok == len(tot_rows) and closed_ok) else 1


if __name__ == "__main__":
    sys.exit(main())
