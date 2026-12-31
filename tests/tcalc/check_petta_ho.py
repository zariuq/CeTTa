#!/usr/bin/env python3
"""Compile, verify, replay-check, and differentially test PeTTa on Higher-Order Transform.

Exercises:
  1. langdef/definitions/ho/BinArithText.module
  2. langdef/definitions/ho/HOClause.module
  3. langdef/definitions/ho/PeTTaHO.module

Every positive derivation is independently replay-checked with `read-judgment`,
and concrete PeTTaHO programs are differentially checked against `cetta --lang petta`.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
HO_DIR = ROOT / "langdef/definitions/ho"
COMPILER = ROOT / "lib/tcalc_gslt_transform.metta"


# ── Term encoders for BinArithText, HOClause, and PeTTaHO ────────────────────

def enc_digits(n: int) -> str:
    if n < 0:
        raise ValueError(f"Digits must be nonnegative: {n}")
    if n == 0:
        return '("Zero")'
    if n & 1:
        return f'("Odd" {enc_digits(n >> 1)})'
    return f'("Even" {enc_digits(n >> 1)})'


def enc_z(n: int) -> str:
    if n == 0:
        return '("zZero")'
    return f'("zPos" {enc_digits(n)})' if n > 0 else f'("zNeg" {enc_digits(-n)})'


def enc_zopt(n):
    return '("zNone")' if n is None else f'("zSome" {enc_z(n)})'


def enc_bool(b: bool) -> str:
    return '("tt")' if b else '("ff")'


def enc_byte(b: int) -> str:
    bits = " ".join('("On")' if (b >> i) & 1 else '("Off")' for i in range(7, -1, -1))
    return f'("byte" {bits})'


def enc_text(s: str) -> str:
    res = '("tNil")'
    for ch in reversed(s.encode("utf-8")):
        res = f'("tCons" {enc_byte(ch)} {res})'
    return res


def uname(s: str) -> str:
    return f'("uName" {enc_text(s)})'


def sym_builtin(ctor: str) -> str:
    return f'("sym" ("{ctor}"))'


def sym_user(s: str) -> str:
    return f'("sym" {uname(s)})'


def vint(n: int) -> str:
    return f'("val" ("vInt" {enc_z(n)}))'


def vstr(s: str) -> str:
    return f'("val" ("vStr" {enc_text(s)}))'


def atoms_list(items) -> str:
    res = '("aNil")'
    for x in reversed(items):
        res = f'("aCons" {x} {res})'
    return res


def expr(items) -> str:
    return f'("expr" {atoms_list(items)})'


def cons_cell(hd: str, tl: str) -> str:
    return f'("consCell" {hd} {tl})'


def body(atom: str) -> str:
    return f'("body" {atom})'


def body_fresh(var_name: str, inner: str) -> str:
    return f'("bodyFresh" ({var_name}. {inner}))'


def rule(pat: str, rhs: str) -> str:
    return f'("rule" {pat} {rhs})'


def bind(var_name: str, inner: str) -> str:
    return f'("bind" ({var_name}. {inner}))'


def c_done(atom: str) -> str:
    return f'("cDone" {atom})'


def c_goal(pat: str, rest: str) -> str:
    return f'("cGoal" {pat} {rest})'


def c_bind(var_name: str, inner: str) -> str:
    return f'("cBind" ({var_name}. {inner}))'


def clauses_list(items) -> str:
    res = '("cNil")'
    for x in reversed(items):
        res = f'("cCons" {x} {res})'
    return res


def defs_list(items) -> str:
    res = '("dNil")'
    for head, cl in reversed(items):
        res = f'("dCons" {head} {cl} {res})'
    return res


def entries_list(items) -> str:
    res = '("eNil")'
    for e in reversed(items):
        res = f'("eCons" {e} {res})'
    return res


def item(a: str) -> str:
    return f'("item" {a})'


def item_bind(var_name: str, inner: str) -> str:
    return f'("itemBind" ({var_name}. {inner}))'


def a_let(rhs: str, cl: str) -> str:
    return f'("aLet" {rhs} {cl})'


def a_let_star(bindings, final_body: str) -> str:
    """Build nested aLetStar from [(rhs, var_names, pat), ...]."""
    cur = f'("aLetStar" ("lsNil" {final_body}))'
    for rhs, var_names, pat in reversed(bindings):
        cl = rule(pat, body(cur))
        for vn in reversed(var_names):
            cl = bind(vn, cl)
        cur = f'("aLetStar" ("lsCons" {rhs} {cl}))'
    return cur


def a_case(scrut: str, branches) -> str:
    return f'("aCase" {scrut} {clauses_list(branches)})'


def a_match(space: str, cl: str) -> str:
    return f'("aMatch" {space} {cl})'


def a_conj_match(space: str, conj: str) -> str:
    return f'("aConjMatch" {space} {conj})'


def mk_world(self_entries=(), next_space=1) -> str:
    st = f'("store" {entries_list(self_entries)} {enc_z(next_space)} ("sNil") ("cellNil"))'
    return f'("world" {st} ("ansNil"))'


def type_mask(flags) -> str:
    res = '("tmNil")'
    for f in reversed(flags):
        res = f'("tmCons" {enc_bool(f)} {res})'
    return res


def type_sigs_list(items) -> str:
    res = '("tsNil")'
    for head, mask in reversed(items):
        res = f'("tsCons" {head} {mask} {res})'
    return res


def mk_prog(defs=(), sigs=()) -> str:
    return f'("prog" {defs_list(defs)} {type_sigs_list(sigs)})'


# ── S-expression parser & printer for extracting PeTTaHO answers ─────────────

TOKEN_RE = re.compile(r';[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^\s();"]+')


def parse_sexpr(text: str):
    stack = [[]]
    for m in TOKEN_RE.finditer(text):
        tok = m.group(0)
        if tok.startswith(";"):
            continue
        if tok == "(":
            stack.append([])
        elif tok == ")":
            node = tuple(stack.pop())
            stack[-1].append(node)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise ValueError(f"Unclosed S-expression in {text[:120]}")
    return stack[0]


def dec_digits(node) -> int:
    head = node[0]
    if head == '"Zero"':
        return 0
    if head == '"Even"':
        return 2 * dec_digits(node[1])
    if head == '"Odd"':
        return 2 * dec_digits(node[1]) + 1
    raise ValueError(f"Not Digits: {node}")


def dec_z(node) -> int:
    head = node[0]
    if head == '"zZero"':
        return 0
    if head == '"zPos"':
        return dec_digits(node[1])
    if head == '"zNeg"':
        return -dec_digits(node[1])
    raise ValueError(f"Not Z: {node}")


def dec_byte(node) -> int:
    assert node[0] == '"byte"' and len(node) == 9
    val = 0
    for bit in node[1:]:
        val = (val << 1) | (1 if bit[0] == '"On"' else 0)
    return val


def dec_text(node) -> str:
    out = bytearray()
    cur = node
    while cur[0] == '"tCons"':
        out.append(dec_byte(cur[1]))
        cur = cur[2]
    assert cur[0] == '"tNil"'
    return out.decode("utf-8")


BUILTIN_SPELLING = {
    '"nTrue"': "true",
    '"nFalse"': "false",
    '"nSelf"': "&self",
    '"nEmptySym"': "Empty",
    '"nSym"': "Symbol",
    '"nVar"': "Variable",
    '"nExpr"': "Expression",
    '"nGrounded"': "Grounded",
    '"nLet"': "let",
    '"nLetStar"': "let*",
    '"nCase"': "case",
    '"nMatch"': "match",
    '"nIf"': "if",
    '"nProgn"': "progn",
    '"nProg1"': "prog1",
    '"nSuperpose"': "superpose",
    '"nCollapse"': "collapse",
    '"nUnique"': "unique",
    '"nEmpty"': "empty",
    '"nQuote"': "quote",
    '"nEval"': "eval",
    '"nTest"': "test",
    '"nPrintln"': "println!",
    '"nCons"': "cons",
    '"nEq"': "==",
    '"nNeq"': "!=",
    '"nNot"': "not",
    '"nAnd"': "and",
    '"nOr"': "or",
    '"nAdd"': "+",
    '"nSub"': "-",
    '"nMul"': "*",
    '"nMod"': "%",
    '"nDiv"': "/",
    '"nLt"': "<",
    '"nLe"': "<=",
    '"nGt"': ">",
    '"nGe"': ">=",
    '"nIntAnd"': "int:and",
    '"nIntOr"': "int:or",
    '"nIntXor"': "int:xor",
    '"nIntShl"': "int:shift-left",
    '"nIntShr"': "int:shift-right",
    '"nIntBitLen"': "int:bit-length",
    '"nStrConcat"': "str:concat",
    '"nConsAtom"': "cons-atom",
    '"nDeconsAtom"': "decons-atom",
    '"nCarAtom"': "car-atom",
    '"nCdrAtom"': "cdr-atom",
    '"nSizeAtom"': "size-atom",
    '"nIndexAtom"': "index-atom",
    '"nReverse"': "reverse",
    '"nIsMember"': "is-member",
    '"nUniqueAtom"': "unique-atom",
    '"nUnionAtom"': "union-atom",
    '"nSortAtom"': "sort-atom",
    '"nMsort"': "msort",
    '"nGetMetatype"': "get-metatype",
    '"nNewSpace"': "new-space",
    '"nAddAtom"': "add-atom",
    '"nRemoveAtom"': "remove-atom",
    '"nGetAtoms"': "get-atoms",
    '"nGetState"': "get-state",
    '"nChangeState"': "change-state!",
}


def dec_name(node) -> str:
    if node[0] == '"uName"':
        return dec_text(node[1])
    if node[0] in BUILTIN_SPELLING:
        return BUILTIN_SPELLING[node[0]]
    return node[0].strip('"')


def dec_answer(node, env=()):
    if node[0] == '"ansVal"':
        return ("val", dec_atom(node[1], env))
    if node[0] == '"ansFresh"':
        lam = node[1]
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0] == "lam":
            v = f"v{len(env)}"
            return ("fresh", v, dec_answer(lam[1], (v,) + env))
        if isinstance(lam, tuple) and len(lam) == 2 and lam[0].endswith("."):
            v = lam[0][:-1]
            return ("fresh", v, dec_answer(lam[1], (v,) + env))
        return ("fresh", "_", dec_answer(lam, ("_",) + env))
    raise ValueError(f"Unknown Answer: {node}")


def dec_atom(node, env=()) -> str:
    head = node[0]
    if head == '"sym"':
        return dec_name(node[1])
    if head == '"var"':
        arg = node[1]
        if isinstance(arg, tuple) and len(arg) == 2 and arg[0] == "bound":
            idx = int(arg[1])
            return f"${env[idx] if idx < len(env) else 'b' + str(idx)}"
        return f"${arg}"
    if head == '"val"':
        inner = node[1]
        if inner[0] == '"vInt"':
            return str(dec_z(inner[1]))
        if inner[0] == '"vStr"':
            return json.dumps(dec_text(inner[1]))
        if inner[0] == '"vSpace"':
            return f"&space({dec_z(inner[1])})"
        raise ValueError(f"Unknown Value: {inner}")
    if head == '"expr"':
        items = []
        cur = node[1]
        while cur[0] == '"aCons"':
            items.append(dec_atom(cur[1], env))
            cur = cur[2]
        assert cur[0] == '"aNil"'
        return "(" + " ".join(items) + ")"
    if head == '"consCell"':
        return f"(cons {dec_atom(node[1], env)} {dec_atom(node[2], env)})"
    if head == '"aPartial"':
        items = []
        cur = node[2]
        while cur[0] == '"aCons"':
            items.append(dec_atom(cur[1], env))
            cur = cur[2]
        assert cur[0] == '"aNil"'
        return f"(partial {dec_name(node[1])} ({' '.join(items)}))"
    raise ValueError(f"Unknown Atom: {node}")


def dec_answers(node, env=()):
    out = []
    cur = node
    while cur[0] == '"ansCons"':
        out.append(dec_answer(cur[1], env))
        cur = cur[2]
    assert cur[0] == '"ansNil"'
    return out


def expand_shared_term(terms, idx: int, cache: dict):
    """Expand 1-based entry `idx` from a shared `(terms ...)` table into an S-expr tuple."""
    if idx in cache:
        return cache[idx]
    entry = terms[idx - 1]
    if isinstance(entry, str):
        val = entry
    elif entry[0] == "app":
        head = entry[1]
        args = tuple(expand_shared_term(terms, int(a), cache) for a in entry[2:])
        if head == '"@tuple"':
            val = args
        else:
            val = (head, *args)
    elif entry[0] == "lam":
        val = ("lam", expand_shared_term(terms, int(entry[1]), cache))
    else:
        val = entry
    cache[idx] = val
    return val


def render_sexpr(node) -> str:
    if isinstance(node, str):
        return node
    return "(" + " ".join(render_sexpr(x) for x in node) + ")"


def shared_root_output(ans_line: str, der_line: str):
    """Extract `(output_args_tuple, proof_steps_count)` from `(answer J (root R))` + `(derivation (terms ...) ...)`."""
    [ans] = parse_sexpr(ans_line)
    assert ans[0] == "answer" and ans[2][0] == "root", ans
    root = int(ans[2][1])
    [der] = parse_sexpr(der_line)
    assert der[0] == "derivation" and der[1][0] == "terms", der[:2]
    terms = der[1][1:]
    steps = der[2:]
    root_node = steps[root - 1]
    assert root_node[0] == "inference" and root_node[1][0] == "sequent", root_node[:2]
    out_idx = int(root_node[1][3])
    expanded = expand_shared_term(terms, out_idx, {})
    assert expanded[0] == '"arguments"', expanded
    return expanded[1:], len(steps)


def dec_shared_outcome(ans_line: str, der_line: str):
    out_args, nsteps = shared_root_output(ans_line, der_line)
    assert len(out_args) == 1, out_args
    outcome = out_args[0]
    if outcome[0] == '"complete"':
        world = outcome[1]
        out_log = dec_answers(world[2])
        answers = dec_answers(outcome[2])
        return ("complete", answers, out_log, nsteps)
    if outcome[0] == '"fault"':
        reason = outcome[1]
        return ("fault", reason[0].strip('"'), nsteps)
    raise ValueError(f"Unexpected outcome: {outcome}")


# ── Process helpers (strictly 1 cetta engine at a time) ──────────────────────

def compile_module(binary: Path, source: Path, out: Path, work: Path, compiler_root: Path = ROOT):
    compiler = compiler_root / "lib/tcalc_gslt_transform.metta"
    driver = work / f"compile_{source.stem}.metta"
    driver.write_text(
        f'!(import! &self {json.dumps(str(compiler))})\n'
        f'!(case (gslt:compile-inferences {json.dumps(str(source))} "" LNil)\n'
        f'  (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(out))} $t) (compiled $r $f)))\n'
        f'   ($e $e)))\n'
    )
    t0 = time.perf_counter()
    # The HE adapter translates the compiler invocation only. A binary
    # staged beside a different set of libraries must be the actual
    # interpreter. Keep the adapter and the reference at their own paths.
    native = Path(petta_reference(binary)).resolve(strict=True)
    root = next((p for p in (native.parent, native.parent.parent) if (p / "lib").is_dir()), None)
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        command, env = binary, None
        if root != compiler_root.resolve():
            stage = Path(temporary)
            staged = stage / "cetta"
            try:
                os.link(native, staged)
            except OSError:
                shutil.copy2(native, staged)
            for name in ("lib", "langdef"):
                if (compiler_root / name).is_dir():
                    (stage / name).symlink_to((compiler_root / name).resolve())
            if native == binary.resolve():
                command = staged
            else:
                env = dict(os.environ, CETTA_ENGINE=str(staged))
        proc = subprocess.run(
            [str(command), "--lang", "petta", str(driver)],
            cwd=compiler_root, env=env, text=True, capture_output=True, check=True,
        )
    dt_ms = (time.perf_counter() - t0) * 1000
    lines = proc.stdout.strip().splitlines()
    if len(lines) != 2 or lines[0] != "true" or not lines[1].startswith("(compiled "):
        raise RuntimeError(f"Failed compiling {source.name}: {lines} {proc.stderr}")
    m = re.fullmatch(r"\(compiled (\d+) (\d+)\)", lines[1])
    assert m, lines[1]
    return int(m.group(1)), int(m.group(2)), dt_ms, out.read_text()


def run_tcalc(binary: Path, program: str, queries: str, budget: int = 500000):
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        input=program + "\n" + queries + "\n",
        cwd=ROOT, text=True, capture_output=True, timeout=60,
    )
    dt_ms = (time.perf_counter() - t0) * 1000
    if proc.returncode != 0:
        raise RuntimeError(f"tcalc failed (rc={proc.returncode}): {proc.stderr[-400:]}")
    return proc.stdout.splitlines(), dt_ms


def split_query_groups(lines):
    groups, cur = [], []
    for line in lines:
        cur.append(line)
        if line.startswith("(queried "):
            groups.append(cur)
            cur = []
    return groups


def replay_check(binary: Path, program: str, derivation: str, budget: int = 500000):
    lines, dt_ms = run_tcalc(binary, program, f"(read-judgment {derivation})", budget=budget)
    checked = [l for l in lines if l.startswith("(judgment-proof checked ")]
    if len(checked) != 1:
        raise AssertionError(f"Replay failed: {lines[:3]}")
    return dt_ms, len(derivation)


def replay_must_reject(binary: Path, program: str, derivation: str, wrong_conclusion: str, budget: int = 500000):
    lines, _ = run_tcalc(
        binary, program, f"(read-judgment {derivation} (conclusion {wrong_conclusion}))", budget=budget
    )
    rejected = [l for l in lines if l.startswith("(judgment-proof invalid")]
    if len(rejected) != 1:
        raise AssertionError(f"Expected forged conclusion to be rejected, got: {lines[:3]}")


def petta_reference(binary: Path) -> str:
    """Keep the PeTTa oracle fixed while the compiler runs in either dialect."""
    if binary.resolve() == Path(__file__).resolve().with_name("he_engine.py"):
        return os.environ["CETTA_ENGINE"]
    return str(binary)


def run_cetta_petta(binary: Path, setup_forms, query_expr: str, imports=()):
    """Run a concrete program on CeTTa --lang petta for differential verification."""
    cmd = [petta_reference(binary), "--quiet", "--lang", "petta"]
    for mod in imports:
        cmd.extend(["-e", f"!(import! &self {mod})"])
    for form in setup_forms:
        cmd.extend(["-e", form])
    cmd.extend(["-e", f"!(collapse {query_expr})"])
    proc = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=30, check=True)
    lines = proc.stdout.strip().splitlines()
    # Strip `true` lines printed by imports
    lines = lines[len(imports):]
    if len(lines) != 1:
        raise AssertionError(f"Unexpected CeTTa petta output for {query_expr}: {lines}")
    return lines[0]


# ── Suite 1: BinArithText.module ─────────────────────────────────────────────

def test_bin_arith_text(binary: Path, arith_prog: str):
    cases = [
        ("0 + 0 = 0", f"(derive zAdd {enc_z(0)} {enc_z(0)} (shared))", enc_z(0)),
        ("17 + 25 = 42", f"(derive zAdd {enc_z(17)} {enc_z(25)} (shared))", enc_z(42)),
        ("(-17) + 17 = 0", f"(derive zAdd {enc_z(-17)} {enc_z(17)} (shared))", enc_z(0)),
        ("(-10) + 3 = -7", f"(derive zAdd {enc_z(-10)} {enc_z(3)} (shared))", enc_z(-7)),
        ("100 - 37 = 63", f"(derive zSub {enc_z(100)} {enc_z(37)} (shared))", enc_z(63)),
        ("37 - 100 = -63", f"(derive zSub {enc_z(37)} {enc_z(100)} (shared))", enc_z(-63)),
        ("13 * 19 = 247", f"(derive zMul {enc_z(13)} {enc_z(19)} (shared))", enc_z(247)),
        ("(-13) * 19 = -247", f"(derive zMul {enc_z(-13)} {enc_z(19)} (shared))", enc_z(-247)),
        ("100 % 7 = 2", f"(derive zMod {enc_z(100)} {enc_z(7)} (shared))", enc_zopt(2)),
        ("-10 % 7 = 4", f"(derive zMod {enc_z(-10)} {enc_z(7)} (shared))", enc_zopt(4)),
        ("10 % -7 = -4", f"(derive zMod {enc_z(10)} {enc_z(-7)} (shared))", enc_zopt(-4)),
        ("-10 % -7 = -3", f"(derive zMod {enc_z(-10)} {enc_z(-7)} (shared))", enc_zopt(-3)),
        ("10 % 0 = zNone", f"(derive zMod {enc_z(10)} {enc_z(0)} (shared))", enc_zopt(None)),
        ("42 / 7 = zSome(6)", f"(derive zExactDiv {enc_z(42)} {enc_z(7)} (shared))", enc_zopt(6)),
        ("43 / 7 = zNone", f"(derive zExactDiv {enc_z(43)} {enc_z(7)} (shared))", enc_zopt(None)),
        ("-42 / 7 = zSome(-6)", f"(derive zExactDiv {enc_z(-42)} {enc_z(7)} (shared))", enc_zopt(-6)),
        ("10 / 0 = zNone", f"(derive zExactDiv {enc_z(10)} {enc_z(0)} (shared))", enc_zopt(None)),
        ("-5 < 3 = tt", f"(derive zLess {enc_z(-5)} {enc_z(3)} (shared))", enc_bool(True)),
        ("3 < -5 = ff", f"(derive zLess {enc_z(3)} {enc_z(-5)} (shared))", enc_bool(False)),
        ("zAnd(12, 10) = 8", f"(derive zAnd {enc_z(12)} {enc_z(10)} (shared))", enc_z(8)),
        ("zAnd(-1, 3) = 3", f"(derive zAnd {enc_z(-1)} {enc_z(3)} (shared))", enc_z(3)),
        ("zAnd(-5, -3) = -7", f"(derive zAnd {enc_z(-5)} {enc_z(-3)} (shared))", enc_z(-7)),
        ("zAnd(-5, 3) = 3", f"(derive zAnd {enc_z(-5)} {enc_z(3)} (shared))", enc_z(3)),
        ("zAnd(5, -3) = 5", f"(derive zAnd {enc_z(5)} {enc_z(-3)} (shared))", enc_z(5)),
        ("zAnd(-5, 0) = 0", f"(derive zAnd {enc_z(-5)} {enc_z(0)} (shared))", enc_z(0)),
        ("zAnd(0, -5) = 0", f"(derive zAnd {enc_z(0)} {enc_z(-5)} (shared))", enc_z(0)),
        ("zOr(12, 10) = 14", f"(derive zOr {enc_z(12)} {enc_z(10)} (shared))", enc_z(14)),
        ("zOr(-2, 1) = -1", f"(derive zOr {enc_z(-2)} {enc_z(1)} (shared))", enc_z(-1)),
        ("zOr(-5, -3) = -1", f"(derive zOr {enc_z(-5)} {enc_z(-3)} (shared))", enc_z(-1)),
        ("zOr(-5, 3) = -5", f"(derive zOr {enc_z(-5)} {enc_z(3)} (shared))", enc_z(-5)),
        ("zOr(5, -3) = -3", f"(derive zOr {enc_z(5)} {enc_z(-3)} (shared))", enc_z(-3)),
        ("zOr(-5, 0) = -5", f"(derive zOr {enc_z(-5)} {enc_z(0)} (shared))", enc_z(-5)),
        ("zOr(0, -5) = -5", f"(derive zOr {enc_z(0)} {enc_z(-5)} (shared))", enc_z(-5)),
        ("zXor(12, 10) = 6", f"(derive zXor {enc_z(12)} {enc_z(10)} (shared))", enc_z(6)),
        ("zXor(-1, 3) = -4", f"(derive zXor {enc_z(-1)} {enc_z(3)} (shared))", enc_z(-4)),
        ("zXor(-5, -3) = 6", f"(derive zXor {enc_z(-5)} {enc_z(-3)} (shared))", enc_z(6)),
        ("zXor(-5, 3) = -8", f"(derive zXor {enc_z(-5)} {enc_z(3)} (shared))", enc_z(-8)),
        ("zXor(5, -3) = -8", f"(derive zXor {enc_z(5)} {enc_z(-3)} (shared))", enc_z(-8)),
        ("zXor(-5, 0) = -5", f"(derive zXor {enc_z(-5)} {enc_z(0)} (shared))", enc_z(-5)),
        ("zXor(0, -5) = -5", f"(derive zXor {enc_z(0)} {enc_z(-5)} (shared))", enc_z(-5)),
        ("zShiftL(3, 4) = 48", f"(derive zShiftL {enc_z(3)} {enc_z(4)} (shared))", enc_zopt(48)),
        ("zShiftL(-3, 4) = -48", f"(derive zShiftL {enc_z(-3)} {enc_z(4)} (shared))", enc_zopt(-48)),
        ("zShiftL(3, -1) = zNone", f"(derive zShiftL {enc_z(3)} {enc_z(-1)} (shared))", enc_zopt(None)),
        ("zShiftR(48, 4) = 3", f"(derive zShiftR {enc_z(48)} {enc_z(4)} (shared))", enc_zopt(3)),
        ("zShiftR(-8, 1) = -4", f"(derive zShiftR {enc_z(-8)} {enc_z(1)} (shared))", enc_zopt(-4)),
        ("zShiftR(-1, 5) = -1", f"(derive zShiftR {enc_z(-1)} {enc_z(5)} (shared))", enc_zopt(-1)),
        ("zShiftR(-5, 1) = -3", f"(derive zShiftR {enc_z(-5)} {enc_z(1)} (shared))", enc_zopt(-3)),
        ("zShiftR(-5, 0) = -5", f"(derive zShiftR {enc_z(-5)} {enc_z(0)} (shared))", enc_zopt(-5)),
        ("zShiftR(48, -1) = zNone", f"(derive zShiftR {enc_z(48)} {enc_z(-1)} (shared))", enc_zopt(None)),
        ("zBitLen(0) = 0", f"(derive zBitLen {enc_z(0)} (shared))", enc_z(0)),
        ("zBitLen(42) = 6", f"(derive zBitLen {enc_z(42)} (shared))", enc_z(6)),
        ("zBitLen(-1) = 1", f"(derive zBitLen {enc_z(-1)} (shared))", enc_z(1)),
        ("zBitLen(-2) = 2", f"(derive zBitLen {enc_z(-2)} (shared))", enc_z(2)),
        ("zBitLen(-3) = 2", f"(derive zBitLen {enc_z(-3)} (shared))", enc_z(2)),
        ("zBitLen(-4) = 3", f"(derive zBitLen {enc_z(-4)} (shared))", enc_z(3)),
        ("zBitLen(-5) = 3", f"(derive zBitLen {enc_z(-5)} (shared))", enc_z(3)),
        ("zBitLen(-7) = 3", f"(derive zBitLen {enc_z(-7)} (shared))", enc_z(3)),
        ("zBitLen(-8) = 4", f"(derive zBitLen {enc_z(-8)} (shared))", enc_z(4)),
        ("zBitLen(-9) = 4", f"(derive zBitLen {enc_z(-9)} (shared))", enc_z(4)),
        ("textAppend", f'(derive textAppend {enc_text("hello ")} {enc_text("world")} (shared))', enc_text("hello world")),
        ("textLen", f'(derive textLen {enc_text("hello world")} (shared))', enc_z(11)),
    ]
    extra_pos_neg = [
        ("textDifferent(a,b) proved", f'(derive textDifferent {enc_text("a")} {enc_text("b")} (shared))', "answered"),
        ("textDifferent(a,a) refused", f'(derive textDifferent {enc_text("a")} {enc_text("a")} (shared))', "refused"),
        ("zDifferent(1,2) proved", f"(derive zDifferent {enc_z(1)} {enc_z(2)} (shared))", "answered"),
        ("zDifferent(1,1) refused", f"(derive zDifferent {enc_z(1)} {enc_z(1)} (shared))", "refused"),
    ]
    all_q = "\n".join([q for _, q, _ in cases] + [q for _, q, _ in extra_pos_neg])
    lines, dt_ms = run_tcalc(binary, arith_prog, all_q)
    groups = split_query_groups(lines)
    assert len(groups) == len(cases) + len(extra_pos_neg), (len(groups), len(cases) + len(extra_pos_neg))

    replays = []
    for (name, _, want), g in zip(cases, groups[:len(cases)]):
        ans = [l for l in g if l.startswith("(answer ")]
        der = [l for l in g if l.startswith("(derivation ")]
        assert len(ans) == 1 and len(der) == 1, (name, g)
        out_args, nsteps = shared_root_output(ans[0], der[0])
        got = render_sexpr(out_args[0])
        assert got == want, (name, want, got)
        replays.append((name, der[0], nsteps))

    for (name, _, status), g in zip(extra_pos_neg, groups[len(cases):]):
        assert g[-1].endswith(f" {status})"), (name, status, g)
        if status == "answered":
            ans = [l for l in g if l.startswith("(answer ")]
            der = [l for l in g if l.startswith("(derivation ")]
            assert len(ans) == 1 and len(der) == 1, (name, g)
            _, nsteps = shared_root_output(ans[0], der[0])
            replays.append((name, der[0], nsteps))

    replay_ms = 0.0
    total_steps = 0
    max_proof = 0
    for name, der, steps in replays:
        rms, plen = replay_check(binary, arith_prog, der)
        replay_ms += rms
        total_steps += steps
        max_proof = max(max_proof, plen)
    # Negative replay check: forged conclusion must be rejected
    replay_must_reject(
        binary, arith_prog, replays[1][1],
        f"(zAdd {enc_z(17)} {enc_z(25)} {enc_z(43)})",
    )
    print(
        f"PASS BinArithText: {len(cases)+len(extra_pos_neg)} checks ({dt_ms:.1f}ms, steps={total_steps}), "
        f"{len(replays)} shared replays + 1 forged-replay refusal ({replay_ms:.1f}ms, max_proof={max_proof}B)"
    )


# ── Suite 2: HOClause.module ─────────────────────────────────────────────────

def test_ho_clause(binary: Path, ho_prog: str):
    names = (
        '(result-sort "edge" "Name")\n(result-sort "a" "Name")\n(result-sort "b" "Name")\n'
        '(result-sort "c" "Name")\n(result-sort "pair" "Name")\n(result-sort "f" "Name")\n'
        '(result-sort "g" "Name")\n'
        '(result-sort "v1" "Var")\n(result-sort "v2" "Var")\n(result-sort "v3" "Var")\n'
    )
    prog = ho_prog + names
    s = lambda n: f'("sym" ("{n}"))'
    v = lambda n: f'("var" ("{n}"))'
    bnil = '("bNil")'

    cases = [
        ("closeFresh drop unused", f'(derive closeFresh (y. ("ansVal" {s("a")})) (shared))', f'("ansVal" {s("a")})', "answered"),
        ("closeFresh keep used", '(derive closeFresh (y. ("ansVal" ("var" y))) (shared))', '("ansFresh" (lam ("ansVal" ("var" (bound 0)))))', "answered"),
        ("unify two-way nonlinear hit",
         f'(derive unify {expr([s("pair"), v("v1"), v("v1")])} {expr([s("pair"), v("v2"), s("b")])} {bnil} (shared))',
         f'("mbSome" ("bCons" ("v2") {s("b")} ("bCons" ("v1") {v("v2")} ("bNil"))))', "answered"),
        ("unify nonlinear miss",
         f'(derive unify {expr([s("pair"), v("v1"), v("v1")])} {expr([s("pair"), s("a"), s("b")])} {bnil} (shared))',
         '("mbNone")', "answered"),
        ("unify direct occurs check rejects v1 = (f v1)",
         f'(derive unify {v("v1")} {expr([s("f"), v("v1")])} {bnil} (shared))',
         '("mbNone")', "answered"),
        ("unify mutual occurs check rejects (v1 v2) = ((f v2) (g v1))",
         f'(derive unify {expr([v("v1"), v("v2")])} {expr([expr([s("f"), v("v2")]), expr([s("g"), v("v1")])])} {bnil} (shared))',
         '("mbNone")', "answered"),
        ("unify consCell against non-empty expr",
         f'(derive unify {cons_cell(v("v1"), v("v2"))} {expr([s("a"), s("b")])} {bnil} (shared))',
         f'("mbSome" ("bCons" ("v2") {expr([s("b")])} ("bCons" ("v1") {s("a")} ("bNil"))))', "answered"),
        ("unify consCell against empty expr fails",
         f'(derive unify {cons_cell(v("v1"), v("v2"))} {expr([])} {bnil} (shared))',
         '("mbNone")', "answered"),
        ("derefAtom collapses consCell when tail becomes expr",
         f'(derive derefAtom ("bCons" ("v2") {expr([s("b")])} ("bCons" ("v1") {s("a")} ("bNil"))) {cons_cell(v("v1"), v("v2"))} (shared))',
         f'{expr([s("a"), s("b")])}', "answered"),
        ("derefAtom keeps consCell when tail is non-expr",
         f'(derive derefAtom ("bCons" ("v2") {s("c")} ("bCons" ("v1") {s("a")} ("bNil"))) {cons_cell(v("v1"), v("v2"))} (shared))',
         f'{cons_cell(s("a"), s("c"))}', "answered"),
        ("different positive", f'(derive different {s("a")} {s("b")} (shared))', None, "answered"),
        ("different negative", f'(derive different {s("a")} {s("a")} (shared))', None, "refused"),
        ("distinct positive", '(derive distinct ("a") ("b") (shared))', None, "answered"),
        ("distinct negative", '(derive distinct ("a") ("a") (shared))', None, "refused"),
    ]
    lines, dt_ms = run_tcalc(binary, prog, "\n".join(q for _, q, _, _ in cases))
    groups = split_query_groups(lines)
    assert len(groups) == len(cases)

    replays = []
    for (name, _, want, status), g in zip(cases, groups):
        assert g[-1].endswith(f" {status})"), (name, status, g)
        if status == "answered":
            ans = [l for l in g if l.startswith("(answer ")]
            der = [l for l in g if l.startswith("(derivation ")]
            assert len(ans) == 1 and len(der) == 1, (name, g)
            out_args, nsteps = shared_root_output(ans[0], der[0])
            if want is not None:
                got = render_sexpr(out_args[0])
                assert got == want, (name, want, got)
            replays.append((name, der[0], nsteps))

    replay_ms, total_steps, max_proof = 0.0, 0, 0
    for name, der, steps in replays:
        rms, plen = replay_check(binary, prog, der)
        replay_ms += rms
        total_steps += steps
        max_proof = max(max_proof, plen)
    print(
        f"PASS HOClause: {len(cases)} checks ({dt_ms:.1f}ms, steps={total_steps}), "
        f"{len(replays)} shared replays checked ({replay_ms:.1f}ms, max_proof={max_proof}B)"
    )


# ── Suite 3: PeTTaHO.module + Differential check against CeTTa --lang petta ──

def test_petta_ho(binary: Path, petta_prog: str):
    # Reusable definitions
    def_g = [
        (uname("g"), rule(expr([]), body(vint(1)))),
        (uname("g"), rule(expr([]), body(vint(2)))),
    ]
    def_dup = [
        (uname("dup"), bind("x", rule(expr(["x", "x"]), body("x")))),
    ]
    def_fresh = [
        (uname("fresh"), rule(expr([]), body_fresh("y", body('("var" y)')))),
    ]
    def_put_fresh = def_fresh + [
        (uname("putFresh"), rule(expr([]), body(a_let_star([
            (expr([sym_user("fresh")]), ["a"], "a"),
            (expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("tag"), "a"])]), ["u1"], "u1"),
            (expr([sym_builtin("nChangeState"), sym_user("c"), "a"]), ["u2"], "u2"),
        ], "a")))),
    ]
    def_add2 = [
        (uname("add2"), bind("x", bind("y", rule(expr(["x", "y"]), body(expr([sym_builtin("nAdd"), "x", "y"])))))),
    ]
    def_second = [
        (uname("second"), bind("x", bind("y", rule(expr(["x", "y"]), body("y"))))),
    ]
    def_f1 = [
        (uname("f1"), rule(expr([sym_user("a")]), body(vint(1)))),
    ]
    def_g1 = [
        (uname("g1"), bind("x", rule(expr(["x"]), body(vint(1))))),
        (uname("g1"), bind("x", bind("y", rule(expr(["x", "y"]), body(vint(2)))))),
    ]
    def_tcase = [
        (uname("tcase"), bind("x", rule(expr(["x"]), body(a_case("x", [
            rule(vint(1), body(sym_user("ok"))),
            rule(sym_builtin("nEmptySym"), body(sym_user("fallback"))),
        ]))))),
    ]
    def_tcase2 = [
        (uname("tcase2"), bind("x", rule(expr(["x"]), body(expr([
            sym_user("pair"),
            a_case("x", [
                rule(vint(1), body(sym_user("ok"))),
                rule(sym_builtin("nEmptySym"), body(sym_user("fallback"))),
            ]),
            vint(99),
        ]))))),
    ]
    def_tcase_err = [
        (uname("tcase_err"), bind("x", rule(expr(["x"]), body(a_case(
            expr([sym_builtin("nAdd"), "x", vint(1)]),
            [
                rule(vint(2), body(sym_user("ok"))),
                rule(sym_builtin("nEmptySym"), body(sym_user("fallback"))),
            ],
        ))))),
    ]
    def_tf = [
        (uname("tf"), rule(expr([]), body(expr([sym_builtin("nTest"), vint(1), vint(2)])))),
        (uname("outer"), bind("g", rule(expr(["g"]), body(expr(["g"]))))),
    ]
    def_eval_plus1 = [
        (uname("f"), bind("x", rule(expr(["x"]), body(expr([sym_builtin("nEval"), expr([sym_builtin("nAdd"), "x", vint(1)])]))))),
    ]
    # Factorial: (= (fact 0) 1) (= (fact $n) (if (> $n 0) (* $n (fact (- $n 1))) (empty)))
    def_fact = [
        (uname("fact"), rule(expr([vint(0)]), body(vint(1)))),
        (uname("fact"), bind("n", rule(
            expr(["n"]),
            body(expr([
                sym_builtin("nIf"),
                expr([sym_builtin("nGt"), "n", vint(0)]),
                expr([sym_builtin("nMul"), "n", expr([sym_user("fact"), expr([sym_builtin("nSub"), "n", vint(1)])])]),
                expr([sym_builtin("nEmpty")]),
            ]))
        ))),
    ]

    # Reusable space worlds
    w_empty = mk_world()
    w_edges = mk_world([
        item(expr([sym_user("edge"), sym_user("a"), sym_user("b")])),
        item(expr([sym_user("edge"), sym_user("b"), sym_user("c")])),
    ])
    w_schemas = mk_world([
        item_bind("z", item(expr([sym_user("pair"), '("var" z)', '("var" z)']))),
        item_bind("z", item_bind("w", item(expr([sym_user("pair"), '("var" z)', '("var" w)'])))),
    ])
    w_triple = mk_world([
        item_bind("x", item_bind("y", item(expr([sym_user("triple"), '("var" x)', '("var" y)', '("var" x)'])))),
        item(expr([sym_user("ok"), sym_user("yes")])),
    ])
    w_pair_eq = mk_world([
        item_bind("z", item(expr([sym_user("pair"), '("var" z)', '("var" z)']))),
    ])

    # Each entry: (name, prog_defs, world, query_term, expected_spec, diff_spec)
    # expected_spec: ("complete", [expected_vals...]) | ("fresh_var",) | ("fault", reason) | ("complete_log", [vals], [log])
    # diff_spec: None or (petta_setup_forms, petta_query_expr, imports_tuple)
    tests = [
        # 1. Multi-answer DFS user equations
        ("multi-answer (= (g) 1) (= (g) 2) !(g)",
         def_g, w_empty, expr([sym_user("g")]),
         ("complete", ["1", "2"]),
         (["(= (g) 1)", "(= (g) 2)"], "(g)", ())),

        # 2. Multi-var & nonlinear matching (hit + miss)
        ("multi-var add2(17, 25)",
         def_add2, w_empty, expr([sym_user("add2"), vint(17), vint(25)]),
         ("complete", ["42"]),
         (["(= (add2 $x $y) (+ $x $y))"], "(add2 17 25)", ())),

        ("nonlinear dup(7, 7) hit",
         def_dup, w_empty, expr([sym_user("dup"), vint(7), vint(7)]),
         ("complete", ["7"]),
         (["(= (dup $x $x) $x)"], "(dup 7 7)", ())),

        ("nonlinear dup(7, 8) miss",
         def_dup, w_empty, expr([sym_user("dup"), vint(7), vint(8)]),
         ("complete", []),
         (["(= (dup $x $x) $x)"], "(dup 7 8)", ())),

        ("recursive fact(5) = 120",
         def_fact, w_empty, expr([sym_user("fact"), vint(5)]),
         ("complete", ["120"]),
         (["(= (fact 0) 1)", "(= (fact $n) (if (> $n 0) (* $n (fact (- $n 1))) (empty)))"], "(fact 5)", ())),

        # 3. Native fresh variables — closing "a variable that is made anew"!
        ("fresh: (== (fresh) (fresh)) -> [false]",
         def_fresh, w_empty,
         expr([sym_builtin("nEq"), expr([sym_user("fresh")]), expr([sym_user("fresh")])]),
         ("complete", ["false"]),
         (["(= (fresh) $y)"], "(== (fresh) (fresh))", ())),

        ("fresh: (let $a (fresh) (== $a $a)) -> [true]",
         def_fresh, w_empty,
         a_let(expr([sym_user("fresh")]), bind("a", rule("a", body(expr([sym_builtin("nEq"), "a", "a"]))))),
         ("complete", ["true"]),
         (["(= (fresh) $y)"], "(let $a (fresh) (== $a $a))", ())),

        ("fresh: escaping !(fresh) -> [ansFresh(^y. ansVal(var y))]",
         def_fresh, w_empty, expr([sym_user("fresh")]),
         ("fresh_var",),
         None),

        ("fresh + collapse: (let ($a $b) (collapse (superpose ((fresh) (fresh)))) (== $a $b)) -> [false]",
         def_fresh, w_empty,
         a_let(
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nSuperpose"), expr([expr([sym_user("fresh")]), expr([sym_user("fresh")])])])]),
             bind("a", bind("b", rule(expr(["a", "b"]), body(expr([sym_builtin("nEq"), "a", "b"]))))),
         ),
         ("complete", ["false"]),
         (["(= (fresh) $y)"], "(let ($a $b) (collapse (superpose ((fresh) (fresh)))) (== $a $b))", ())),

        ("fresh + collapse per-answer: (let ($a $b) (collapse (let $z (fresh) (superpose ($z $z)))) (== $a $b)) -> [false]",
         def_fresh, w_empty,
         a_let(
             expr([sym_builtin("nCollapse"), a_let(
                 expr([sym_user("fresh")]),
                 bind("z", rule("z", body(expr([sym_builtin("nSuperpose"), expr(["z", "z"])])))),
             )]),
             bind("a", bind("b", rule(expr(["a", "b"]), body(expr([sym_builtin("nEq"), "a", "b"]))))),
         ),
         ("complete", ["false"]),
         (["(= (fresh) $y)"], "(let ($a $b) (collapse (let $z (fresh) (superpose ($z $z)))) (== $a $b))", ())),

        # 4. Stored schema variables: (pair $z $z) vs (pair $z $w)
        ("schema vars: match (pair $x $y) (== $x $y) -> [true, false]",
         [], w_schemas,
         a_match(sym_builtin("nSelf"), bind("x", bind("y", rule(expr([sym_user("pair"), "x", "y"]), body(expr([sym_builtin("nEq"), "x", "y"])))))),
         ("complete", ["true", "false"]),
         (["(pair $z $z)", "(pair $z $w)"], "(match &self (pair $x $y) (== $x $y))", ())),

        ("schema vars: match (pair $x $x) $x hits both (pair $z $z) and (pair $z $w) -> [ansFresh, ansFresh]",
         [], w_schemas,
         a_match(sym_builtin("nSelf"), bind("x", rule(expr([sym_user("pair"), "x", "x"]), body("x")))),
         ("fresh_vars", 2),
         None),

        # 5. Single-pattern & 2-hop conjunction match &self
        ("match &self (edge a $x) $x -> [b]",
         [], w_edges,
         a_match(sym_builtin("nSelf"), bind("x", rule(expr([sym_user("edge"), sym_user("a"), "x"]), body("x")))),
         ("complete", ["b"]),
         (["(edge a b)", "(edge b c)"], "(match &self (edge a $x) $x)", ())),

        ("2-hop conjunction match (, (edge a $y) (edge $y $z)) $z (normal order) -> [c]",
         [], w_edges,
         a_conj_match(
             sym_builtin("nSelf"),
             c_bind("y", c_bind("z", c_goal(
                 expr([sym_user("edge"), sym_user("a"), "y"]),
                 c_goal(expr([sym_user("edge"), "y", "z"]), c_done("z")),
             ))),
         ),
         ("complete", ["c"]),
         (["(edge a b)", "(edge b c)"], "(match &self (, (edge a $y) (edge $y $z)) $z)", ())),

        ("2-hop conjunction match (, (edge a $y) (edge $y $z)) $z (reversed PeelBindDefer) -> [c]",
         [], w_edges,
         a_conj_match(
             sym_builtin("nSelf"),
             c_bind("z", c_bind("y", c_goal(
                 expr([sym_user("edge"), sym_user("a"), "y"]),
                 c_goal(expr([sym_user("edge"), "y", "z"]), c_done("z")),
             ))),
         ),
         ("complete", ["c"]),
         (["(edge a b)", "(edge b c)"], "(match &self (, (edge a $y) (edge $y $z)) $z)", ())),

        # 6. Control forms: let*, if (2 & 3 arg), case (hit & miss), superpose, collapse, empty, quote
        ("let* sequential bindings",
         [], w_empty,
         a_let_star([(vint(10), ["x"], "x"), (expr([sym_builtin("nAdd"), "x", vint(5)]), ["y"], "y")],
                    expr([sym_builtin("nAdd"), "x", "y"])),
         ("complete", ["25"]),
         ([], "(let* (($x 10) ($y (+ $x 5))) (+ $x $y))", ())),

        ("if true/false/2-arg",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nIf"), sym_builtin("nTrue"), vint(1), vint(2)]),
             expr([sym_builtin("nIf"), sym_builtin("nFalse"), vint(1), vint(2)]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nIf"), sym_builtin("nFalse"), vint(1)])]),
         ]),
         ("complete", ["(r 1 2 ())"]),
         ([], "(r (if true 1 2) (if false 1 2) (collapse (if false 1)))", ())),

        ("case first match wins + miss empty",
         [], w_empty,
         expr([
             sym_user("r"),
             a_case(vint(2), [
                 rule(vint(1), body(sym_user("one"))),
                 rule(vint(2), body(sym_user("two"))),
                 bind("x", rule("x", body(sym_user("other")))),
             ]),
             expr([sym_builtin("nCollapse"), a_case(vint(9), [
                 rule(vint(1), body(sym_user("one"))),
                 rule(vint(2), body(sym_user("two"))),
             ])]),
         ]),
         ("complete", ["(r two ())"]),
         ([], "(r (case 2 ((1 one) (2 two) ($x other))) (collapse (case 9 ((1 one) (2 two)))))", ())),

        ("superpose + collapse + empty + quote",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nAdd"), expr([sym_builtin("nSuperpose"), expr([vint(1), vint(2)])]), vint(10)])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nEmpty")])]),
             expr([sym_builtin("nQuote"), expr([sym_builtin("nAdd"), vint(1), vint(2)])]),
         ]),
         ("complete", ["(r (11 12) () (+ 1 2))"]),
         ([], "(r (collapse (+ (superpose (1 2)) 10)) (collapse (empty)) (quote (+ 1 2)))", ())),

        # 7. Arithmetic, comparisons, logic, bitwise, str:concat inside PeTTaHO
        ("PeTTaHO arithmetic: (+ 17 25), (% -10 7), (/ 42 7), (- 37 100), (* -13 19)",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nAdd"), vint(17), vint(25)]),
             expr([sym_builtin("nMod"), vint(-10), vint(7)]),
             expr([sym_builtin("nDiv"), vint(42), vint(7)]),
             expr([sym_builtin("nSub"), vint(37), vint(100)]),
             expr([sym_builtin("nMul"), vint(-13), vint(19)]),
         ]),
         ("complete", ["(r 42 4 6 -63 -247)"]),
         ([], "(r (+ 17 25) (% -10 7) (/ 42 7) (- 37 100) (* -13 19))", ())),

        ("PeTTaHO fault: (% 10 0) -> errZeroDivisor",
         [], w_empty, expr([sym_builtin("nMod"), vint(10), vint(0)]),
         ("fault", "errZeroDivisor"),
         None),

        ("PeTTaHO fault: (/ 43 7) non-exact -> errInvalidArgs",
         [], w_empty, expr([sym_builtin("nDiv"), vint(43), vint(7)]),
         ("fault", "errInvalidArgs"),
         None),

        ("PeTTaHO comparisons & boolean logic",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nLt"), vint(-5), vint(3)]),
             expr([sym_builtin("nLe"), vint(3), vint(3)]),
             expr([sym_builtin("nGt"), vint(3), vint(-5)]),
             expr([sym_builtin("nGe"), vint(3), vint(4)]),
             expr([sym_builtin("nNeq"), vint(1), vint(2)]),
             expr([sym_builtin("nNot"), sym_builtin("nTrue")]),
             expr([sym_builtin("nAnd"), sym_builtin("nTrue"), sym_builtin("nFalse")]),
             expr([sym_builtin("nOr"), sym_builtin("nFalse"), sym_builtin("nTrue")]),
         ]),
         ("complete", ["(r true true true false true false false true)"]),
         ([], "(r (< -5 3) (<= 3 3) (> 3 -5) (>= 3 4) (!= 1 2) (not true) (and true false) (or false true))", ())),

        ("PeTTaHO bitwise ops + str:concat",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nIntAnd"), vint(12), vint(10)]),
             expr([sym_builtin("nIntOr"), vint(12), vint(10)]),
             expr([sym_builtin("nIntXor"), vint(12), vint(10)]),
             expr([sym_builtin("nIntShl"), vint(3), vint(4)]),
             expr([sym_builtin("nIntShr"), vint(48), vint(4)]),
             expr([sym_builtin("nIntBitLen"), vint(42)]),
             expr([sym_builtin("nStrConcat"), vstr("hello "), vstr("world")]),
         ]),
         ("complete", ['(r 8 14 6 48 3 6 "hello world")']),
         ([], '(r (integer:and 12 10) (integer:or 12 10) (integer:xor 12 10) (integer:shift-left 3 4) (integer:shift-right 48 4) (integer:bit-length 42) (str:concat "hello " "world"))',
          ("str", "integer"))),

        # 8. List / atom primitives & get-metatype
        ("cons-atom, decons-atom, car-atom, cdr-atom, size-atom, get-metatype",
         def_fresh, w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nConsAtom"), sym_user("a"), expr([sym_user("b"), sym_user("c")])]),
             expr([sym_builtin("nDeconsAtom"), expr([sym_user("a"), sym_user("b"), sym_user("c")])]),
             expr([sym_builtin("nCarAtom"), expr([sym_user("a"), sym_user("b"), sym_user("c")])]),
             expr([sym_builtin("nCdrAtom"), expr([sym_user("a"), sym_user("b"), sym_user("c")])]),
             expr([sym_builtin("nSizeAtom"), expr([sym_user("a"), sym_user("b"), sym_user("c")])]),
             expr([sym_builtin("nGetMetatype"), sym_user("a")]),
             expr([sym_builtin("nGetMetatype"), vint(42)]),
             expr([sym_builtin("nGetMetatype"), expr([sym_user("a"), sym_user("b")])]),
             a_let(expr([sym_user("fresh")]), bind("v", rule("v", body(expr([sym_builtin("nGetMetatype"), "v"]))))),
         ]),
         ("complete", ["(r (a b c) (a (b c)) a (b c) 3 Symbol Grounded Expression Variable)"]),
         (["(= (fresh) $y)"],
          "(r (cons-atom a (b c)) (decons-atom (a b c)) (car-atom (a b c)) (cdr-atom (a b c)) (size-atom (a b c)) (get-metatype a) (get-metatype 42) (get-metatype (a b)) (let $v (fresh) (get-metatype $v)))",
          ())),

        # 9. Private space lifecycle: new-space, add-atom, get-atoms, match, remove-atom
        ("spaces: new-space + add-atom + match + remove-atom + get-atoms",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("edge"), sym_user("a"), sym_user("b")])]), ["u1"], "u1"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("edge"), sym_user("b"), sym_user("c")])]), ["u2"], "u2"),
             (expr([sym_builtin("nCollapse"), a_match("s", bind("x", rule(expr([sym_user("edge"), sym_user("a"), "x"]), body("x"))))]), ["m"], "m"),
             (expr([sym_builtin("nRemoveAtom"), "s", expr([sym_user("edge"), sym_user("a"), sym_user("b")])]), ["r1"], "r1"),
             (expr([sym_builtin("nRemoveAtom"), "s", expr([sym_user("edge"), sym_user("a"), sym_user("b")])]), ["r2"], "r2"),
             (expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), "s"])]), ["after"], "after"),
         ], expr([sym_user("res"), "m", "r1", "r2", "after"])),
         ("complete", ["(res (b) true false ((edge b c)))"]),
         ([], "(let* (($s (new-space)) ($_1 (add-atom $s (edge a b))) ($_2 (add-atom $s (edge b c))) ($m (collapse (match $s (edge a $x) $x))) ($r1 (remove-atom $s (edge a b))) ($r2 (remove-atom $s (edge a b))) ($after (collapse (get-atoms $s)))) (res $m $r1 $r2 $after))", ())),

        # 10. Mutable cells & DFS state threading + println!
        ("cells + DFS state threading + println!",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nChangeState"), sym_user("c"), vint(10)]), ["u1"], "u1"),
             (expr([sym_builtin("nGetState"), sym_user("c")]), ["v1"], "v1"),
             (expr([sym_builtin("nChangeState"), sym_user("c"), expr([sym_builtin("nAdd"), "v1", vint(32)])]), ["u2"], "u2"),
             (expr([sym_builtin("nGetState"), sym_user("c")]), ["v2"], "v2"),
             (expr([sym_builtin("nPrintln"), "v2"]), ["u3"], "u3"),
         ], expr([sym_user("cellRes"), "v1", "v2"])),
         ("complete_log", ["(cellRes 10 42)"], ["42"]),
         ([], "(let* (($_1 (change-state! c 10)) ($v1 (get-state c)) ($_2 (change-state! c (+ $v1 32))) ($v2 (get-state c))) (cellRes $v1 $v2))", ())),

        ("cells fault: missing cell -> errMissingCell",
         [], w_empty, expr([sym_builtin("nGetState"), sym_user("missing")]),
         ("fault", "errMissingCell"),
         None),

        # 11. Fresh variable write-time nominal closure (Store closed by invariant!)
        ("fresh extruded into space + cell (with collapse) -> [(both false false)]",
         def_put_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nCollapse"), expr([sym_user("putFresh")])]), ["a"], expr(["a"])),
             (a_match(sym_builtin("nSelf"), bind("x", rule(expr([sym_user("tag"), "x"]), body(expr([sym_builtin("nEq"), "x", "a"]))))), ["m1"], "m1"),
             (expr([sym_builtin("nEq"), expr([sym_builtin("nGetState"), sym_user("c")]), "a"]), ["m2"], "m2"),
         ], expr([sym_user("both"), "m1", "m2"])),
         ("complete", ["(both false false)"]),
         (["(= (fresh) $y)",
           "(= (putFresh) (let* (($a (fresh)) ($_1 (add-atom &self (tag $a))) ($_2 (change-state! c $a))) $a))"],
          "(let* ((($a) (collapse (putFresh))) ($m1 (match &self (tag $x) (== $x $a))) ($m2 (== (get-state c) $a))) (both $m1 $m2))",
          ())),

        ("write-time closure P5a: same-scope add-atom fresh -> [false]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("tag"), "x"])]), ["u1"], "u1"),
             (a_match(sym_builtin("nSelf"), bind("z", rule(expr([sym_user("tag"), "z"]), body("z")))), ["y"], "y"),
         ], expr([sym_builtin("nEq"), "x", "y"])),
         ("complete", ["false"]),
         (["(= (fresh) $y)"],
          "(let* (($x (fresh)) ($_ (add-atom &self (tag $x))) ($y (match &self (tag $z) $z))) (== $x $y))",
          ())),

        ("write-time closure P5b: same-scope change-state! fresh -> [false]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nChangeState"), sym_user("sc"), "x"]), ["u1"], "u1"),
             (expr([sym_builtin("nGetState"), sym_user("sc")]), ["y"], "y"),
         ], expr([sym_builtin("nEq"), "x", "y"])),
         ("complete", ["false"]),
         (["(= (fresh) $y)"],
          "(let* (($x (fresh)) ($_ (change-state! sc $x)) ($y (get-state sc))) (== $x $y))",
          ())),

        ("write-time closure P5c: same-scope add-atom + change-state! (no collapse!) -> [(both false false)]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_user("fresh")]), ["a"], "a"),
             (expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("tag"), "a"])]), ["u1"], "u1"),
             (expr([sym_builtin("nChangeState"), sym_user("c"), "a"]), ["u2"], "u2"),
             (a_match(sym_builtin("nSelf"), bind("x", rule(expr([sym_user("tag"), "x"]), body(expr([sym_builtin("nEq"), "x", "a"]))))), ["m1"], "m1"),
             (expr([sym_builtin("nEq"), expr([sym_builtin("nGetState"), sym_user("c")]), "a"]), ["m2"], "m2"),
         ], expr([sym_user("both"), "m1", "m2"])),
         ("complete", ["(both false false)"]),
         (["(= (fresh) $y)"],
          "(let* (($a (fresh)) ($_1 (add-atom &self (tag $a))) ($_2 (change-state! c $a)) ($m1 (match &self (tag $x) (== $x $a))) ($m2 (== (get-state c) $a))) (both $m1 $m2))",
          ())),

        ("write-time closure P5d: repeated fresh var (pair $x $x) keeps sharing -> [(r true false)]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("pair"), "x", "x"])]), ["u1"], "u1"),
             (a_match("s", bind("u", bind("v", rule(expr([sym_user("pair"), "u", "v"]), body(expr(["u", "v"])))))), ["a", "b"], expr(["a", "b"])),
         ], expr([sym_user("r"), expr([sym_builtin("nEq"), "a", "b"]), expr([sym_builtin("nEq"), "a", "x"])])),
         ("complete", ["(r true false)"]),
         (["(= (fresh) $y)"],
          "(let* (($s (new-space)) ($x (fresh)) ($_ (add-atom $s (pair $x $x))) (($a $b) (match $s (pair $u $v) ($u $v)))) (r (== $a $b) (== $a $x)))",
          ())),

        ("write-time closure multi-var: (triple $x $y $x) -> [(r true false false false)]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_user("fresh")]), ["y"], "y"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("triple"), "x", "y", "x"])]), ["u1"], "u1"),
             (a_match("s", bind("u", bind("v", bind("w", rule(expr([sym_user("triple"), "u", "v", "w"]), body(expr(["u", "v", "w"]))))))),
              ["a", "b", "c"], expr(["a", "b", "c"])),
         ], expr([
             sym_user("r"),
             expr([sym_builtin("nEq"), "a", "c"]),
             expr([sym_builtin("nEq"), "a", "b"]),
             expr([sym_builtin("nEq"), "a", "x"]),
             expr([sym_builtin("nEq"), "b", "y"]),
         ])),
         ("complete", ["(r true false false false)"]),
         (["(= (fresh) $y)"],
          "(let* (($s (new-space)) ($x (fresh)) ($y (fresh)) ($_ (add-atom $s (triple $x $y $x))) (($a $b $c) (match $s (triple $u $v $w) ($u $v $w)))) (r (== $a $c) (== $a $b) (== $a $x) (== $b $y)))",
          ())),

        ("write-time closure 7-binding let* (3 space entries + cell + println! + match + get-state)",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("e1"), "x", "x"])]), ["u1"], "u1"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("e2"), "x", vint(1)])]), ["u2"], "u2"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("e3"), vint(2), "x"])]), ["u3"], "u3"),
             (expr([sym_builtin("nChangeState"), sym_user("c"), "x"]), ["u4"], "u4"),
             (expr([sym_builtin("nPrintln"), vint(99)]), ["u5"], "u5"),
         ], a_let(
             a_match("s", bind("u", bind("v", rule(expr([sym_user("e1"), "u", "v"]), body(expr(["u", "v"])))))),
             bind("a", bind("b", rule(expr(["a", "b"]), body(expr([
                 sym_user("r"),
                 expr([sym_builtin("nEq"), "a", "b"]),
                 expr([sym_builtin("nEq"), "a", "x"]),
                 expr([sym_builtin("nEq"), expr([sym_builtin("nGetState"), sym_user("c")]), "x"]),
             ]))))),
         )),
         ("complete_log", ["(r true false false)"], ["99"]),
         None),

        ("fresh var in println! closed via closeWorld while Store stays O(1)",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nPrintln"), "x"]), ["u1"], "u1"),
         ], vint(42)),
         ("complete_fresh_log", ["42"]),
         None),

        # 12. Negative two's-complement bitwise ops inside PeTTaHO (diff vs CeTTa --lang petta)
        ("PeTTaHO negative bitwise ops (and/or/xor/shift-right/shift-left/bit-length)",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nIntAnd"), vint(-1), vint(3)]),
             expr([sym_builtin("nIntAnd"), vint(-5), vint(-3)]),
             expr([sym_builtin("nIntAnd"), vint(-5), vint(3)]),
             expr([sym_builtin("nIntAnd"), vint(5), vint(-3)]),
             expr([sym_builtin("nIntOr"), vint(-2), vint(1)]),
             expr([sym_builtin("nIntOr"), vint(-5), vint(-3)]),
             expr([sym_builtin("nIntOr"), vint(-5), vint(3)]),
             expr([sym_builtin("nIntOr"), vint(5), vint(-3)]),
             expr([sym_builtin("nIntXor"), vint(-1), vint(3)]),
             expr([sym_builtin("nIntXor"), vint(-5), vint(-3)]),
             expr([sym_builtin("nIntXor"), vint(-5), vint(3)]),
             expr([sym_builtin("nIntXor"), vint(5), vint(-3)]),
             expr([sym_builtin("nIntShr"), vint(-8), vint(1)]),
             expr([sym_builtin("nIntShr"), vint(-1), vint(5)]),
             expr([sym_builtin("nIntShr"), vint(-5), vint(1)]),
             expr([sym_builtin("nIntBitLen"), vint(-1)]),
             expr([sym_builtin("nIntBitLen"), vint(-5)]),
             expr([sym_builtin("nIntBitLen"), vint(-8)]),
             expr([sym_builtin("nIntBitLen"), vint(-9)]),
         ]),
         ("complete", ["(r 3 -7 3 5 -1 -1 -5 -3 -4 6 -8 -8 -4 -1 -3 1 3 4 4)"]),
         ([], "(r (integer:and -1 3) (integer:and -5 -3) (integer:and -5 3) (integer:and 5 -3) (integer:or -2 1) (integer:or -5 -3) (integer:or -5 3) (integer:or 5 -3) (integer:xor -1 3) (integer:xor -5 -3) (integer:xor -5 3) (integer:xor 5 -3) (integer:shift-right -8 1) (integer:shift-right -1 5) (integer:shift-right -5 1) (integer:bit-length -1) (integer:bit-length -5) (integer:bit-length -8) (integer:bit-length -9))",
          ("integer",))),

        # 13. Quoted HO binding forms (aLet..aConjMatch) total across findVar & primitives
        ("quoted HO forms: second(quote(let $a 1 $a), 42) -> [42]",
         def_second, w_empty,
         expr([
             sym_user("second"),
             expr([sym_builtin("nQuote"), a_let(vint(1), bind("a", rule("a", body("a"))))]),
             vint(42),
         ]),
         ("complete", ["42"]),
         (["(= (second $x $y) $y)"], "(second (quote (let $a 1 $a)) 42)", ())),

        ("quoted HO forms: get-metatype & size-atom on let/let*/case/match",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nGetMetatype"), expr([sym_builtin("nQuote"), a_let(vint(1), bind("x", rule("x", body("x"))))])]),
             expr([sym_builtin("nGetMetatype"), expr([sym_builtin("nQuote"), a_let_star([(vint(1), ["x"], "x")], "x")])]),
             expr([sym_builtin("nGetMetatype"), expr([sym_builtin("nQuote"), a_case(vint(1), [rule(vint(1), body(sym_user("a")))])])]),
             expr([sym_builtin("nGetMetatype"), expr([sym_builtin("nQuote"), a_match(sym_builtin("nSelf"), rule(sym_user("a"), body(sym_user("b"))))])]),
             expr([sym_builtin("nSizeAtom"), expr([sym_builtin("nQuote"), a_let(vint(1), bind("x", rule("x", body("x"))))])]),
             expr([sym_builtin("nSizeAtom"), expr([sym_builtin("nQuote"), a_let_star([(vint(1), ["x"], "x")], "x")])]),
             expr([sym_builtin("nSizeAtom"), expr([sym_builtin("nQuote"), a_case(vint(1), [rule(vint(1), body(sym_user("a")))])])]),
             expr([sym_builtin("nSizeAtom"), expr([sym_builtin("nQuote"), a_match(sym_builtin("nSelf"), rule(sym_user("a"), body(sym_user("b"))))])]),
         ]),
         ("complete", ["(r Expression Expression Expression Expression 4 3 3 4)"]),
         ([], "(r (get-metatype (quote (let $x 1 $x))) (get-metatype (quote (let* (($x 1)) $x))) (get-metatype (quote (case 1 ((1 a))))) (get-metatype (quote (match &self a b))) (size-atom (quote (let $x 1 $x))) (size-atom (quote (let* (($x 1)) $x))) (size-atom (quote (case 1 ((1 a))))) (size-atom (quote (match &self a b))))",
          ())),

        ("quoted HO forms: add-atom & superpose total (no refused)",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_builtin("nQuote"), a_let(vint(1), bind("x", rule("x", body("x"))))])]), ["u1"], "u1"),
             (expr([sym_builtin("nCollapse"), expr([sym_builtin("nSuperpose"), a_let(vint(1), bind("x", rule("x", body("x"))))])]), ["sup"], "sup"),
         ], expr([sym_user("r"), "u1", "sup"])),
         ("complete", ["(r true ())"]),
         None),

        ("quoted HO forms: invalid space atom (quote (let ...)) -> errInvalidSpace",
         [], w_empty,
         expr([sym_builtin("nAddAtom"), expr([sym_builtin("nQuote"), a_let(vint(1), bind("x", rule("x", body("x"))))]), sym_user("a")]),
         ("fault", "errInvalidSpace"),
         None),

        ("quoted HO forms: structural match extracts RHS under quoted let, rejects tag miss & capture",
         [], w_empty,
         expr([
             sym_user("r"),
             a_let(
                 expr([sym_builtin("nQuote"), a_let(vint(1), bind("a", rule("a", body("a"))))]),
                 bind("v", rule(a_let("v", bind("a", rule("a", body("a")))), body("v"))),
             ),
             expr([sym_builtin("nCollapse"), a_let(
                 vint(99),
                 rule(a_let(vint(1), bind("a", rule("a", body("a")))), body(sym_user("bad"))),
             )]),
             expr([sym_builtin("nCollapse"), a_let(
                 expr([sym_builtin("nQuote"), a_let(vint(1), bind("a", rule("a", body("a"))))]),
                 bind("v", rule(a_let(vint(1), bind("a", rule("a", body("v")))), body("v"))),
             )]),
         ]),
         ("complete", ["(r 1 () ())"]),
         None),

        # 14. Total readStore, primitives, and (/ n 0) errZeroDivisor
        ("readStore non-&self builtin symbol space: (add-atom true (tag 1)) -> [1]",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nAddAtom"), sym_builtin("nTrue"), expr([sym_user("tag"), vint(1)])]), ["u1"], "u1"),
         ], a_match(sym_builtin("nTrue"), bind("x", rule(expr([sym_user("tag"), "x"]), body("x"))))),
         ("complete", ["1"]),
         ([], "(let* (($_ (add-atom true (tag 1)))) (match true (tag $x) $x))", ())),

        ("total bool ops on non-bools yield empty stream -> [(() () () () ())]",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nNot"), vint(42)])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nAnd"), vint(42), sym_builtin("nTrue")])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nAnd"), sym_builtin("nFalse"), vint(42)])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nOr"), vint(42), sym_builtin("nFalse")])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nOr"), sym_builtin("nTrue"), vint(42)])]),
         ]),
         ("complete", ["(r () () () () ())"]),
         ([], "(r (collapse (not 42)) (collapse (and 42 true)) (collapse (and false 42)) (collapse (or 42 false)) (collapse (or true 42)))",
          ())),

        ("total fault: (+ 1 foo) -> errInvalidArgs",
         [], w_empty, expr([sym_builtin("nAdd"), vint(1), sym_user("foo")]),
         ("fault", "errInvalidArgs"),
         None),

        ("total fault: (get-state 42) -> errInvalidArgs",
         [], w_empty, expr([sym_builtin("nGetState"), vint(42)]),
         ("fault", "errInvalidArgs"),
         None),

        ("total fault: (change-state! 42 1) -> errInvalidArgs",
         [], w_empty, expr([sym_builtin("nChangeState"), vint(42), vint(1)]),
         ("fault", "errInvalidArgs"),
         None),

        ("total fault: (add-atom 42 (tag 1)) -> errInvalidSpace",
         [], w_empty, expr([sym_builtin("nAddAtom"), vint(42), expr([sym_user("tag"), vint(1)])]),
         ("fault", "errInvalidSpace"),
         None),

        ("total fault: (/ 10 0) -> errZeroDivisor (distinct from non-exact 43/7)",
         [], w_empty, expr([sym_builtin("nDiv"), vint(10), vint(0)]),
         ("fault", "errZeroDivisor"),
         None),

        ("partial application: (+ 1) -> (partial + (1))",
         [], w_empty, expr([sym_builtin("nAdd"), vint(1)]),
         ("complete", ["(partial + (1))"]),
         ([], "(+ 1)", ())),

        ("total fault: over-arity (+ 1 2 3) -> errInvalidArgs",
         [], w_empty, expr([sym_builtin("nAdd"), vint(1), vint(2), vint(3)]),
         ("fault", "errInvalidArgs"),
         None),

        # 15. case Empty-arm fallback (and NOT matching literal symbol Empty!)
        ("case Empty fallback on (empty) -> [fellback]",
         [], w_empty,
         a_case(expr([sym_builtin("nEmpty")]), [
             rule(vint(1), body(sym_user("first"))),
             rule(sym_builtin("nEmptySym"), body(sym_user("fellback"))),
         ]),
         ("complete", ["fellback"]),
         ([], "(case (empty) ((1 first) (Empty fellback)))", ())),

        ("case Empty fallback on failed fn call (dup 7 8) -> [fellback]",
         def_dup, w_empty,
         a_case(expr([sym_user("dup"), vint(7), vint(8)]), [
             rule(sym_builtin("nEmptySym"), body(sym_user("fellback"))),
             bind("x", rule("x", body(sym_user("got")))),
         ]),
         ("complete", ["fellback"]),
         (["(= (dup $x $x) $x)"], "(case (dup 7 8) ((Empty fellback) ($x got)))", ())),

        ("case literal symbol Empty does NOT hit Empty arm -> [other]",
         [], w_empty,
         a_case(sym_builtin("nEmptySym"), [
             rule(sym_builtin("nEmptySym"), body(sym_user("hit"))),
             bind("x", rule("x", body(sym_user("other")))),
         ]),
         ("complete", ["other"]),
         ([], "(case Empty ((Empty hit) ($x other)))", ())),

        ("case non-empty miss does NOT trigger Empty arm: (case 3 ((1 a) (Empty fellback))) -> []",
         [], w_empty,
         a_case(vint(3), [
             rule(vint(1), body(sym_user("a"))),
             rule(sym_builtin("nEmptySym"), body(sym_user("fellback"))),
         ]),
         ("complete", []),
         ([], "(case 3 ((1 a) (Empty fellback)))", ())),

        ("case streaming side-effect interleaving B5e (no Empty arm) -> [(r 1 1), (r 2 2)]",
         [], w_empty,
         a_let(
             expr([sym_builtin("nChangeState"), sym_user("c"), vint(0)]),
             bind("u0", rule("u0", body(a_case(
                 expr([sym_builtin("nSuperpose"), expr([
                     a_let(expr([sym_builtin("nChangeState"), sym_user("c"), vint(1)]), bind("u1", rule("u1", body(vint(1))))),
                     a_let(expr([sym_builtin("nChangeState"), sym_user("c"), vint(2)]), bind("u2", rule("u2", body(vint(2))))),
                 ])]),
                 [bind("x", rule("x", body(expr([sym_user("r"), "x", expr([sym_builtin("nGetState"), sym_user("c")])]))))],
             )))),
         ),
         ("complete", ["(r 1 1)", "(r 2 2)"]),
         ([], "(let $_ (change-state! c 0) (case (superpose ((let $_1 (change-state! c 1) 1) (let $_2 (change-state! c 2) 2))) (($x (r $x (get-state c))))))", ())),

        ("case streaming side-effect interleaving B5e (with Empty arm) -> [(r 1 1), (r 2 2)]",
         [], w_empty,
         a_let(
             expr([sym_builtin("nChangeState"), sym_user("c"), vint(0)]),
             bind("u0", rule("u0", body(a_case(
                 expr([sym_builtin("nSuperpose"), expr([
                     a_let(expr([sym_builtin("nChangeState"), sym_user("c"), vint(1)]), bind("u1", rule("u1", body(vint(1))))),
                     a_let(expr([sym_builtin("nChangeState"), sym_user("c"), vint(2)]), bind("u2", rule("u2", body(vint(2))))),
                 ])]),
                 [
                     rule(sym_builtin("nEmptySym"), body(sym_user("fellback"))),
                     bind("x", rule("x", body(expr([sym_user("r"), "x", expr([sym_builtin("nGetState"), sym_user("c")])])))),
                 ],
             )))),
         ),
         ("complete", ["(r 1 1)", "(r 2 2)"]),
         ([], "(let $_ (change-state! c 0) (case (superpose ((let $_1 (change-state! c 1) 1) (let $_2 (change-state! c 2) 2))) ((Empty fellback) ($x (r $x (get-state c))))))", ())),

        ("case nested tracked Empty arms (scrutinee + arm) -> [(res (a b) (hit) (inner two))]",
         [], w_empty,
         expr([
             sym_user("res"),
             expr([sym_builtin("nCollapse"), a_case(
                 a_case(expr([sym_builtin("nSuperpose"), expr([vint(1), vint(2)])]), [
                     rule(sym_builtin("nEmptySym"), body(sym_user("inner"))),
                     rule(vint(1), body(vint(10))),
                     rule(vint(2), body(vint(20))),
                 ]),
                 [
                     rule(sym_builtin("nEmptySym"), body(sym_user("outer"))),
                     rule(vint(10), body(sym_user("a"))),
                     rule(vint(20), body(sym_user("b"))),
                 ],
             )]),
             expr([sym_builtin("nCollapse"), a_case(
                 a_case(expr([sym_builtin("nEmpty")]), [rule(sym_builtin("nEmptySym"), body(vint(10)))]),
                 [
                     rule(sym_builtin("nEmptySym"), body(sym_user("outer"))),
                     rule(vint(10), body(sym_user("hit"))),
                 ],
             )]),
             expr([sym_builtin("nCollapse"), a_case(
                 expr([sym_builtin("nSuperpose"), expr([vint(1), vint(2)])]),
                 [
                     rule(sym_builtin("nEmptySym"), body(sym_user("outer"))),
                     rule(vint(1), body(a_case(expr([sym_builtin("nEmpty")]), [rule(sym_builtin("nEmptySym"), body(sym_user("inner")))]))),
                     rule(vint(2), body(sym_user("two"))),
                 ],
             )]),
         ]),
         ("complete", ["(res (a b) (hit) (inner two))"]),
         ([], "(res (collapse (case (case (superpose (1 2)) ((Empty inner) (1 10) (2 20))) ((Empty outer) (10 a) (20 b)))) (collapse (case (case (empty) ((Empty 10))) ((Empty outer) (10 hit)))) (collapse (case (superpose (1 2)) ((Empty outer) (1 (case (empty) ((Empty inner)))) (2 two)))))", ())),

        ("case tracked Empty fault propagation: (case (/ 10 0) ((Empty fellback))) -> errZeroDivisor",
         [], w_empty,
         a_case(expr([sym_builtin("nDiv"), vint(10), vint(0)]), [
             rule(sym_builtin("nEmptySym"), body(sym_user("fellback"))),
         ]),
         ("fault", "errZeroDivisor"),
         None),

        # 16. remove-atom on stored itemBind schemas & fresh vars
        ("remove-atom on stored (pair $z $z): miss (pair 1 2), hit (pair 1 1)",
         [], w_pair_eq,
         a_let_star([
             (expr([sym_builtin("nRemoveAtom"), sym_builtin("nSelf"), expr([sym_user("pair"), vint(1), vint(2)])]), ["r1"], "r1"),
             (expr([sym_builtin("nRemoveAtom"), sym_builtin("nSelf"), expr([sym_user("pair"), vint(1), vint(1)])]), ["r2"], "r2"),
             (expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), sym_builtin("nSelf")])]), ["after"], "after"),
         ], expr([sym_user("res"), "r1", "r2", "after"])),
         ("complete", ["(res false true ())"]),
         (["(pair $z $z)"],
          "(let* (($r1 (remove-atom &self (pair 1 2))) ($r2 (remove-atom &self (pair 1 1))) ($after (collapse (get-atoms &self)))) (res $r1 $r2 $after))",
          ())),

        ("remove-atom on stored fresh (tag $x) using fresh (tag $a) -> [(r true ())]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("tag"), "x"])]), ["u1"], "u1"),
             (expr([sym_user("fresh")]), ["a"], "a"),
             (expr([sym_builtin("nRemoveAtom"), "s", expr([sym_user("tag"), "a"])]), ["rem"], "rem"),
             (expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), "s"])]), ["after"], "after"),
         ], expr([sym_user("r"), "rem", "after"])),
         ("complete", ["(r true ())"]),
         (["(= (fresh) $y)"],
          "(let* (($s (new-space)) ($x (fresh)) ($_ (add-atom $s (tag $x))) ($a (fresh)) ($rem (remove-atom $s (tag $a))) ($after (collapse (get-atoms $s)))) (r $rem $after))",
          ())),

        ("remove-atom on stored concrete (a b) using fresh (a $x) -> [(r true ())]",
         def_fresh, w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_user("a"), sym_user("b")])]), ["u1"], "u1"),
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nRemoveAtom"), "s", expr([sym_user("a"), "x"])]), ["rem"], "rem"),
             (expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), "s"])]), ["after"], "after"),
         ], expr([sym_user("r"), "rem", "after"])),
         ("complete", ["(r true ())"]),
         (["(= (fresh) $y)"],
          "(let* (($s (new-space)) ($_ (add-atom $s (a b))) ($x (fresh)) ($rem (remove-atom $s (a $x))) ($after (collapse (get-atoms $s)))) (r $rem $after))",
          ())),

        ("remove-atom on stored (pair $z $z) using fresh (pair $u $v) -> [(r true ())]",
         def_fresh, w_pair_eq,
         a_let_star([
             (expr([sym_user("fresh")]), ["u"], "u"),
             (expr([sym_user("fresh")]), ["v"], "v"),
             (expr([sym_builtin("nRemoveAtom"), sym_builtin("nSelf"), expr([sym_user("pair"), "u", "v"])]), ["rem"], "rem"),
             (expr([sym_builtin("nCollapse"), a_match(sym_builtin("nSelf"), bind("a", bind("b", rule(expr([sym_user("pair"), "a", "b"]), body(sym_user("left"))))))]), ["after"], "after"),
         ], expr([sym_user("r"), "rem", "after"])),
         ("complete", ["(r true ())"]),
         (["(= (fresh) $y)", "(pair $z $z)"],
          "(let* (($u (fresh)) ($v (fresh)) ($rem (remove-atom &self (pair $u $v))) ($after (collapse (match &self (pair $a $b) left)))) (r $rem $after))",
          ())),

        # 17. Concrete match & conjunction match against stored itemBind schema (triple $x $y $x)
        ("match concrete (triple a b a) vs stored (triple $x $y $x) -> [hit1]",
         [], w_triple,
         a_match(sym_builtin("nSelf"), rule(expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("a")]), body(sym_user("hit1")))),
         ("complete", ["hit1"]),
         (["(triple $x $y $x)", "(ok yes)"], "(match &self (triple a b a) hit1)", ())),

        ("match concrete (triple a b c) vs stored (triple $x $y $x) -> []",
         [], w_triple,
         a_match(sym_builtin("nSelf"), rule(expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("c")]), body(sym_user("hit1")))),
         ("complete", []),
         (["(triple $x $y $x)", "(ok yes)"], "(match &self (triple a b c) hit1)", ())),

        ("match open (triple $u $v $w) vs stored (triple $x $y $x) -> [(r true false)]",
         [], w_triple,
         a_match(sym_builtin("nSelf"), bind("u", bind("v", bind("w", rule(
             expr([sym_user("triple"), "u", "v", "w"]),
             body(expr([sym_user("r"), expr([sym_builtin("nEq"), "u", "w"]), expr([sym_builtin("nEq"), "u", "v"])])),
         ))))),
         ("complete", ["(r true false)"]),
         (["(triple $x $y $x)", "(ok yes)"], "(match &self (triple $u $v $w) (r (== $u $w) (== $u $v)))", ())),

        ("conj match concrete head (, (triple a b a) (ok $r)) vs stored schema -> [yes] & miss -> []",
         [], w_triple,
         expr([
             sym_user("res"),
             expr([sym_builtin("nCollapse"), a_conj_match(sym_builtin("nSelf"), c_goal(
                 expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("a")]),
                 c_bind("r", c_goal(expr([sym_user("ok"), "r"]), c_done("r"))),
             ))]),
             expr([sym_builtin("nCollapse"), a_conj_match(sym_builtin("nSelf"), c_goal(
                 expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("c")]),
                 c_bind("r", c_goal(expr([sym_user("ok"), "r"]), c_done("r"))),
             ))]),
         ]),
         ("complete", ["(res (yes) ())"]),
         (["(triple $x $y $x)", "(ok yes)"],
          "(res (collapse (match &self (, (triple a b a) (ok $r)) $r)) (collapse (match &self (, (triple a b c) (ok $r)) $r)))",
          ())),

        ("prenex conj match B7a: cBind ^r outside concrete head (, (triple a b a) (ok $r)) -> [(res (yes) ())]",
         [], w_triple,
         expr([
             sym_user("res"),
             expr([sym_builtin("nCollapse"), a_conj_match(sym_builtin("nSelf"), c_bind("r", c_goal(
                 expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("a")]),
                 c_goal(expr([sym_user("ok"), "r"]), c_done("r")),
             )))]),
             expr([sym_builtin("nCollapse"), a_conj_match(sym_builtin("nSelf"), c_bind("r", c_goal(
                 expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("c")]),
                 c_goal(expr([sym_user("ok"), "r"]), c_done("r")),
             )))]),
         ]),
         ("complete", ["(res (yes) ())"]),
         (["(triple $x $y $x)", "(ok yes)"],
          "(res (collapse (match &self (, (triple a b a) (ok $r)) $r)) (collapse (match &self (, (triple a b c) (ok $r)) $r)))",
          ())),

        ("RHS-only fresh binder match B7b: (match &self (triple a b a) $y) -> [ansFresh]",
         [], w_triple,
         a_match(sym_builtin("nSelf"), bind("y", rule(
             expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("a")]),
             body("y"),
         ))),
         ("fresh_var",),
         None),

        ("RHS-only fresh binder match B7b diff: (let $v (match &self (triple a b a) $y) (== $v $v)) -> [true] & miss -> []",
         [], w_triple,
         expr([
             sym_user("res"),
             a_let(
                 a_match(sym_builtin("nSelf"), bind("y", rule(
                     expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("a")]),
                     body("y"),
                 ))),
                 bind("v", rule("v", body(expr([sym_builtin("nEq"), "v", "v"])))),
             ),
             expr([sym_builtin("nCollapse"), a_match(sym_builtin("nSelf"), bind("y", rule(
                 expr([sym_user("triple"), sym_user("a"), sym_user("b"), sym_user("c")]),
                 body("y"),
             )))]),
         ]),
         ("complete", ["(res true ())"]),
         (["(triple $x $y $x)", "(ok yes)"],
          "(res (let $v (match &self (triple a b a) $y) (== $v $v)) (collapse (match &self (triple a b c) $y)))",
          ())),

        # 18. S1: Computed function heads (primitives, user fns, superpose, empty, eval'd add/remove-atom)
        ("computed head: ((if true + -) 1 2), ((if false + -) 10 3), ((if true foo bar) 1), ((if true add2 foo) 17 25)",
         def_add2, w_empty,
         expr([
             sym_user("r"),
             expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nAdd"), sym_builtin("nSub")]), vint(1), vint(2)]),
             expr([expr([sym_builtin("nIf"), sym_builtin("nFalse"), sym_builtin("nAdd"), sym_builtin("nSub")]), vint(10), vint(3)]),
             expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_user("foo"), sym_user("bar")]), vint(1)]),
             expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_user("add2"), sym_user("foo")]), vint(17), vint(25)]),
         ]),
         ("complete", ["(r 3 7 (foo 1) 42)"]),
         (["(= (add2 $x $y) (+ $x $y))"],
          "(r ((if true + -) 1 2) ((if false + -) 10 3) ((if true foo bar) 1) ((if true add2 foo) 17 25))",
          ())),

        ("computed head S1c/S1c': superpose & empty -> [(res (1 2) (1 5) ())]",
         [], w_empty,
         expr([
             sym_user("res"),
             expr([sym_builtin("nCollapse"), expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nSuperpose"), sym_builtin("nAdd")]), expr([vint(1), vint(2)])])]),
             expr([sym_builtin("nCollapse"), expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nSuperpose"), sym_builtin("nAdd")]), expr([vint(1), expr([sym_builtin("nAdd"), vint(2), vint(3)])])])]),
             expr([sym_builtin("nCollapse"), expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nEmpty"), sym_builtin("nAdd")])])]),
         ]),
         ("complete", ["(res (1 2) (1 5) ())"]),
         ([], "(res (collapse ((if true superpose +) (1 2))) (collapse ((if true superpose +) (1 (+ 2 3)))) (collapse ((if true empty +))))", ())),

        ("computed head S1f: computed add-atom evaluates all args -> [(3)]",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nAddAtom"), sym_builtin("nAdd")]), "s", expr([sym_builtin("nAdd"), vint(1), vint(2)])]), ["u1"], "u1"),
         ], expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), "s"])])),
         ("complete", ["(3)"]),
         ([], "(let* (($s (new-space)) ($_ ((if true add-atom +) $s (+ 1 2)))) (collapse (get-atoms $s)))", ())),

        ("computed head S1f': computed remove-atom evaluates all args -> [(r true ((+ 1 2)))]",
         [], w_empty,
         a_let_star([
             (expr([sym_builtin("nNewSpace")]), ["s"], "s"),
             (expr([sym_builtin("nAddAtom"), "s", vint(3)]), ["u1"], "u1"),
             (expr([sym_builtin("nAddAtom"), "s", expr([sym_builtin("nAdd"), vint(1), vint(2)])]), ["u2"], "u2"),
             (expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nRemoveAtom"), sym_builtin("nAdd")]), "s", expr([sym_builtin("nAdd"), vint(1), vint(2)])]), ["rem"], "rem"),
         ], expr([sym_user("r"), "rem", expr([sym_builtin("nCollapse"), expr([sym_builtin("nGetAtoms"), "s"])])])),
         ("complete", ["(r true ((+ 1 2)))"]),
         ([], "(let* (($s (new-space)) ($_1 (add-atom $s 3)) ($_2 (add-atom $s (+ 1 2))) ($r ((if true remove-atom +) $s (+ 1 2)))) (r $r (collapse (get-atoms $s))))", ())),

        ("computed head wrong arity faults: superpose(1, 2) & empty(1) -> errInvalidArgs",
         [], w_empty,
         expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nSuperpose"), sym_builtin("nAdd")]), vint(1), vint(2)]),
         ("fault", "errInvalidArgs"),
         None),

        ("computed head empty wrong arity fault: ((if true empty +) 1) -> errInvalidArgs",
         [], w_empty,
         expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_builtin("nEmpty"), sym_builtin("nAdd")]), vint(1)]),
         ("fault", "errInvalidArgs"),
         None),

        # 19. S2: User function arity checking BEFORE evalArgs, vs pattern miss & variadic definitions
        ("user fn arity: (= (f1 a) 1) pattern miss (f1 b) -> []",
         def_f1, w_empty, expr([sym_user("f1"), sym_user("b")]),
         ("complete", []),
         (["(= (f1 a) 1)"], "(f1 b)", ())),

        ("user fn arity: (= (f1 a) 1) wrong arity (f1 a b) -> errArity",
         def_f1, w_empty, expr([sym_user("f1"), sym_user("a"), sym_user("b")]),
         ("fault", "errArity"),
         None),

        ("user fn arity S2c: checked BEFORE evalArgs: (f1 (empty) 2) -> errArity (not ())",
         def_f1, w_empty, expr([sym_user("f1"), expr([sym_builtin("nEmpty")]), vint(2)]),
         ("fault", "errArity"),
         None),

        ("user fn arity S2c computed head: ((if true f1 foo) (empty) 2) -> errArity",
         def_f1, w_empty,
         expr([expr([sym_builtin("nIf"), sym_builtin("nTrue"), sym_user("f1"), sym_user("foo")]), expr([sym_builtin("nEmpty")]), vint(2)]),
         ("fault", "errArity"),
         None),

        ("user fn variadic: (= (g1 $x) 1) (= (g1 $x $y) 2) -> [(r 1 2)]",
         def_g1, w_empty,
         expr([sym_user("r"), expr([sym_user("g1"), sym_user("a")]), expr([sym_user("g1"), sym_user("a"), sym_user("b")])]),
         ("complete", ["(r 1 2)"]),
         (["(= (g1 $x) 1)", "(= (g1 $x $y) 2)"], "(r (g1 a) (g1 a b))", ())),

        ("user fn variadic wrong arity: (g1 a b c) -> errArity",
         def_g1, w_empty, expr([sym_user("g1"), sym_user("a"), sym_user("b"), sym_user("c")]),
         ("fault", "errArity"),
         None),

        # 20. Tracked case + value-call wCatch interleaving & errTestFailed propagation
        ("value-call tracked case tail: (let $f tcase ($f 1)) -> [ok]",
         def_tcase, w_empty,
         a_let(sym_user("tcase"), bind("f", rule("f", body(expr(["f", vint(1)]))))),
         ("complete", ["ok"]),
         (["(= (tcase $x) (case $x ((1 ok) (Empty fallback))))"], "(let $f tcase ($f 1))", ())),

        ("value-call tracked case non-tail: (let $f tcase2 ($f 1)) -> [(pair ok 99)]",
         def_tcase2, w_empty,
         a_let(sym_user("tcase2"), bind("f", rule("f", body(expr(["f", vint(1)]))))),
         ("complete", ["(pair ok 99)"]),
         (["(= (tcase2 $x) (pair (case $x ((1 ok) (Empty fallback))) 99))"], "(let $f tcase2 ($f 1))", ())),

        ("value-call tracked case catches inner error into Empty arm -> [(r fallback ok)]",
         def_tcase_err, w_empty,
         a_let(sym_user("tcase_err"), bind("f", rule("f", body(expr([
             sym_user("r"), expr(["f", vstr("s")]), expr(["f", vint(1)]),
         ]))))),
         ("complete", ["(r fallback ok)"]),
         (["(= (tcase_err $x) (case (+ $x 1) ((2 ok) (Empty fallback))))"],
          "(let $f tcase_err (r ($f \"s\") ($f 1)))", ())),

        ("value-call tracked case does not catch outer caller fault -> errInvalidArgs",
         def_tcase, w_empty,
         a_let(sym_user("tcase"), bind("f", rule("f", body(expr([sym_builtin("nAdd"), expr(["f", vint(1)]), vstr("s")]))))),
         ("fault", "errInvalidArgs"),
         None),

        ("value-call propagates errTestFailed (single & nested wCatch) -> errTestFailed",
         def_tf, w_empty,
         a_let(sym_user("outer"), bind("h", rule("h", body(expr(["h", sym_user("tf")]))))),
         ("fault", "errTestFailed"),
         None),

        # 21. Nested aLit stripping inside eval (direct & value-called)
        ("eval strips nested aLit in compound arg: (let $x (quote (+ 1 2)) (eval (pair $x (+ 3 4)))) -> [(pair 3 7)]",
         [], w_empty,
         a_let(
             expr([sym_builtin("nQuote"), expr([sym_builtin("nAdd"), vint(1), vint(2)])]),
             bind("x", rule("x", body(expr([
                 sym_builtin("nEval"),
                 expr([sym_user("pair"), "x", expr([sym_builtin("nAdd"), vint(3), vint(4)])]),
             ])))),
         ),
         ("complete", ["(pair 3 7)"]),
         ([], "(let $x (quote (+ 1 2)) (eval (pair $x (+ 3 4))))", ())),

        ("eval strips nested aLit from user param: (= (f $x) (eval (+ $x 1))) on (quote (+ 10 20)) -> [31]",
         def_eval_plus1, w_empty,
         expr([sym_user("f"), expr([sym_builtin("nQuote"), expr([sym_builtin("nAdd"), vint(10), vint(20)])])]),
         ("complete", ["31"]),
         (["(= (f $x) (eval (+ $x 1)))"], "(f (quote (+ 10 20)))", ())),

        ("eval via value call strips aLit: (let $f eval ($f (quote (+ 1 2)))) -> [3]",
         [], w_empty,
         a_let(sym_builtin("nEval"), bind("f", rule("f", body(expr(["f", expr([sym_builtin("nQuote"), expr([sym_builtin("nAdd"), vint(1), vint(2)])])]))))),
         ("complete", ["3"]),
         ([], "(let $f eval ($f (quote (+ 1 2))))", ())),

        # 22. Total antisymmetric sort-atom / msort order (builtins, user syms, (), ints, strs, exprs)
        ("sort-atom total order across builtins, user syms, (), ints, strs, exprs",
         [], w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nSortAtom"), expr([sym_builtin("nTrue"), sym_builtin("nFalse")])]),
             expr([sym_builtin("nSortAtom"), expr([
                 sym_user("!"), sym_user("A"), sym_user("a"), sym_user("~"), expr([]),
                 sym_builtin("nAdd"), sym_builtin("nSub"), sym_builtin("nTrue"), sym_builtin("nFalse"), sym_user("z"),
             ])]),
             expr([sym_builtin("nSortAtom"), expr([
                 expr([sym_user("a"), vint(2)]), vstr("z"), vint(3), sym_user("b"),
                 vint(-1), vstr("a"), expr([]), expr([sym_user("a"), vint(1)]), sym_user("a"),
             ])]),
             expr([sym_builtin("nMsort"), expr([sym_user("trust"), sym_builtin("nTrue"), sym_user("tree")])]),
         ]),
         ("complete", ['(r (false true) (() ! + - A a false true z ~) (-1 3 "a" "z" () a b (a 1) (a 2)) (tree true trust))']),
         ([], '(r (sort-atom (true false)) (sort-atom (! A a ~ () + - true false z)) (sort-atom ((a 2) "z" 3 b -1 "a" () (a 1) a)) (msort (trust true tree)))', ())),

        # 23. Raw quoted special forms as data and under eval
        ("raw quoted let: car-atom yields let; eval of raw let/let*/case/match evaluates",
         [], w_edges,
         expr([
             sym_user("r"),
             expr([sym_builtin("nCarAtom"), expr([sym_builtin("nQuote"), expr([sym_builtin("nLet"), sym_user("p"), vint(1), sym_user("p")])])]),
             expr([sym_builtin("nEval"), expr([sym_builtin("nLet"), vint(1), vint(1), vint(42)])]),
             expr([sym_builtin("nEval"), expr([sym_builtin("nCase"), expr([sym_builtin("nEmpty")]), expr([expr([sym_builtin("nEmptySym"), sym_user("fb")])])])]),
         ]),
         ("complete", ["(r let 42 fb)"]),
         ([], "(r (car-atom (quote (let p 1 p))) (eval (let 1 1 42)) (eval (case (empty) ((Empty fb)))))", ())),

        # 24. Partial application values on size-atom, car-atom, cdr-atom, decons-atom
        ("partial value on size-atom / car-atom / cdr-atom / decons-atom",
         def_add2, w_empty,
         expr([
             sym_user("r"),
             expr([sym_builtin("nSizeAtom"), expr([sym_user("add2"), vint(1)])]),
             expr([sym_builtin("nCarAtom"), expr([sym_user("add2"), vint(1)])]),
             expr([sym_builtin("nCdrAtom"), expr([sym_user("add2"), vint(1)])]),
             expr([sym_builtin("nCollapse"), expr([sym_builtin("nDeconsAtom"), expr([sym_user("add2"), vint(1)])])]),
         ]),
         ("complete", ["(r () () () ())"]),
         (["(= (add2 $x $y) (+ $x $y))"],
          "(r (size-atom (add2 1)) (car-atom (add2 1)) (cdr-atom (add2 1)) (collapse (decons-atom (add2 1))))", ())),

        # 25. unique preserves distinct fresh & open vars while deduplicating ground values
        ("unique keeps distinct (fresh) answers & freshens outer open vars",
         def_fresh, w_empty,
         expr([
             sym_user("r"),
             a_let(
                 expr([sym_builtin("nCollapse"), expr([sym_builtin("nUnique"), expr([sym_builtin("nSuperpose"), expr([expr([sym_user("fresh")]), expr([sym_user("fresh")])])])])]),
                 bind("a", bind("b", rule(expr(["a", "b"]), body(expr([sym_builtin("nEq"), "a", "b"]))))),
             ),
             a_let(
                 expr([sym_user("fresh")]),
                 bind("x", rule("x", body(a_let(
                     expr([sym_builtin("nCollapse"), expr([sym_builtin("nUnique"), expr([sym_builtin("nSuperpose"), expr(["x", vint(1), "x", vint(1)])])])]),
                     bind("a", bind("b", bind("c", rule(expr(["a", "b", "c"]), body(expr([
                         sym_user("u"), "b", expr([sym_builtin("nEq"), "a", "c"]), expr([sym_builtin("nEq"), "a", "x"]),
                     ])))))),
                 )))),
             ),
             a_let(
                 expr([sym_user("fresh")]),
                 bind("x", rule("x", body(a_let(
                     expr([sym_builtin("nUnique"), expr([sym_builtin("nSuperpose"), expr(["x"])])]),
                     bind("y", rule("y", body(a_let("x", rule(vint(42), body(expr([sym_builtin("nEq"), "y", vint(42)]))))))),
                 )))),
             ),
         ]),
         ("complete", ["(r false (u 1 false false) false)"]),
         (["(= (fresh) $y)"],
          "(r (let ($a $b) (collapse (unique (superpose ((fresh) (fresh))))) (== $a $b)) (let $x (fresh) (let ($a $b $c) (collapse (unique (superpose ($x 1 $x 1)))) (u $b (== $a $c) (== $a $x)))) (let $x (fresh) (let $y (unique (superpose ($x))) (let 42 $x (== $y 42)))))",
          ())),
    ]

    total_run_ms = 0.0
    total_replay_ms = 0.0
    total_ev = 0
    max_proof = 0
    diff_checked = 0

    for name, defs, w, qterm, expected, diff_spec in tests:
        q = f"(derive runQuery {mk_prog(defs)} {w} {qterm} (shared))"
        lines, dt_ms = run_tcalc(binary, petta_prog, q, budget=40000000)
        total_run_ms += dt_ms
        ans_lines = [l for l in lines if l.startswith("(answer ")]
        der_lines = [l for l in lines if l.startswith("(derivation ")]
        q_lines = [l for l in lines if l.startswith("(queried ")]
        assert q_lines == ["(queried runQuery answered)"], (name, q_lines, lines[-3:])
        assert len(ans_lines) == 1 and len(der_lines) == 1, (name, len(ans_lines), len(der_lines))

        outcome = dec_shared_outcome(ans_lines[0], der_lines[0])
        ev = outcome[-1]
        total_ev += ev

        if expected[0] == "complete":
            assert outcome[0] == "complete", (name, outcome)
            got_vals = [a[1] for a in outcome[1] if a[0] == "val"]
            assert len(got_vals) == len(outcome[1]) and got_vals == expected[1], (name, expected[1], outcome[1])
        elif expected[0] == "complete_log":
            assert outcome[0] == "complete", (name, outcome)
            got_vals = [a[1] for a in outcome[1] if a[0] == "val"]
            got_log = [a[1] for a in outcome[2] if a[0] == "val"]
            assert got_vals == expected[1] and got_log == expected[2], (name, expected, got_vals, got_log)
        elif expected[0] == "complete_fresh_log":
            assert outcome[0] == "complete", (name, outcome)
            got_vals = [a[1] for a in outcome[1] if a[0] == "val"]
            assert got_vals == expected[1] and len(outcome[2]) == 1, (name, expected, outcome)
            log0 = outcome[2][0]
            assert log0[0] == "fresh" and log0[2][0] == "val" and log0[2][1].startswith("$"), (name, log0)
        elif expected[0] == "fresh_var":
            assert outcome[0] == "complete" and len(outcome[1]) == 1, (name, outcome)
            ans0 = outcome[1][0]
            assert ans0[0] == "fresh" and ans0[2][0] == "val" and ans0[2][1].startswith("$"), (name, ans0)
        elif expected[0] == "fresh_vars":
            assert outcome[0] == "complete" and len(outcome[1]) == expected[1], (name, outcome)
            for ans_i in outcome[1]:
                assert ans_i[0] == "fresh" and ans_i[2][0] == "val" and ans_i[2][1].startswith("$"), (name, ans_i)
        elif expected[0] == "fault":
            assert outcome[0] == "fault" and outcome[1] == expected[1], (name, expected, outcome)

        # Replay-check every single derivation!
        rms, plen = replay_check(binary, petta_prog, der_lines[0], budget=5000000)
        total_replay_ms += rms
        max_proof = max(max_proof, plen)

        # Differential check against CeTTa --lang petta where concrete!
        diff_tag = ""
        if diff_spec is not None:
            setup_forms, petta_q, imports = diff_spec
            petta_ans = run_cetta_petta(binary, setup_forms, petta_q, imports=imports)
            ho_collapsed = "(" + " ".join(expected[1]) + ")"
            assert petta_ans == ho_collapsed, (name, "CeTTa petta=", petta_ans, "PeTTaHO=", ho_collapsed)
            diff_checked += 1
            diff_tag = " [diff=OK]"

        print(f"  OK {name:<82} {dt_ms:5.1f}ms  steps={ev:4d}  replay={rms:5.1f}ms  proof={plen:6d}B{diff_tag}")

    print(
        f"PASS PeTTaHO: {len(tests)} checks ({total_run_ms:.1f}ms, steps={total_ev}), "
        f"{len(tests)} shared replays checked ({total_replay_ms:.1f}ms, max_proof={max_proof}B), "
        f"{diff_checked} differential checks vs CeTTa --lang petta"
    )


def test_petta_ho_two_way(binary: Path, petta_prog: str):
    """Two-way unification, backward app, relational suite (B01-B14), occurs check, and backtracking."""
    w_empty = mk_world()
    v = lambda name: f'("var" {name})'

    def_f = [(uname("f"), rule(expr([sym_user("a")]), body(sym_user("one"))))]
    def_same = [(uname("same"), bind("x", rule(expr(["x", "x"]), body(sym_user("yes")))))]
    def_edge = [
        (uname("edge"), rule(expr([sym_user("a"), sym_user("b")]), body(sym_user("ok")))),
        (uname("edge"), rule(expr([sym_user("b"), sym_user("c")]), body(sym_user("ok")))),
        (uname("edge"), rule(expr([sym_user("c"), sym_user("c")]), body(sym_user("ok")))),
    ]
    def_fg = [
        (uname("f"), rule(expr([sym_user("a")]), body(sym_user("one")))),
        (uname("g"), rule(expr([sym_user("a")]), body(sym_user("alpha")))),
        (uname("g"), rule(expr([sym_user("b")]), body(sym_user("beta")))),
    ]
    def_f2g = [
        (uname("f2"), rule(expr([sym_user("a")]), body(sym_user("one")))),
        (uname("f2"), rule(expr([sym_user("b")]), body(sym_user("two")))),
        (uname("g"), rule(expr([sym_user("a")]), body(sym_user("alpha")))),
        (uname("g"), rule(expr([sym_user("b")]), body(sym_user("beta")))),
    ]
    def_const = [(uname("const"), bind("x", rule(expr(["x"]), body(sym_user("ok")))))]
    def_add2 = [(uname("add2"), bind("x", bind("y", rule(expr(["x", "y"]), body(expr([sym_builtin("nAdd"), "x", "y"]))))))]
    def_fresh = [(uname("fresh"), rule(expr([]), body_fresh("y", body(v("y")))))]
    def_eq2 = [(uname("eq2"), bind("x", rule(expr(["x", "x"]), body(sym_user("ok")))))]

    # Relational append on explicit consCell / nil (matching Suite B) and on PeTTa native lists () / cons
    def_app_cons = [
        (uname("app"), bind("ys", rule(expr([sym_user("nil"), "ys"]), body("ys")))),
        (uname("app"), bind("x", bind("xs", bind("ys", rule(
            expr([cons_cell("x", "xs"), "ys"]),
            body(expr([sym_builtin("nCons"), "x", expr([sym_user("app"), "xs", "ys"])])),
        ))))),
    ]
    def_app_list = [
        (uname("app"), bind("ys", rule(expr([expr([]), "ys"]), body("ys")))),
        (uname("app"), bind("x", bind("xs", bind("ys", rule(
            expr([cons_cell("x", "xs"), "ys"]),
            body(expr([sym_builtin("nCons"), "x", expr([sym_user("app"), "xs", "ys"])])),
        ))))),
    ]

    def mk_cons_list(elems):
        res = sym_user("nil")
        for x in reversed(elems):
            res = cons_cell(x, res)
        return res

    w_edge_schema = mk_world([
        item_bind("p", item(expr([sym_user("edge"), v("p"), sym_user("c")]))),
    ])

    ab_cons = mk_cons_list([sym_user("a"), sym_user("b")])
    a_cons = mk_cons_list([sym_user("a")])
    b_cons = mk_cons_list([sym_user("b")])
    abab_cons = mk_cons_list([sym_user("a"), sym_user("b"), sym_user("a"), sym_user("b")])
    abc_cons = mk_cons_list([sym_user("a"), sym_user("b"), sym_user("c")])

    # Each entry: (name, defs, world, query_body, expected_vals, diff_spec)
    cases = [
        # Core two-way unification + Suite B (B01-B14)
        ("B01 twoWayF: (= (f a) one) on (let $r (f $x) (pair $x $r))",
         def_f, w_empty,
         body_fresh("x", body(a_let(expr([sym_user("f"), v("x")]), bind("r", rule("r", body(expr([sym_user("pair"), v("x"), "r"]))))))),
         ["(pair a one)"],
         (["(= (f a) one)"], "(let $r (f $x) (pair $x $r))", ())),

        ("B02 twoWaySame: (= (same $x $x) yes) on (let $r (same $u b) (pair $u $r))",
         def_same, w_empty,
         body_fresh("u", body(a_let(expr([sym_user("same"), v("u"), sym_user("b")]), bind("r", rule("r", body(expr([sym_user("pair"), v("u"), "r"]))))))),
         ["(pair b yes)"],
         (["(= (same $x $x) yes)"], "(let $r (same $u b) (pair $u $r))", ())),

        ("twoWayEdge (stored schema): (edge $p c) matched by (edge $z $z) -> [c]",
         [], w_edge_schema,
         body(a_match(sym_builtin("nSelf"), bind("z", rule(expr([sym_user("edge"), "z", "z"]), body("z"))))),
         ["c"],
         (["(edge $p c)"], "(match &self (edge $z $z) $z)", ())),

        ("B03 2-way relation multi: (edge $p c) -> [(pair b ok), (pair c ok)]",
         def_edge, w_empty,
         body_fresh("p", body(a_let(expr([sym_user("edge"), v("p"), sym_user("c")]), bind("r", rule("r", body(expr([sym_user("pair"), v("p"), "r"]))))))),
         ["(pair b ok)", "(pair c ok)"],
         (["(= (edge a b) ok)", "(= (edge b c) ok)", "(= (edge c c) ok)"], "(let $r (edge $p c) (pair $p $r))", ())),

        ("B04 2-way relation self-loop: (edge $z $z) -> [(pair c ok)]",
         def_edge, w_empty,
         body_fresh("z", body(a_let(expr([sym_user("edge"), v("z"), v("z")]), bind("r", rule("r", body(expr([sym_user("pair"), v("z"), "r"]))))))),
         ["(pair c ok)"],
         (["(= (edge a b) ok)", "(= (edge b c) ok)", "(= (edge c c) ok)"], "(let $r (edge $z $z) (pair $z $r))", ())),

        ("B05 backward app suffix: app([a], $ys) = [a, b]",
         def_app_cons, w_empty,
         body_fresh("ys", body(a_let(expr([sym_user("app"), a_cons, v("ys")]), rule(ab_cons, body(v("ys")))))),
         ["(cons b nil)"],
         (["(= (app nil $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (cons a (cons b nil)) (app (cons a nil) $ys) $ys)", ())),

        ("B06 backward app prefix: app($xs, [b]) = [a, b]",
         def_app_cons, w_empty,
         body_fresh("xs", body(a_let(expr([sym_user("app"), v("xs"), b_cons]), rule(ab_cons, body(v("xs")))))),
         ["(cons a nil)"],
         (["(= (app nil $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (cons a (cons b nil)) (app $xs (cons b nil)) $xs)", ())),

        ("B07 backward app all splits (ordered DFS): app($xs, $ys) = [a, b]",
         def_app_cons, w_empty,
         body_fresh("xs", body_fresh("ys", body(a_let(expr([sym_user("app"), v("xs"), v("ys")]), rule(ab_cons, body(expr([sym_user("pair"), v("xs"), v("ys")]))))))),
         ["(pair nil (cons a (cons b nil)))", "(pair (cons a nil) (cons b nil))", "(pair (cons a (cons b nil)) nil)"],
         (["(= (app nil $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (cons a (cons b nil)) (app $xs $ys) (pair $xs $ys))", ())),

        ("B07-list backward app on native PeTTa lists () / cons: app($xs, $ys) = (a b)",
         def_app_list, w_empty,
         body_fresh("xs", body_fresh("ys", body(a_let(expr([sym_user("app"), v("xs"), v("ys")]), rule(expr([sym_user("a"), sym_user("b")]), body(expr([v("xs"), v("ys")]))))))),
         ["(() (a b))", "((a) (b))", "((a b) ())"],
         (["(= (app () $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (a b) (app $xs $ys) ($xs $ys))", ())),

        ("B08 shared unknown across later code: f($x) then g($x)",
         def_fg, w_empty,
         body_fresh("x", body(a_let_star([
             (expr([sym_user("f"), v("x")]), ["r"], "r"),
             (expr([sym_user("g"), v("x")]), ["y"], "y"),
         ], expr([sym_user("pair"), "r", "y"])))),
         ["(pair one alpha)"],
         (["(= (f a) one)", "(= (g a) alpha)", "(= (g b) beta)"], "(let* (($r (f $x)) ($y (g $x))) (pair $r $y))", ())),

        ("B09 branching shared unknown: f2($x) -> a|b, then g($x)",
         def_f2g, w_empty,
         body_fresh("x", body(a_let_star([
             (expr([sym_user("f2"), v("x")]), ["r"], "r"),
             (expr([sym_user("g"), v("x")]), ["y"], "y"),
         ], expr([sym_user("pair"), "r", "y"])))),
         ["(pair one alpha)", "(pair two beta)"],
         (["(= (f2 a) one)", "(= (f2 b) two)", "(= (g a) alpha)", "(= (g b) beta)"], "(let* (($r (f2 $x)) ($y (g $x))) (pair $r $y))", ())),

        ("B10 Cartesian: (pair (superpose (a b)) (superpose (1 2)))",
         [], w_empty,
         body(expr([sym_user("pair"), expr([sym_builtin("nSuperpose"), expr([sym_user("a"), sym_user("b")])]),
                    expr([sym_builtin("nSuperpose"), expr([vint(1), vint(2)])])])),
         ["(pair a 1)", "(pair a 2)", "(pair b 1)", "(pair b 2)"],
         ([], "(pair (superpose (a b)) (superpose (1 2)))", ())),

        ("B11 2-way nonlinear app hit: app($x, $x) = [a, b, a, b]",
         def_app_cons, w_empty,
         body_fresh("x", body(a_let(expr([sym_user("app"), v("x"), v("x")]), rule(abab_cons, body(v("x")))))),
         ["(cons a (cons b nil))"],
         (["(= (app nil $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (cons a (cons b (cons a (cons b nil)))) (app $x $x) $x)", ())),

        ("B12 2-way nonlinear app miss: app($x, $x) = [a, b, c]",
         def_app_cons, w_empty,
         body_fresh("x", body(a_let(expr([sym_user("app"), v("x"), v("x")]), rule(abc_cons, body(v("x")))))),
         [],
         (["(= (app nil $ys) $ys)", "(= (app (cons $x $xs) $ys) (cons $x (app $xs $ys)))"],
          "(let (cons a (cons b (cons c nil))) (app $x $x) $x)", ())),

        ("B13 unused unknown arg: (= (const $x) ok) on (const $u)",
         def_const, w_empty,
         body_fresh("u", body(expr([sym_user("const"), v("u")]))),
         ["ok"],
         (["(= (const $x) ok)"], "(const $u)", ())),

        ("B14 multi-arg superpose: (add2 (superpose (1 2)) (superpose (10 20)))",
         def_add2, w_empty,
         body(expr([sym_user("add2"), expr([sym_builtin("nSuperpose"), expr([vint(1), vint(2)])]),
                    expr([sym_builtin("nSuperpose"), expr([vint(10), vint(20)])])])),
         ["11", "21", "12", "22"],
         (["(= (add2 $x $y) (+ $x $y))"], "(add2 (superpose (1 2)) (superpose (10 20)))", ())),

        # Occurs check, backtracking vs DFS World, case unification, and outer-var collapse freshening
        ("occurs check direct: (let $x (f $x) $x) -> []",
         [], w_empty,
         body_fresh("x", body(a_let(expr([sym_user("f"), v("x")]), rule(v("x"), body(v("x")))))),
         [],
         ([], "(let $x (f $x) $x)", ())),

        ("occurs check mutual: (let ($x $y) ((f $y) (g $x)) ($x $y)) -> []",
         [], w_empty,
         body_fresh("x", body_fresh("y", body(a_let(
             expr([expr([sym_user("f"), v("y")]), expr([sym_user("g"), v("x")])]),
             rule(expr([v("x"), v("y")]), body(expr([v("x"), v("y")]))),
         )))),
         [],
         ([], "(let ($x $y) ((f $y) (g $x)) ($x $y))", ())),

        ("occurs check in user eq: (= (eq2 $x $x) ok) on (eq2 $a (f $a)) -> []",
         def_eq2, w_empty,
         body_fresh("a", body(expr([sym_user("eq2"), v("a"), expr([sym_user("f"), v("a")])]))),
         [],
         (["(= (eq2 $x $x) ok)"], "(eq2 $a (f $a))", ())),

        ("backtracking Bindings vs DFS World threading across superpose",
         def_fresh, w_empty,
         body(a_let(
             expr([sym_user("fresh")]),
             bind("x", rule("x", body(a_let(
                 expr([sym_builtin("nCollapse"), expr([sym_builtin("nSuperpose"), expr([
                     a_let("x", rule(sym_user("a"), body(a_let(expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("saw"), "x"])]), bind("u1", rule("u1", body("x"))))))),
                     a_let("x", rule(sym_user("b"), body(a_let(expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("saw"), "x"])]), bind("u2", rule("u2", body("x"))))))),
                 ])])]),
                 bind("r1", rule("r1", body(expr([
                     sym_user("res"), "r1",
                     expr([sym_builtin("nCollapse"), a_match(sym_builtin("nSelf"), bind("v", rule(expr([sym_user("saw"), "v"]), body("v"))))]),
                 ])))),
             )))),
         )),
         ["(res (a b) (a b))"],
         (["(= (fresh) $y)"],
          "(let $x (fresh) (let $r1 (collapse (superpose ((let a $x (let $_ (add-atom &self (saw $x)) $x)) (let b $x (let $_ (add-atom &self (saw $x)) $x))))) (res $r1 (collapse (match &self (saw $v) $v)))))",
          ())),

        ("stored fresh var remains closed after later binding of same var",
         def_fresh, w_empty,
         body(a_let_star([
             (expr([sym_user("fresh")]), ["x"], "x"),
             (expr([sym_builtin("nAddAtom"), sym_builtin("nSelf"), expr([sym_user("tag"), "x"])]), ["u1"], "u1"),
             ("x", [], vint(1)),
         ], a_match(sym_builtin("nSelf"), bind("y", rule(expr([sym_user("tag"), "y"]), body(expr([sym_user("r"), "x", expr([sym_builtin("nEq"), "x", "y"])]))))))),
         ["(r 1 false)"],
         (["(= (fresh) $y)"],
          "(let* (($x (fresh)) ($_ (add-atom &self (tag $x))) (1 $x)) (match &self (tag $y) (r $x (== $x $y))))",
          ())),

        ("case two-way unify + clean backtracking across failed arm",
         [], w_empty,
         body_fresh("u", body(a_case(expr([sym_user("pair"), v("u"), vint(2)]), [
             rule(expr([sym_user("pair"), sym_user("a"), vint(1)]), body(expr([sym_user("arm1"), v("u")]))),
             rule(expr([sym_user("pair"), sym_user("b"), vint(2)]), body(expr([sym_user("arm2"), v("u")]))),
         ]))),
         ["(arm2 b)"],
         ([], "(case (pair $u 2) (((pair a 1) (arm1 $u)) ((pair b 2) (arm2 $u))))", ())),

        ("collapse freshens outer unbound vars per answer (Prolog findall)",
         def_fresh, w_empty,
         body(a_let(
             expr([sym_user("fresh")]),
             bind("x", rule("x", body(a_let(
                 expr([sym_builtin("nCollapse"), expr([sym_builtin("nSuperpose"), expr(["x", "x"])])]),
                 bind("a", bind("b", rule(expr(["a", "b"]), body(expr([sym_user("r"), expr([sym_builtin("nEq"), "a", "b"]), expr([sym_builtin("nEq"), "a", "x"])]))))),
             )))),
         )),
         ["(r false false)"],
         (["(= (fresh) $y)"], "(let $x (fresh) (let ($a $b) (collapse (superpose ($x $x))) (r (== $a $b) (== $a $x))))", ())),
    ]

    total_run_ms, total_replay_ms, total_ev, max_proof, diff_checked = 0.0, 0.0, 0, 0, 0
    for name, defs, w, qbody, want_vals, diff_spec in cases:
        q = f"(derive runQueryBody {mk_prog(defs)} {w} {qbody} (shared))"
        lines, dt_ms = run_tcalc(binary, petta_prog, q, budget=40000000)
        total_run_ms += dt_ms
        ans_lines = [l for l in lines if l.startswith("(answer ")]
        der_lines = [l for l in lines if l.startswith("(derivation ")]
        q_lines = [l for l in lines if l.startswith("(queried ")]
        assert q_lines == ["(queried runQueryBody answered)"], (name, q_lines, lines[-3:])
        assert len(ans_lines) == 1 and len(der_lines) == 1, (name, len(ans_lines), len(der_lines))

        outcome = dec_shared_outcome(ans_lines[0], der_lines[0])
        ev = outcome[-1]
        total_ev += ev
        assert outcome[0] == "complete", (name, outcome)
        got_vals = [a[1] for a in outcome[1] if a[0] == "val"]
        assert len(got_vals) == len(outcome[1]) and got_vals == want_vals, (name, want_vals, outcome[1])

        rms, plen = replay_check(binary, petta_prog, der_lines[0], budget=5000000)
        total_replay_ms += rms
        max_proof = max(max_proof, plen)

        diff_tag = ""
        if diff_spec is not None:
            setup_forms, petta_q, imports = diff_spec
            petta_ans = run_cetta_petta(binary, setup_forms, petta_q, imports=imports)
            ho_collapsed = "(" + " ".join(want_vals) + ")"
            assert petta_ans == ho_collapsed, (name, "CeTTa petta=", petta_ans, "PeTTaHO=", ho_collapsed)
            diff_checked += 1
            diff_tag = " [diff=OK]"

        print(f"  OK {name:<82} {dt_ms:5.1f}ms  steps={ev:4d}  replay={rms:5.1f}ms  proof={plen:6d}B{diff_tag}")

    print(
        f"PASS PeTTaHO (two-way + relational + occurs + backtrack): {len(cases)} checks ({total_run_ms:.1f}ms, steps={total_ev}), "
        f"{len(cases)} shared replays checked ({total_replay_ms:.1f}ms, max_proof={max_proof}B), "
        f"{diff_checked} differential checks vs CeTTa --lang petta"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    parser.add_argument("--compiler-root", type=Path, default=ROOT, help="root containing lib/tcalc_gslt_transform.metta")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler_root = args.compiler_root.resolve(strict=True)

    compiled = {}
    for stem in ("BinArithText", "HOClause", "PeTTaHO"):
        src = HO_DIR / f"{stem}.module"
        out = work / f"{stem}.tcalc"
        rules, frames, dt_ms, text = compile_module(binary, src, out, work, compiler_root=compiler_root)
        compiled[stem] = text
        print(f"COMPILED {stem}.module: {rules} rules, {frames} frames, {len(text)}B in {dt_ms:.1f}ms")

    test_bin_arith_text(binary, compiled["BinArithText"])
    test_ho_clause(binary, compiled["HOClause"])
    test_petta_ho(binary, compiled["PeTTaHO"])
    test_petta_ho_two_way(binary, compiled["PeTTaHO"])

    print("ALL PeTTa-on-HO-Transform CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
