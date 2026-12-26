#!/usr/bin/env python3
"""Compile and verify the 4-rule RhoCost.module against native rhocalc --profile cost."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


ROOT = Path(__file__).resolve().parents[2]
LIB_TRANSFORM = ROOT / "lib/tcalc_gslt_transform.metta"
RHO_COST_MODULE = ROOT / "tests/tcalc/modules/gslt/RhoCost.module"
COST_RUN_DIR = ROOT / "tests/rhocalc_cost_run"
COST_EXAMPLES_DIR = ROOT / "examples/rho/cost"

QUOTE_DROP_CASES = {
    "name_equivalence_quote_drop.rho",
    "name_equivalence_wrong_purse.rho",
    "quote_drop_binds_bare_name.rho",
}

REFUSAL_UNBOUND_REST = (
    "a collection remainder in an inference must be bound by a conclusion input or a premise output"
)
REFUSAL_PROOF_REST = "a collection remainder cannot appear in a proof premise"
REFUSAL_SORT_REST = "a collection remainder cannot appear in an unformed sort expression"


def run_cmd(binary: Path, *args: object) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(binary), *(str(a) for a in args)],
        check=True,
        capture_output=True,
        text=True,
    )


# ---------------------------------------------------------------------------
# Canonical alpha-invariant Cost-Rho AST (no QuoteDrop collapse)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, order=True)
class SymSig:
    name: str


@dataclass(frozen=True, order=True)
class SigMul:
    items: Tuple[SymSig, ...]


@dataclass(frozen=True, order=True)
class SEmpty:
    pass


@dataclass(frozen=True, order=True)
class SCons:
    head: object  # SymSig | SigMul
    tail: object  # SEmpty | SCons


@dataclass(frozen=True, order=True)
class NSig:
    sig: object  # SymSig | SigMul


@dataclass(frozen=True, order=True)
class NBound:
    index: int


@dataclass(frozen=True, order=True)
class NQuote:
    term: object


@dataclass(frozen=True, order=True)
class PNil:
    pass


@dataclass(frozen=True, order=True)
class PPar:
    items: Tuple[object, ...]


@dataclass(frozen=True, order=True)
class PSend:
    chan: object
    payload: object


@dataclass(frozen=True, order=True)
class PRecv:
    chan: object
    body: object


@dataclass(frozen=True, order=True)
class CNil:
    pass


@dataclass(frozen=True, order=True)
class CDrop:
    name: object


@dataclass(frozen=True, order=True)
class CSigned:
    proc: object
    sig: object


@dataclass(frozen=True, order=True)
class CPurse:
    chan: object
    stack: object


@dataclass(frozen=True, order=True)
class CPar:
    items: Tuple[object, ...]


def ast_key(node: object) -> Tuple:
    if isinstance(node, SymSig):
        return (0, node.name)
    if isinstance(node, SigMul):
        return (1, tuple(ast_key(x) for x in node.items))
    if isinstance(node, SEmpty):
        return (2,)
    if isinstance(node, SCons):
        return (3, ast_key(node.head), ast_key(node.tail))
    if isinstance(node, NSig):
        return (4, ast_key(node.sig))
    if isinstance(node, NBound):
        return (5, node.index)
    if isinstance(node, NQuote):
        return (6, ast_key(node.term))
    if isinstance(node, PNil):
        return (7,)
    if isinstance(node, PPar):
        return (8, tuple(ast_key(x) for x in node.items))
    if isinstance(node, PSend):
        return (9, ast_key(node.chan), ast_key(node.payload))
    if isinstance(node, PRecv):
        return (10, ast_key(node.chan), ast_key(node.body))
    if isinstance(node, CNil):
        return (11,)
    if isinstance(node, CDrop):
        return (12, ast_key(node.name))
    if isinstance(node, CSigned):
        return (13, ast_key(node.proc), ast_key(node.sig))
    if isinstance(node, CPurse):
        return (14, ast_key(node.chan), ast_key(node.stack))
    if isinstance(node, CPar):
        return (15, tuple(ast_key(x) for x in node.items))
    raise TypeError(f"unexpected AST node: {node!r}")


def mk_sigmul(items: Sequence[object]) -> object:
    flat: List[SymSig] = []
    for item in items:
        if isinstance(item, SymSig):
            flat.append(item)
        elif isinstance(item, SigMul):
            flat.extend(item.items)
        else:
            raise TypeError(f"expected Sig, got {item!r}")
    assert flat, "SigMul must be non-empty"
    flat.sort(key=ast_key)
    return flat[0] if len(flat) == 1 else SigMul(tuple(flat))


def mk_ppar(items: Sequence[object]) -> object:
    flat: List[object] = []
    for item in items:
        if isinstance(item, PNil):
            continue
        if isinstance(item, PPar):
            flat.extend(item.items)
        else:
            flat.append(item)
    if not flat:
        return PNil()
    flat.sort(key=ast_key)
    return flat[0] if len(flat) == 1 else PPar(tuple(flat))


def mk_cpar(items: Sequence[object]) -> object:
    flat: List[object] = []
    for item in items:
        if isinstance(item, CNil):
            continue
        if isinstance(item, CPar):
            flat.extend(item.items)
        else:
            flat.append(item)
    if not flat:
        return CNil()
    flat.sort(key=ast_key)
    return flat[0] if len(flat) == 1 else CPar(tuple(flat))


def mk_stack(sigs: Sequence[object]) -> object:
    st: object = SEmpty()
    for sig in reversed(sigs):
        st = SCons(sig, st)
    return st


# ---------------------------------------------------------------------------
# Generic S-expression reader (for .mrho, .metta, and .tcalc output)
# ---------------------------------------------------------------------------

def tokenize_sexpr(text: str, *, line_comment: str = ";") -> List[str]:
    tokens: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n":
            i += 1
            continue
        if line_comment and text.startswith(line_comment, i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        if c in "()":
            tokens.append(c)
            i += 1
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            tokens.append(text[i:j])
            i = j
            continue
        j = i
        while j < n and text[j] not in " \t\r\n()":
            if line_comment and text.startswith(line_comment, j):
                break
            j += 1
        tokens.append(text[i:j])
        i = j
    return tokens


def parse_sexprs(text: str, *, line_comment: str = ";") -> List[object]:
    tokens = tokenize_sexpr(text, line_comment=line_comment)
    pos = 0

    def parse_one() -> object:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("unexpected EOF in s-expression")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            items: List[object] = []
            while pos < len(tokens) and tokens[pos] != ")":
                items.append(parse_one())
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError("unclosed '(' in s-expression")
            pos += 1
            return items
        if tok == ")":
            raise ValueError("unexpected ')' in s-expression")
        pos += 1
        return tok

    out: List[object] = []
    while pos < len(tokens):
        out.append(parse_one())
    return out


# ---------------------------------------------------------------------------
# A program of rho with costs, read from its text (matching src/rhocalc_syntax.c)
# ---------------------------------------------------------------------------

def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_-:"


@dataclass(frozen=True)
class _RawVar:
    name: str
    bare: bool


@dataclass(frozen=True)
class _RawQuote:
    term: object


@dataclass(frozen=True)
class _RawDrop:
    name: object


@dataclass(frozen=True)
class _RawRecv:
    chan: object
    binder: str
    body: object


@dataclass(frozen=True)
class _RawSend:
    chan: object
    payload: object


@dataclass(frozen=True)
class _RawSigned:
    proc: object
    sig: object


@dataclass(frozen=True)
class _RawPurse:
    chan: object
    stack: object


@dataclass(frozen=True)
class _RawPPar:
    items: Tuple[object, ...]


@dataclass(frozen=True)
class _RawCPar:
    items: Tuple[object, ...]


class _RhoCostParser:
    def __init__(self, text: str) -> None:
        self.text = text
        self.pos = 0
        self.n = len(text)

    def skip_ws(self) -> None:
        while self.pos < self.n:
            c = self.text[self.pos]
            if c in " \t\r\n":
                self.pos += 1
            elif self.text.startswith("//", self.pos):
                while self.pos < self.n and self.text[self.pos] != "\n":
                    self.pos += 1
            else:
                break

    def peek(self, s: str) -> bool:
        self.skip_ws()
        return self.text.startswith(s, self.pos)

    def consume(self, s: str) -> bool:
        self.skip_ws()
        if self.text.startswith(s, self.pos):
            self.pos += len(s)
            return True
        return False

    def consume_keyword(self, kw: str) -> bool:
        self.skip_ws()
        if self.text.startswith(kw, self.pos):
            end = self.pos + len(kw)
            if end == self.n or not _is_ident_char(self.text[end]):
                self.pos = end
                return True
        return False

    def expect(self, s: str) -> None:
        if not self.consume(s):
            raise ValueError(f"expected {s!r} at {self.text[self.pos:self.pos + 24]!r}")

    def parse_ident(self) -> str:
        self.skip_ws()
        start = self.pos
        while self.pos < self.n and (self.text[self.pos].isalnum() or self.text[self.pos] in "_-"):
            self.pos += 1
        if self.pos == start:
            raise ValueError(f"expected identifier at {self.text[self.pos:self.pos + 24]!r}")
        return self.text[start:self.pos]

    def parse_sig(self) -> object:
        parts: List[object] = [SymSig(self.parse_ident())]
        while self.consume("*"):
            parts.append(SymSig(self.parse_ident()))
        return mk_sigmul(parts)

    def parse_name(self) -> object:
        self.skip_ws()
        if self.consume("@{"):
            inner = self.parse_term()
            self.expect("}")
            return _RawQuote(inner)
        if self.consume("$"):
            return _RawVar(self.parse_ident(), bare=False)
        first = self.parse_ident()
        if self.peek("*"):
            parts: List[object] = [SymSig(first)]
            while self.consume("*"):
                parts.append(SymSig(self.parse_ident()))
            return NSig(mk_sigmul(parts))
        return _RawVar(first, bare=True)

    def parse_stack(self) -> object:
        if self.consume("()"):
            return SEmpty()
        sig = self.parse_sig()
        self.expect(":")
        tail = self.parse_stack()
        return SCons(sig, tail)

    def parse_proc_atom(self) -> object:
        self.skip_ws()
        if self.consume("{"):
            inner = self.parse_proc()
            self.expect("}")
            return inner
        if self.consume_keyword("0"):
            return PNil()
        if self.consume_keyword("for"):
            self.expect("(")
            self.consume("$")
            binder = self.parse_ident()
            self.expect("<-")
            chan = self.parse_name()
            self.expect(")")
            self.expect("{")
            body = self.parse_term()
            self.expect("}")
            return _RawRecv(chan, binder, body)
        chan = self.parse_name()
        self.expect("!")
        self.expect("(")
        payload = self.parse_term()
        self.expect(")")
        return _RawSend(chan, payload)

    def parse_proc(self) -> object:
        items = [self.parse_proc_atom()]
        while self.consume("|"):
            items.append(self.parse_proc_atom())
        return items[0] if len(items) == 1 else _RawPPar(tuple(items))

    def parse_term_atom(self) -> object:
        self.skip_ws()
        if self.consume("()"):
            return CNil()
        if self.consume_keyword("purse"):
            chan = self.parse_name()
            self.expect("{")
            st = self.parse_stack()
            self.expect("}")
            return _RawPurse(chan, st)
        if self.consume("*"):
            return _RawDrop(self.parse_name())
        if self.consume("{"):
            proc = self.parse_proc()
            self.expect("}")
            sig = self.parse_sig()
            return _RawSigned(proc, sig)
        raise ValueError(f"expected cost term at {self.text[self.pos:self.pos + 24]!r}")

    def parse_term(self) -> object:
        items = [self.parse_term_atom()]
        while self.consume("|"):
            items.append(self.parse_term_atom())
        return items[0] if len(items) == 1 else _RawCPar(tuple(items))


def _raw_quote_is_single_drop(term: object) -> bool:
    """Mirror src/rhocalc_syntax.c:rho_quote_dropped_name without cancelling."""
    found: List[object] = []

    def walk(t: object) -> None:
        if len(found) > 1 or isinstance(t, CNil):
            return
        if isinstance(t, _RawCPar):
            for ch in t.items:
                walk(ch)
            return
        found.append(t)

    walk(term)
    return len(found) == 1 and isinstance(found[0], _RawDrop)


def _elaborate_raw(node: object, env: Tuple[str, ...]) -> object:
    if isinstance(node, (SymSig, SigMul, SEmpty, SCons, NSig, PNil, CNil)):
        return node
    if isinstance(node, _RawVar):
        for idx, bname in enumerate(env):
            if bname == node.name:
                return NBound(idx)
        if node.bare:
            return NSig(SymSig(node.name))
        raise ValueError(f"unbound variable ${node.name} in cost rho term")
    if isinstance(node, _RawQuote):
        # A quote around a single drop sees enclosing binders; any other quote is closed.
        inner_env = env if _raw_quote_is_single_drop(node.term) else ()
        return NQuote(_elaborate_raw(node.term, inner_env))
    if isinstance(node, _RawDrop):
        return CDrop(_elaborate_raw(node.name, env))
    if isinstance(node, _RawRecv):
        return PRecv(_elaborate_raw(node.chan, env), _elaborate_raw(node.body, (node.binder, *env)))
    if isinstance(node, _RawSend):
        return PSend(_elaborate_raw(node.chan, env), _elaborate_raw(node.payload, env))
    if isinstance(node, _RawSigned):
        return CSigned(_elaborate_raw(node.proc, env), node.sig)
    if isinstance(node, _RawPurse):
        return CPurse(_elaborate_raw(node.chan, env), node.stack)
    if isinstance(node, _RawPPar):
        return mk_ppar([_elaborate_raw(x, env) for x in node.items])
    if isinstance(node, _RawCPar):
        return mk_cpar([_elaborate_raw(x, env) for x in node.items])
    raise TypeError(f"unexpected raw node: {node!r}")


def parse_rho_cost(text: str) -> object:
    parser = _RhoCostParser(text)
    raw = parser.parse_term()
    parser.skip_ws()
    if parser.pos != parser.n:
        raise ValueError(f"trailing input in cost .rho: {text[parser.pos:parser.pos + 30]!r}")
    return _elaborate_raw(raw, ())


# ---------------------------------------------------------------------------
# Cost .mrho s-expression parser -> canonical AST
# ---------------------------------------------------------------------------

def _mrho_sig(expr: object) -> object:
    if isinstance(expr, str):
        return SymSig(expr)
    if isinstance(expr, list) and expr and expr[0] == "rho:cost:sig-mul":
        return mk_sigmul([_mrho_sig(a) for a in expr[1:]])
    raise ValueError(f"invalid cost signature: {expr!r}")


def _mrho_stack(expr: object) -> object:
    if expr == "rho:cost:stack-empty":
        return SEmpty()
    if isinstance(expr, list) and len(expr) == 3 and expr[0] == "rho:cost:stack-cons":
        return SCons(_mrho_sig(expr[1]), _mrho_stack(expr[2]))
    raise ValueError(f"invalid cost stack: {expr!r}")


def _mrho_is_single_drop(expr: object) -> bool:
    found: List[object] = []

    def walk(e: object) -> None:
        if len(found) > 1 or e == "rho:cost:nil":
            return
        if isinstance(e, list) and e and e[0] == "rho:cost:par":
            for ch in e[1:]:
                walk(ch)
            return
        found.append(e)

    walk(expr)
    return len(found) == 1 and isinstance(found[0], list) and len(found[0]) == 2 and found[0][0] == "rho:drop"


def _mrho_name(expr: object, env: Tuple[str, ...]) -> object:
    if isinstance(expr, str):
        if expr.startswith("$") and len(expr) > 1:
            name = expr[1:]
            for idx, bname in enumerate(env):
                if bname == name:
                    return NBound(idx)
            raise ValueError(f"unbound mrho variable {expr}")
        return NSig(SymSig(expr))
    if isinstance(expr, list) and expr:
        if expr[0] == "rho:quote" and len(expr) == 2:
            inner_env = env if _mrho_is_single_drop(expr[1]) else ()
            return NQuote(_mrho_term(expr[1], inner_env))
        if expr[0] == "rho:cost:sig-mul":
            return NSig(_mrho_sig(expr))
    raise ValueError(f"invalid cost mrho name: {expr!r}")


def _mrho_proc(expr: object, env: Tuple[str, ...]) -> object:
    if expr == "rho:nil":
        return PNil()
    if isinstance(expr, list) and expr:
        head = expr[0]
        if head == "rho:par":
            return mk_ppar([_mrho_proc(a, env) for a in expr[1:]])
        if head == "rho:send" and len(expr) == 3:
            return PSend(_mrho_name(expr[1], env), _mrho_term(expr[2], env))
        if head == "rho:recv" and len(expr) == 4:
            binder = expr[2]
            assert isinstance(binder, str) and binder.startswith("$") and len(binder) > 1, expr
            return PRecv(_mrho_name(expr[1], env), _mrho_term(expr[3], (binder[1:], *env)))
    raise ValueError(f"invalid cost mrho proc: {expr!r}")


def _mrho_term(expr: object, env: Tuple[str, ...]) -> object:
    if expr == "rho:cost:nil":
        return CNil()
    if isinstance(expr, list) and expr:
        head = expr[0]
        if head == "rho:cost:par":
            return mk_cpar([_mrho_term(a, env) for a in expr[1:]])
        if head == "rho:cost:signed" and len(expr) == 3:
            return CSigned(_mrho_proc(expr[1], env), _mrho_sig(expr[2]))
        if head == "rho:cost:purse" and len(expr) == 3:
            return CPurse(_mrho_name(expr[1], env), _mrho_stack(expr[2]))
        if head == "rho:drop" and len(expr) == 2:
            return CDrop(_mrho_name(expr[1], env))
    raise ValueError(f"invalid cost mrho term: {expr!r}")


def parse_mrho_cost(text: str) -> object:
    exprs = parse_sexprs(text, line_comment=";")
    assert len(exprs) == 1, exprs
    return _mrho_term(exprs[0], ())


# ---------------------------------------------------------------------------
# AST <-> RhoCost .tcalc term encoding and decoding
# ---------------------------------------------------------------------------

def encode_tcalc(node: object, depth: int = 0) -> str:
    if isinstance(node, SymSig):
        return f'("SymSig" {json.dumps(node.name)})'
    if isinstance(node, SigMul):
        return '("SigMul" ' + " ".join(encode_tcalc(x, depth) for x in node.items) + ")"
    if isinstance(node, SEmpty):
        return '("SEmpty")'
    if isinstance(node, SCons):
        return f'("SCons" {encode_tcalc(node.head, depth)} {encode_tcalc(node.tail, depth)})'
    if isinstance(node, NSig):
        return f'("NSig" {encode_tcalc(node.sig, depth)})'
    if isinstance(node, NBound):
        return f"v{depth - 1 - node.index}"
    if isinstance(node, NQuote):
        return f'("NQuote" {encode_tcalc(node.term, depth)})'
    if isinstance(node, PNil):
        return '("PNil")'
    if isinstance(node, PPar):
        return '("PPar" ' + " ".join(encode_tcalc(x, depth) for x in node.items) + ")"
    if isinstance(node, PSend):
        return f'("PSend" {encode_tcalc(node.chan, depth)} {encode_tcalc(node.payload, depth)})'
    if isinstance(node, PRecv):
        var = f"v{depth}"
        return f'("PRecv" {encode_tcalc(node.chan, depth)} ({var}. {encode_tcalc(node.body, depth + 1)}))'
    if isinstance(node, CNil):
        return '("CNil")'
    if isinstance(node, CDrop):
        return f'("CDrop" {encode_tcalc(node.name, depth)})'
    if isinstance(node, CSigned):
        return f'("CSigned" {encode_tcalc(node.proc, depth)} {encode_tcalc(node.sig, depth)})'
    if isinstance(node, CPurse):
        return f'("CPurse" {encode_tcalc(node.chan, depth)} {encode_tcalc(node.stack, depth)})'
    if isinstance(node, CPar):
        return '("CPar" ' + " ".join(encode_tcalc(x, depth) for x in node.items) + ")"
    raise TypeError(f"cannot encode node: {node!r}")


def decode_tcalc(expr: object, env: Tuple[str, ...] = ()) -> object:
    if isinstance(expr, str):
        if expr.startswith("^") and expr[1:].isdigit():
            return NBound(int(expr[1:]))
        for idx, bname in enumerate(env):
            if bname == expr:
                return NBound(idx)
        raise ValueError(f"unexpected atom in tcalc answer: {expr!r} (env={env})")
    assert isinstance(expr, list) and expr, expr
    head = expr[0]
    assert isinstance(head, str), expr
    if head == "lam" and len(expr) == 2:
        return decode_tcalc(expr[1], ("_", *env))
    if head.endswith(".") and len(expr) == 2:
        return decode_tcalc(expr[1], (head[:-1], *env))
    tag = json.loads(head) if head.startswith('"') else head
    if tag == "SymSig" and len(expr) == 2:
        return SymSig(json.loads(expr[1]))
    if tag == "SigMul":
        return mk_sigmul([decode_tcalc(a, env) for a in expr[1:]])
    if tag == "SEmpty" and len(expr) == 1:
        return SEmpty()
    if tag == "SCons" and len(expr) == 3:
        return SCons(decode_tcalc(expr[1], env), decode_tcalc(expr[2], env))
    if tag == "NSig" and len(expr) == 2:
        return NSig(decode_tcalc(expr[1], env))
    if tag == "NQuote" and len(expr) == 2:
        return NQuote(decode_tcalc(expr[1], env))
    if tag == "PNil" and len(expr) == 1:
        return PNil()
    if tag == "PPar":
        return mk_ppar([decode_tcalc(a, env) for a in expr[1:]])
    if tag == "PSend" and len(expr) == 3:
        return PSend(decode_tcalc(expr[1], env), decode_tcalc(expr[2], env))
    if tag == "PRecv" and len(expr) == 3:
        body_expr = expr[2]
        assert isinstance(body_expr, list) and len(body_expr) == 2, body_expr
        if body_expr[0] == "lam":
            body = decode_tcalc(body_expr[1], ("_", *env))
        elif isinstance(body_expr[0], str) and body_expr[0].endswith("."):
            body = decode_tcalc(body_expr[1], (body_expr[0][:-1], *env))
        else:
            raise ValueError(f"expected lambda in PRecv: {body_expr!r}")
        return PRecv(decode_tcalc(expr[1], env), body)
    if tag == "CNil" and len(expr) == 1:
        return CNil()
    if tag == "CDrop" and len(expr) == 2:
        return CDrop(decode_tcalc(expr[1], env))
    if tag == "CSigned" and len(expr) == 3:
        return CSigned(decode_tcalc(expr[1], env), decode_tcalc(expr[2], env))
    if tag == "CPurse" and len(expr) == 3:
        return CPurse(decode_tcalc(expr[1], env), decode_tcalc(expr[2], env))
    if tag == "CPar":
        return mk_cpar([decode_tcalc(a, env) for a in expr[1:]])
    raise ValueError(f"unrecognized tcalc form: {expr!r}")


# ---------------------------------------------------------------------------
# Transform query & replay helpers
# ---------------------------------------------------------------------------

def run_tcalc_queries(
    binary: Path, work: Path, tag: str, program: str, queries: Sequence[str], *, budget: Optional[int] = None
) -> List[str]:
    path = work / f"{tag}.tcalc"
    path.write_text(program + "\n" + "\n".join(queries) + "\n", encoding="utf-8")
    args: List[object] = ["--lang", "tcalc"]
    if budget is not None:
        args.extend(["--profile", f"budget={budget}"])
    args.append(path)
    return run_cmd(binary, *args).stdout.splitlines()


def extract_answers_and_derivations(lines: Sequence[str], judgment: str) -> Tuple[List[object], List[str], str]:
    answers: List[object] = []
    derivations: List[str] = []
    status = ""
    ans_prefix = f"(answer {judgment} "
    q_prefix = f"(queried {judgment} "
    for line in lines:
        if line.startswith(ans_prefix):
            [parsed] = parse_sexprs(line)
            assert isinstance(parsed, list) and parsed[0] == "answer" and parsed[1] == judgment, line
            payload = parsed[2]
            assert isinstance(payload, list) and len(payload) == 2 and payload[0] == "arguments", line
            answers.append(decode_tcalc(payload[1]))
        elif line.startswith("(derivation "):
            derivations.append(line)
        elif line.startswith(q_prefix) and line.endswith(")"):
            status = line[len(q_prefix):-1]
    return answers, derivations, status


def replay_derivation(binary: Path, work: Path, tag: str, program: str, derivation: str) -> None:
    lines = run_tcalc_queries(binary, work, f"{tag}-replay", program, [f"(read-judgment {derivation})"])
    assert lines and lines[-1].startswith("(judgment-proof checked "), (tag, lines)


def verify_forged_rejected(binary: Path, work: Path, tag: str, program: str, derivation: str, old: str, new: str) -> None:
    assert old in derivation, (tag, old, derivation[:200])
    forged = derivation.replace(old, new, 1)
    assert forged != derivation
    lines = run_tcalc_queries(binary, work, f"{tag}-forged", program, [f"(read-judgment {forged})"])
    assert lines and lines[-1] == "(judgment-proof invalid)", (tag, lines)


def step_to_quiescence(
    binary: Path, work: Path, tag: str, program: str, initial: object, *, max_steps: int = 32
) -> Tuple[int, object, List[str]]:
    current = initial
    receipts: List[str] = []
    for step_idx in range(max_steps):
        goal = f"(derive step {encode_tcalc(current)})"
        lines = run_tcalc_queries(binary, work, f"{tag}-s{step_idx}", program, [goal])
        answers, derivations, status = extract_answers_and_derivations(lines, "step")
        if status == "refused":
            assert not answers and not derivations, (tag, step_idx, lines)
            return step_idx, current, receipts
        assert status == "answered" and answers and len(answers) == len(derivations), (tag, step_idx, lines)
        paired = sorted(zip(answers, derivations), key=lambda pair: ast_key(pair[0]))
        chosen_ans, chosen_deriv = paired[0]
        replay_derivation(binary, work, f"{tag}-s{step_idx}", program, chosen_deriv)
        receipts.append(chosen_deriv)
        current = chosen_ans
    raise AssertionError(f"{tag} did not reach quiescence within {max_steps} steps")


# ---------------------------------------------------------------------------
# Section 1 & 2: Compilation (PeTTa == HE) and negative rest-in-inference checks
# ---------------------------------------------------------------------------

def compile_rho_cost(binary: Path, work: Path) -> str:
    compiled: Dict[str, str] = {}
    for lang in ("petta", "he"):
        dest = work / f"RhoCost.{lang}.tcalc"
        driver = work / f"compile-rhocost-{lang}.metta"
        driver.write_text(
            "\n".join([
                f"!(import! &self {json.dumps(str(LIB_TRANSFORM))})",
                f'''!(case (gslt:compile-transform {json.dumps(str(RHO_COST_MODULE))} "RhoCost" LNil)
   (((Compiled $rules $frames $text)
     (let $written (fs:write {json.dumps(str(dest))} $text) (compiled $rules $frames)))
    ($err $err)))''',
                "",
            ]),
            encoding="utf-8",
        )
        out = run_cmd(binary, "--lang", lang, driver).stdout.splitlines()
        expected = "[(compiled 4 0)]" if lang == "he" else "(compiled 4 0)"
        assert out[-1] == expected, (lang, out)
        compiled[lang] = dest.read_text(encoding="utf-8")
    assert compiled["petta"] == compiled["he"], "PeTTa and HE compiled RhoCost.module differently"
    program = compiled["petta"]
    rules = [line for line in program.splitlines() if line.startswith("(infer ")]
    assert [r.split()[1] for r in rules] == ["CoverOne", "CoverStep", "CommWhole", "CommSplit"], rules
    assert '(collection "SigMul" bag (rest (HashBag "Sig")) (sort "Sig") flatten)' in program, program
    assert '(collection "PPar" bag (rest (HashBag "Proc")) (sort "Proc") flatten (unit ("PNil")))' in program, program
    assert '(collection "CPar" bag (rest (HashBag "Term")) (sort "Term") flatten (unit ("CNil")))' in program, program
    assert '(equation "QuoteDrop" ("NQuote" ("CDrop" $n)) = $n)' in program, program
    assert '(object-signature (String "Sym"))' in program, program
    return program


def check_rest_compiler_refusals(binary: Path, work: Path) -> None:
    neg_mod = work / "InferenceRestChecks.module"
    neg_mod.write_text(
        """Module InferenceRestChecks {
  Theory Base() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      U . |- "u" : T;
      Bag . xs:HashBag(T) |- "bag" "{" xs sep(",") "}" : T ![flatten, unit "U"];
    }
    Judgments {
      f(T) -> (T);
      give(T) -> (T);
      ok(T);
    }
  }
  Theory UnboundOut() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) |- f(x, "Bag"({x, ...rest}));
    }
  }
  Theory UnboundPremIn() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | ok("Bag"({x, ...rest})) |- f(x, x);
    }
  }
  Theory UnboundWith() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | with ok("Bag"({x, ...rest})) in { ok(x) } |- f(x, x);
    }
  }
  Theory UnboundApart() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | [T] "Bag"({x, ...rest}) /= "U"() |- f(x, x);
    }
  }
  Theory RestInProve() {
    Base()
    Inferences {
      Bad . rest:HashBag(T) | [T] "Bag"({...rest}) == "U"() |- f("Bag"({"A"(), ...rest}), "B"());
    }
  }
  Theory BareUnboundOut() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) |- f(x, "Bag"(rest));
    }
  }
  Theory BareUnboundPremIn() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | ok("Bag"(rest)) |- f(x, x);
    }
  }
  Theory BareUnboundWith() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | with ok("Bag"(rest)) in { ok(x) } |- f(x, x);
    }
  }
  Theory BareUnboundApart() {
    Base()
    Inferences {
      Bad . x:T, rest:HashBag(T) | [T] "Bag"(rest) /= "U"() |- f(x, x);
    }
  }
  Theory BareInProveEq() {
    Base()
    Inferences {
      Bad . rest:HashBag(T) | [T] "Bag"(rest) == "U"() |- f("Bag"({"A"(), ...rest}), "B"());
    }
  }
  Theory BareInProveStep() {
    Base()
    Inferences {
      Bad . rest:HashBag(T) | [T] "Bag"(rest) ~> "U"() |- f("Bag"({"A"(), ...rest}), "B"());
    }
  }
  Theory BareInProvePath() {
    Base()
    Inferences {
      Bad . rest:HashBag(T) | [T] "Bag"(rest) ~>* "U"() |- f("Bag"({"A"(), ...rest}), "B"());
    }
  }
  Theory BareBoundOut() {
    Base()
    Inferences {
      Keep . rest:HashBag(T) |- f("Bag"({"A"(), ...rest}), "Bag"(rest));
    }
  }
  Theory PremOutBindsRest() {
    Base()
    Inferences {
      Give . |- give("A"(), "Bag"({"A"(), "B"()}));
      Peel . x:T, r:HashBag(T) | give(x, "Bag"({"A"(), ...r})) |- f(x, "Bag"({...r}));
    }
  }
  theory UnboundOut()
}
""",
        encoding="utf-8",
    )
    cases = [
        ("UnboundOut", REFUSAL_UNBOUND_REST, 0),
        ("UnboundPremIn", REFUSAL_UNBOUND_REST, 0),
        ("UnboundWith", REFUSAL_UNBOUND_REST, 0),
        ("UnboundApart", REFUSAL_UNBOUND_REST, 0),
        ("RestInProve", REFUSAL_PROOF_REST, 0),
        ("BareUnboundOut", REFUSAL_UNBOUND_REST, 0),
        ("BareUnboundPremIn", REFUSAL_UNBOUND_REST, 0),
        ("BareUnboundWith", REFUSAL_UNBOUND_REST, 0),
        ("BareUnboundApart", REFUSAL_UNBOUND_REST, 0),
        ("BareInProveEq", REFUSAL_PROOF_REST, 0),
        ("BareInProveStep", REFUSAL_PROOF_REST, 0),
        ("BareInProvePath", REFUSAL_PROOF_REST, 0),
        ("BareBoundOut", None, 1),
        ("PremOutBindsRest", None, 2),
    ]
    for lang in ("petta", "he"):
        driver = work / f"rest-checks-{lang}.metta"
        lines = [f"!(import! &self {json.dumps(str(LIB_TRANSFORM))})"]
        for theory, _, _ in cases:
            dest = work / f"rest-{theory}.{lang}.tcalc"
            lines.append(
                f'''!(case (gslt:compile-transform {json.dumps(str(neg_mod))} "{theory}" LNil)
   (((Compiled $r $f $t) (let $w (fs:write {json.dumps(str(dest))} $t) (compiled {theory} $r $f)))
    ($e (refused {theory} $e))))'''
            )
        lines.append(
            '!(gslt:bad-in (gslt:transform-pattern inference right LNil LNil '
            '(coll bag (LCons (fvar "x") LNil) (some "r"))))'
        )
        driver.write_text("\n".join(lines) + "\n", encoding="utf-8")
        all_replies = run_cmd(binary, "--lang", lang, driver).stdout.splitlines()[1:]
        assert len(all_replies) == len(cases) + 1, (lang, all_replies)
        replies, sort_rest_reply = all_replies[:-1], all_replies[-1]
        for (theory, expected_refusal, expected_rules), reply in zip(cases, replies, strict=True):
            bare = reply[1:-1] if lang == "he" and reply.startswith("[") and reply.endswith("]") else reply
            if expected_refusal is None:
                assert bare == f"(compiled {theory} {expected_rules} 0)", (lang, theory, bare)
            else:
                assert bare == f'(refused {theory} (gslt:refused {json.dumps(expected_refusal)} "rest"))', (
                    lang,
                    theory,
                    bare,
                )
        sort_bare = (
            sort_rest_reply[1:-1]
            if lang == "he" and sort_rest_reply.startswith("[") and sort_rest_reply.endswith("]")
            else sort_rest_reply
        )
        assert sort_bare == f'(some (gslt:bad {json.dumps(REFUSAL_SORT_REST)} "r"))', (lang, sort_bare)
    for theory, query_goal in (
        ("PremOutBindsRest", '(derive f ("A"))'),
        ("BareBoundOut", '(derive f ("Bag" ("A") ("B")))'),
    ):
        petta_prog = (work / f"rest-{theory}.petta.tcalc").read_text(encoding="utf-8")
        he_prog = (work / f"rest-{theory}.he.tcalc").read_text(encoding="utf-8")
        assert petta_prog == he_prog, theory
        trace = run_tcalc_queries(binary, work, f"pos-{theory}", petta_prog, [query_goal])
        assert any(line.startswith('(answer f (arguments ("B")) ') for line in trace), (theory, trace)
        assert trace[-1] == "(queried f answered)", (theory, trace)
        [deriv] = [line for line in trace if line.startswith("(derivation ")]
        replay_derivation(binary, work, f"pos-{theory}", petta_prog, deriv)


# ---------------------------------------------------------------------------
# Section 3: Corpus (tests/rhocalc_cost_run/) + Examples (examples/rho/cost/)
# ---------------------------------------------------------------------------

def run_file_case(
    binary: Path, work: Path, program: str, path: Path, *, is_quote_drop: bool
) -> Tuple[str, int, str, float]:
    t0 = time.monotonic()
    parse = parse_rho_cost if path.suffix == ".rho" else parse_mrho_cost
    source_ast = parse(path.read_text(encoding="utf-8"))
    expected_text = path.with_suffix(".expected").read_text(encoding="utf-8").strip()
    oracle_text = run_cmd(binary, "--lang", "rhocalc", "--profile", "cost", path).stdout.strip()
    assert oracle_text == expected_text, (path.name, oracle_text, expected_text)
    oracle_ast = parse(oracle_text)

    steps, final_ast, receipts = step_to_quiescence(binary, work, path.stem, program, source_ast)
    dt_ms = (time.monotonic() - t0) * 1000.0

    if not is_quote_drop:
        assert final_ast == oracle_ast, (path.name, final_ast, oracle_ast)
        return "PASS", steps, f"exact ({len(receipts)} receipts replayed)", dt_ms

    if final_ast == oracle_ast:
        return "PASS", steps, f"QuoteDrop active ({len(receipts)} receipts replayed)", dt_ms
    # Record honest pre-cancellation behavior without hiding or faking QuoteDrop.
    if path.name == "name_equivalence_quote_drop.rho":
        assert steps == 0 and final_ast == source_ast, (path.name, steps, final_ast)
    elif path.name == "name_equivalence_wrong_purse.rho":
        assert steps == 0 and final_ast == source_ast, (path.name, steps, final_ast)
    elif path.name == "quote_drop_binds_bare_name.rho":
        assert steps == 1 and len(receipts) == 1, (path.name, steps, final_ast)
    return "PENDING", steps, "waiting on cancellation in TcJudgments.value_laws", dt_ms


def extract_metta_cost_terms(path: Path) -> List[Tuple[str, object]]:
    exprs = parse_sexprs(path.read_text(encoding="utf-8"), line_comment=";")
    found: List[Tuple[str, object]] = []
    for expr in exprs:
        if isinstance(expr, list) and expr:
            head = expr[0]
            if head == "lts:rho:cost:causal-trace" and len(expr) == 2:
                found.append((head, _mrho_term(expr[1], ())))
            elif head == "lts:rho:cost:steps" and len(expr) == 2:
                found.append((head, _mrho_term(expr[1], ())))
            elif head == "lts:rho:cost:causal-prefix" and len(expr) == 4:
                found.append((head, _mrho_term(expr[3], ())))
    return found


def check_metta_examples(binary: Path, work: Path, program: str) -> List[Tuple[str, str, int, str, float]]:
    rows: List[Tuple[str, str, int, str, float]] = []

    # 1. examples/rho/cost/budget_meter.metta
    budget_path = COST_EXAMPLES_DIR / "budget_meter.metta"
    t0 = time.monotonic()
    he_out = run_cmd(binary, "--lang", "he", budget_path).stdout
    assert he_out == budget_path.with_suffix(".expected").read_text(encoding="utf-8"), "budget_meter.metta oracle mismatch"
    terms = extract_metta_cost_terms(budget_path)
    # First term: funded desk/clerk handshake; last term: 2-cover coin spend.
    handshake_term = terms[0][1]
    two_cover_term = terms[-1][1]
    oracle_lines = [l.strip() for l in he_out.splitlines() if l.strip().startswith("[(lts:rho:cost:")]
    [prefix_expr] = parse_sexprs(oracle_lines[0][1:-1])
    oracle_handshake = _mrho_term(prefix_expr[2][2], ())
    [steps_expr] = parse_sexprs("(" + oracle_lines[-1][1:-1].replace(",", " ") + ")")
    oracle_two_covers = {_mrho_term(st[2], ()) for st in steps_expr}
    assert len(oracle_two_covers) == 2, oracle_two_covers

    steps_h, final_h, receipts_h = step_to_quiescence(binary, work, "budget_handshake", program, handshake_term)
    assert steps_h == 1 and final_h == oracle_handshake, (steps_h, final_h, oracle_handshake)

    trace_2 = run_tcalc_queries(binary, work, "budget_2cover", program, [f"(derive step {encode_tcalc(two_cover_term)})"])
    ans_2, derivs_2, st_2 = extract_answers_and_derivations(trace_2, "step")
    assert st_2 == "answered" and set(ans_2) == oracle_two_covers and len(ans_2) == 2 and len(derivs_2) == 2, (
        st_2,
        ans_2,
        oracle_two_covers,
    )
    for idx, d in enumerate(derivs_2):
        replay_derivation(binary, work, f"budget_2cover_{idx}", program, d)
    dt_budget = (time.monotonic() - t0) * 1000.0
    rows.append(("budget_meter.metta", "PASS", 2, "handshake + 2-cover frontier (3 receipts replayed)", dt_budget))

    # 2. examples/rho/cost/notary_chain.metta
    notary_path = COST_EXAMPLES_DIR / "notary_chain.metta"
    t0 = time.monotonic()
    he_out = run_cmd(binary, "--lang", "he", notary_path).stdout
    assert he_out == notary_path.with_suffix(".expected").read_text(encoding="utf-8"), "notary_chain.metta oracle mismatch"
    nterms = extract_metta_cost_terms(notary_path)
    assert len(nterms) == 2, nterms
    noracle_lines = [l.strip() for l in he_out.splitlines() if l.strip().startswith("[(lts:rho:cost:receipt")]
    assert len(noracle_lines) == 2, noracle_lines
    total_steps = 0
    total_receipts = 0
    for idx, ((_, term), oline) in enumerate(zip(nterms, noracle_lines, strict=True)):
        [rec_expr] = parse_sexprs(oline[1:-1])
        oracle_final = _mrho_term(rec_expr[2], ())
        steps_n, final_n, receipts_n = step_to_quiescence(binary, work, f"notary_{idx}", program, term)
        assert final_n == oracle_final, (idx, final_n, oracle_final)
        total_steps += steps_n
        total_receipts += len(receipts_n)
    assert total_steps == 5 and total_receipts == 5, (total_steps, total_receipts)
    dt_notary = (time.monotonic() - t0) * 1000.0
    rows.append(("notary_chain.metta", "PASS", total_steps, "3-stage chain + 2 independent (5 receipts replayed)", dt_notary))
    return rows


# ---------------------------------------------------------------------------
# Section 4: Exact-cover combinatorics, refusals, replay & honest budgets
# ---------------------------------------------------------------------------

def check_cover_suite(binary: Path, work: Path, program: str) -> List[Tuple[str, str, int, str, float]]:
    rows: List[Tuple[str, str, int, str, float]] = []
    pay = NSig(SymSig("pay"))

    def distinct_cover_query(n: int, k: int, *, mode: str = "query") -> str:
        purses = [CPurse(pay, mk_stack([SymSig("coin"), SymSig(f"m{i}")])) for i in range(n)]
        demand = mk_sigmul([SymSig("coin")] * k)
        return f"({mode} cover {encode_tcalc(pay)} {encode_tcalc(mk_cpar(purses))} {encode_tcalc(demand)})"

    # C(3, 2) nondeterminism: 3 distinct answers under query, 12 ordered derivations under derive
    t0 = time.monotonic()
    q_lines = run_tcalc_queries(binary, work, "c32_q", program, [distinct_cover_query(3, 2, mode="query")])
    q_ans, _, q_st = extract_answers_and_derivations(q_lines, "cover")
    assert q_st == "answered" and len(q_ans) == 3 and len(set(q_ans)) == 3, (q_st, len(q_ans))
    d_lines = run_tcalc_queries(binary, work, "c32_d", program, [distinct_cover_query(3, 2, mode="derive")])
    d_ans, derivs, d_st = extract_answers_and_derivations(d_lines, "cover")
    assert d_st == "answered" and set(d_ans) == set(q_ans) and len(derivs) == len(d_ans) == 12, (
        d_st,
        len(set(d_ans)),
        len(derivs),
    )
    by_answer: Dict[object, str] = {}
    for a, d in zip(d_ans, derivs, strict=True):
        by_answer.setdefault(a, d)
    assert len(by_answer) == 3
    for i, d in enumerate(by_answer.values()):
        replay_derivation(binary, work, f"c32_{i}", program, d)
    verify_forged_rejected(binary, work, "c32", program, derivs[0], '"m0"', '"forged"')
    rows.append(("cover:C(3,2)", "PASS", 3, "3 distinct covers (12 derivations) + 3 replays + forged rejected", (time.monotonic() - t0) * 1000.0))

    # C(8, 4) = 70
    t0 = time.monotonic()
    lines = run_tcalc_queries(binary, work, "c84", program, [distinct_cover_query(8, 4)], budget=5_000_000)
    ans, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "answered" and len(ans) == 70 and len(set(ans)) == 70, (st, len(ans))
    rows.append(("cover:C(8,4)", "PASS", 70, "70 distinct covers (complete)", (time.monotonic() - t0) * 1000.0))

    # C(10, 5) = 252
    t0 = time.monotonic()
    lines = run_tcalc_queries(binary, work, "c105", program, [distinct_cover_query(10, 5)], budget=30_000_000)
    ans, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "answered" and len(ans) == 252 and len(set(ans)) == 252, (st, len(ans))
    rows.append(("cover:C(10,5)", "PASS", 252, "252 distinct covers (complete)", (time.monotonic() - t0) * 1000.0))

    # C(20, 10) honest budget ceiling (must report incomplete, never refused)
    t0 = time.monotonic()
    lines = run_tcalc_queries(binary, work, "c2010", program, [distinct_cover_query(20, 10)], budget=20_000)
    _, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "incomplete", (st, lines[-5:])
    rows.append(("cover:C(20,10)@20k", "PASS", 0, "honest incomplete (never misreported refused)", (time.monotonic() - t0) * 1000.0))

    # Single-purse 2-deep refusal (a purse offers only its head token per reaction)
    t0 = time.monotonic()
    q = f"(query cover {encode_tcalc(pay)} {encode_tcalc(CPurse(pay, mk_stack([SymSig('a'), SymSig('b')])))} {encode_tcalc(mk_sigmul([SymSig('a'), SymSig('b')]))})"
    lines = run_tcalc_queries(binary, work, "single_purse_2deep", program, [q])
    ans, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "refused" and not ans, (st, ans)
    rows.append(("cover:single_purse_2deep", "PASS", 0, "refused (one token per purse per reaction)", (time.monotonic() - t0) * 1000.0))

    # Oversized token refusal (no change given)
    t0 = time.monotonic()
    q = f"(query cover {encode_tcalc(pay)} {encode_tcalc(CPurse(pay, mk_stack([mk_sigmul([SymSig('a'), SymSig('b')])])))} {encode_tcalc(SymSig('a'))})"
    lines = run_tcalc_queries(binary, work, "oversized", program, [q])
    ans, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "refused" and not ans, (st, ans)
    rows.append(("cover:oversized", "PASS", 0, "refused (no change given)", (time.monotonic() - t0) * 1000.0))

    # 3-way split hit + replay (1 distinct cover, 3 tabled first-choice derivations)
    t0 = time.monotonic()
    purses3 = mk_cpar([CPurse(pay, mk_stack([SymSig(s)])) for s in ("a", "b", "c")])
    dem3 = mk_sigmul([SymSig("a"), SymSig("b"), SymSig("c")])
    q3_lines = run_tcalc_queries(binary, work, "3way_hit_q", program, [f"(query cover {encode_tcalc(pay)} {encode_tcalc(purses3)} {encode_tcalc(dem3)})"])
    q3_ans, _, q3_st = extract_answers_and_derivations(q3_lines, "cover")
    expected3 = mk_cpar([CPurse(pay, SEmpty()) for _ in range(3)])
    assert q3_st == "answered" and q3_ans == [expected3], (q3_st, q3_ans)
    d3_lines = run_tcalc_queries(binary, work, "3way_hit_d", program, [f"(derive cover {encode_tcalc(pay)} {encode_tcalc(purses3)} {encode_tcalc(dem3)})"])
    d3_ans, derivs3, d3_st = extract_answers_and_derivations(d3_lines, "cover")
    assert d3_st == "answered" and set(d3_ans) == {expected3} and len(derivs3) == len(d3_ans) >= 1, (d3_st, len(derivs3))
    for i, d in enumerate(derivs3):
        replay_derivation(binary, work, f"3way_hit_{i}", program, d)
    rows.append(("cover:3way_hit", "PASS", 1, f"1 cover ({len(derivs3)} derivations replayed)", (time.monotonic() - t0) * 1000.0))

    # 3-way split miss
    t0 = time.monotonic()
    purses2 = mk_cpar([CPurse(pay, mk_stack([SymSig(s)])) for s in ("a", "b")])
    lines = run_tcalc_queries(binary, work, "3way_miss", program, [f"(query cover {encode_tcalc(pay)} {encode_tcalc(purses2)} {encode_tcalc(dem3)})"])
    ans, _, st = extract_answers_and_derivations(lines, "cover")
    assert st == "refused" and not ans, (st, ans)
    rows.append(("cover:3way_miss", "PASS", 0, "refused", (time.monotonic() - t0) * 1000.0))

    # Compound+compound cover: demand a*b*c*d covered by two compound purses a*b and c*d
    t0 = time.monotonic()
    p_ab = CPurse(pay, mk_stack([mk_sigmul([SymSig("a"), SymSig("b")])]))
    p_cd = CPurse(pay, mk_stack([mk_sigmul([SymSig("c"), SymSig("d")])]))
    dem4 = mk_sigmul([SymSig("a"), SymSig("b"), SymSig("c"), SymSig("d")])
    expected2 = mk_cpar([CPurse(pay, SEmpty()), CPurse(pay, SEmpty())])
    q4_lines = run_tcalc_queries(binary, work, "comp_comp_q", program, [f"(query cover {encode_tcalc(pay)} {encode_tcalc(mk_cpar([p_ab, p_cd]))} {encode_tcalc(dem4)})"])
    q4_ans, _, q4_st = extract_answers_and_derivations(q4_lines, "cover")
    assert q4_st == "answered" and q4_ans == [expected2], (q4_st, q4_ans)
    d4_lines = run_tcalc_queries(binary, work, "comp_comp_d", program, [f"(derive cover {encode_tcalc(pay)} {encode_tcalc(mk_cpar([p_ab, p_cd]))} {encode_tcalc(dem4)})"])
    d4_ans, derivs4, d4_st = extract_answers_and_derivations(d4_lines, "cover")
    assert d4_st == "answered" and set(d4_ans) == {expected2} and len(derivs4) >= 1, (d4_st, len(derivs4))
    replay_derivation(binary, work, "comp_comp", program, derivs4[0])
    rows.append(("cover:compound_2x2", "PASS", 1, "a*b*c*d by a*b + c*d + replay", (time.monotonic() - t0) * 1000.0))

    # Cross-partitioned 2x2 split step: endpoints signed (a*c) and (b*d) funded by purses (a*b) and (c*d)
    t0 = time.monotonic()
    cross_src = parse_rho_cost(
        "{for ($m <- pay) {{0}done}}a * c | {pay!(())}b * d | purse pay {a * b : ()} | purse pay {c * d : ()}"
    )
    cross_expected = parse_rho_cost("{0}done | purse pay {()} | purse pay {()}")
    cross_steps, cross_final, cross_receipts = step_to_quiescence(binary, work, "cross_2x2", program, cross_src)
    assert cross_steps == 1 and cross_final == cross_expected and len(cross_receipts) == 1, (
        cross_steps,
        cross_final,
        cross_expected,
    )
    rows.append(("step:cross_partition_2x2", "PASS", 1, "(a*c)+(b*d) funded by (a*b)+(c*d) + replay", (time.monotonic() - t0) * 1000.0))

    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    t_start = time.monotonic()
    program = compile_rho_cost(binary, work)
    check_rest_compiler_refusals(binary, work)

    corpus_files = sorted(
        p for p in COST_RUN_DIR.iterdir() if p.suffix in (".rho", ".mrho")
    )
    example_rho_files = sorted(
        p for p in COST_EXAMPLES_DIR.iterdir() if p.suffix in (".rho", ".mrho")
    )
    assert len(corpus_files) >= 13, corpus_files
    assert len(example_rho_files) == 2, example_rho_files

    rows: List[Tuple[str, str, int, str, float]] = []
    for path in [*corpus_files, *example_rho_files]:
        verdict, count, note, dt_ms = run_file_case(
            binary, work, program, path, is_quote_drop=path.name in QUOTE_DROP_CASES
        )
        rows.append((path.name, verdict, count, note, dt_ms))

    # Verify forged-conclusion rejection on a real step derivation as well.
    split_ast = parse_rho_cost((COST_RUN_DIR / "split_tokens_basic.rho").read_text(encoding="utf-8"))
    _, _, split_receipts = step_to_quiescence(binary, work, "forged_step_check", program, split_ast)
    assert len(split_receipts) == 1
    verify_forged_rejected(binary, work, "forged_step_check", program, split_receipts[0], '"cont"', '"forged"')

    rows.extend(check_metta_examples(binary, work, program))
    rows.extend(check_cover_suite(binary, work, program))

    for name, verdict, count, note, dt_ms in rows:
        print(f"  {verdict:7s} {dt_ms:7.1f}ms  n={count:<4d} {name:48s} {note}")

    passed = sum(1 for _, v, _, _, _ in rows if v == "PASS")
    pending = sum(1 for _, v, _, _, _ in rows if v == "PENDING")
    total_s = time.monotonic() - t_start
    print(
        f"RhoCost 4-rule Transform suite passed ({passed} verified, {pending} QuoteDrop pending "
        f"on TcJudgments.value_laws cancellation, PeTTa==HE, compiler refusals & proof replay OK in {total_s:.1f}s)."
    )


if __name__ == "__main__":
    main()
