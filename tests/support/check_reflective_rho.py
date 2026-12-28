#!/usr/bin/env python3
"""Independent verification harness for reflective zero-transform rho-calculus
in CeTTa's higher-order Transform calculus (--lang tcalc).

Checks:
  1. All 18 core rho programs (16 in tests/rhocalc_run/, divergent
     self-recreation tests/rhocalc/paper_divergence_self_recreates_h4.mrho,
     and examples/rho/pure/eval_at_comm.rho) encoded with ZERO fixed transforms
     (every receiver is an `(await ...)` atom; native `@` and `*` cancel both
     ways; `(normal-carrier Par bag flatten (unit (Nil)) open)` opens parallel
     composition into the multiset space).
  2. Explicit semantic distinction between strict-core `--lang rhocalc`
     (one-sided `@(*n) = n`, static `drop(quote(P))` inert) and native
     reflective two-sided cancellation (`@(*n) = n` and `*(@P) = P`, where
     static `(* (@ P))` reduces directly to `P`). Both sides are asserted
     independently against an independent Python semantics oracle.
  3. All 48 deterministic generated dynamic-name equivalence cases (covering
     `@(*x) = x`, `*(@P) = P`, ACU quoted bags, alpha-equivalence under
     binders, nested quotes, shadowed binders, capture avoidance, races, and
     distinct-channel negative controls).
  4. Mandatory wrong-twin negative controls (missing message, channel mismatch,
     competing linear race, quoted vs activated receiver, capture avoidance,
     persistent `whenever` vs linear `await`, binderless `await`, distinct
     quoted channels).
  5. Direct comparison of outcomes, states/work counts, and runtimes across
     reflective 0-transform rho, 1-transform `rho_in_one_transform`, and native
     `--lang rhocalc` (including `examples/rho_in_one_transform.tcalc` itself).

Usage:
  python3 tests/support/check_reflective_rho.py <cetta_bin> [--work <dir>]
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


ROOT = Path(__file__).resolve().parents[2]
RHOCALC_RUN_DIR = ROOT / "tests/rhocalc_run"
PURE_EXAMPLES_DIR = ROOT / "examples/rho/pure"
DIVERGENCE_SOURCE = ROOT / "tests/rhocalc/paper_divergence_self_recreates_h4.mrho"
ONE_TRANSFORM_EXAMPLE = ROOT / "examples/rho_in_one_transform.tcalc"

REFLECTIVE_HEADER = (
    "(step one)\n"
    "(space multiset)\n"
    "(normal-carrier Par bag flatten (unit (Nil)) open)\n"
)

STRICT_ZERO_TF_HEADER = (
    "(step one)\n"
    "(space multiset)\n"
    "(normal-cancel (NQuote (PDrop $x)) $x)\n"
    "(normal-carrier Par bag flatten (unit (Nil)) open)\n"
)

ONE_TRANSFORM_HEADER = (
    "(step one)\n"
    "(space multiset)\n"
    "(normal-carrier Par bag flatten (unit (Nil)) open)\n"
    "(normal-cancel (Quote (Drop $x)) $x)\n"
    "(transform Comm\n"
    "  (take (For $n (x. (px. (@apply $p x px)))) (Send $n $q))\n"
    "  (make (@apply $p (Quote $q) $q)))\n"
)


# ---------------------------------------------------------------------------
# Pure 6-constructor rho AST (plus rigid FreeName for sealed/open names)
# ---------------------------------------------------------------------------

class ParseError(Exception):
    pass


class Name:
    pass


class Proc:
    pass


@dataclass(frozen=True)
class Quote(Name):
    proc: Proc


@dataclass(frozen=True)
class RawVarName(Name):
    spelling: str
    bare: bool = False


@dataclass(frozen=True)
class BoundName(Name):
    binder_id: int
    hint: str


@dataclass(frozen=True)
class FreeName(Name):
    spelling: str


@dataclass(frozen=True)
class Nil(Proc):
    pass


@dataclass(frozen=True)
class Par(Proc):
    items: Tuple[Proc, ...]


@dataclass(frozen=True)
class Send(Proc):
    chan: Name
    payload: Proc


@dataclass(frozen=True)
class RawRecv(Proc):
    chan: Name
    binder: str
    body: Proc


@dataclass(frozen=True)
class Recv(Proc):
    chan: Name
    binder_id: int
    hint: str
    body: Proc


@dataclass(frozen=True)
class Drop(Proc):
    name: Name


# ---------------------------------------------------------------------------
# S-expression tokenizer & parser (used for .mrho and .tcalc outputs)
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
            raise ParseError("unexpected EOF in s-expression")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            items: List[object] = []
            while pos < len(tokens) and tokens[pos] != ")":
                items.append(parse_one())
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ParseError("unclosed '(' in s-expression")
            pos += 1
            return items
        if tok == ")":
            raise ParseError("unexpected ')' in s-expression")
        pos += 1
        return tok

    out: List[object] = []
    while pos < len(tokens):
        out.append(parse_one())
    return out


# ---------------------------------------------------------------------------
# .mrho and .rho parsers + strict-core rho scope elaboration
# ---------------------------------------------------------------------------

def _mrho_to_name(expr: object) -> Name:
    if isinstance(expr, str) and expr.startswith("$") and len(expr) > 1:
        return RawVarName(expr[1:], bare=False)
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "rho:quote":
        return Quote(_mrho_to_proc(expr[1]))
    raise ParseError(f"invalid mrho name: {expr!r}")


def _mrho_to_proc(expr: object) -> Proc:
    if isinstance(expr, str):
        if expr == "rho:nil":
            return Nil()
        raise ParseError(f"invalid mrho process atom: {expr!r}")
    if isinstance(expr, list) and expr:
        head = expr[0]
        if head == "rho:par":
            return Par(tuple(_mrho_to_proc(arg) for arg in expr[1:]))
        if head == "rho:send" and len(expr) == 3:
            return Send(_mrho_to_name(expr[1]), _mrho_to_proc(expr[2]))
        if head == "rho:recv" and len(expr) == 4:
            binder = expr[2]
            if not (isinstance(binder, str) and binder.startswith("$") and len(binder) > 1):
                raise ParseError(f"invalid mrho binder: {binder!r}")
            return RawRecv(_mrho_to_name(expr[1]), binder[1:], _mrho_to_proc(expr[3]))
        if head == "rho:drop" and len(expr) == 2:
            return Drop(_mrho_to_name(expr[1]))
    raise ParseError(f"invalid mrho process: {expr!r}")


def parse_mrho_raw(text: str) -> Proc:
    exprs = parse_sexprs(text, line_comment=";")
    if len(exprs) != 1:
        raise ParseError(f"expected 1 top-level mrho process, got {len(exprs)}")
    return _mrho_to_proc(exprs[0])


class RhoTextParser:
    def __init__(self, text: str) -> None:
        self.text = text
        self.pos = 0
        self.n = len(text)

    def skip_ws(self) -> None:
        while self.pos < self.n:
            c = self.text[self.pos]
            if c in " \t\n\r\v\f":
                self.pos += 1
                continue
            if self.text.startswith("//", self.pos):
                self.pos += 2
                while self.pos < self.n and self.text[self.pos] != "\n":
                    self.pos += 1
                continue
            if self.text.startswith("/*", self.pos):
                end = self.text.find("*/", self.pos + 2)
                if end < 0:
                    raise ParseError(f"unterminated block comment at {self.pos}")
                self.pos = end + 2
                continue
            break

    def consume_char(self, ch: str) -> bool:
        self.skip_ws()
        if self.pos < self.n and self.text[self.pos] == ch:
            self.pos += 1
            return True
        return False

    def consume_span(self, span: str) -> bool:
        self.skip_ws()
        if self.text.startswith(span, self.pos):
            self.pos += len(span)
            return True
        return False

    @staticmethod
    def _is_ident_start(c: str) -> bool:
        return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_"

    @staticmethod
    def _is_ident_char(c: str) -> bool:
        return (
            ("a" <= c <= "z")
            or ("A" <= c <= "Z")
            or ("0" <= c <= "9")
            or c in "_-?"
        )

    @staticmethod
    def _is_word_boundary(c: str) -> bool:
        return c == "" or not (
            ("a" <= c <= "z")
            or ("A" <= c <= "Z")
            or ("0" <= c <= "9")
            or c in "_-"
        )

    def consume_keyword(self, kw: str) -> bool:
        self.skip_ws()
        end = self.pos + len(kw)
        if self.text.startswith(kw, self.pos):
            nxt = self.text[end] if end < self.n else ""
            if self._is_word_boundary(nxt):
                self.pos = end
                return True
        return False

    def parse_ident(self) -> Optional[str]:
        self.skip_ws()
        if self.pos >= self.n or not self._is_ident_start(self.text[self.pos]):
            return None
        start = self.pos
        self.pos += 1
        while self.pos < self.n and self._is_ident_char(self.text[self.pos]):
            self.pos += 1
        return self.text[start:self.pos]

    def parse_name(self) -> Name:
        self.skip_ws()
        if self.pos >= self.n:
            raise ParseError(f"expected rho name at byte {self.pos}")
        ch = self.text[self.pos]
        if ch == "@":
            self.pos += 1
            if not self.consume_char("{"):
                raise ParseError(f"expected '{{' after '@' at byte {self.pos}")
            inner = self.parse_proc()
            if not self.consume_char("}"):
                raise ParseError(f"expected '}}' after quoted process at byte {self.pos}")
            return Quote(inner)
        if ch == "$":
            self.pos += 1
            ident = self.parse_ident()
            if ident is None:
                raise ParseError(f"expected variable name after '$' at byte {self.pos}")
            return RawVarName(ident, bare=False)
        if self._is_ident_start(ch):
            ident = self.parse_ident()
            assert ident is not None
            return RawVarName(ident, bare=True)
        raise ParseError(f"expected rho name at byte {self.pos}: {self.text[self.pos:self.pos + 16]!r}")

    def parse_proc(self) -> Proc:
        items = [self.parse_proc_atom()]
        while self.consume_char("|"):
            items.append(self.parse_proc_atom())
        return items[0] if len(items) == 1 else Par(tuple(items))

    def parse_proc_atom(self) -> Proc:
        self.skip_ws()
        if self.consume_char("{"):
            inner = self.parse_proc()
            if not self.consume_char("}"):
                raise ParseError(f"expected '}}' at byte {self.pos}")
            return inner
        if self.consume_char("0"):
            return Nil()
        if self.consume_keyword("for"):
            if not self.consume_char("("):
                raise ParseError(f"expected '(' after for at byte {self.pos}")
            self.consume_char("$")
            binder = self.parse_ident()
            if binder is None:
                raise ParseError(f"expected input binder at byte {self.pos}")
            if not self.consume_span("<-"):
                raise ParseError(f"expected '<-' in input at byte {self.pos}")
            chan = self.parse_name()
            if not self.consume_char(")"):
                raise ParseError(f"expected ')' after input channel at byte {self.pos}")
            if not self.consume_char("{"):
                raise ParseError(f"expected '{{' for input body at byte {self.pos}")
            body = self.parse_proc()
            if not self.consume_char("}"):
                raise ParseError(f"expected '}}' after input body at byte {self.pos}")
            return RawRecv(chan, binder, body)
        if self.consume_char("*"):
            return Drop(self.parse_name())
        chan = self.parse_name()
        if not self.consume_char("!"):
            raise ParseError(f"expected '!' after leading name at byte {self.pos}")
        if not self.consume_char("("):
            raise ParseError(f"expected '(' after '!' at byte {self.pos}")
        payload = self.parse_proc()
        if not self.consume_char(")"):
            raise ParseError(f"expected ')' after output payload at byte {self.pos}")
        return Send(chan, payload)


def parse_rho_raw(text: str) -> Proc:
    parser = RhoTextParser(text)
    proc = parser.parse_proc()
    parser.skip_ws()
    if parser.pos != parser.n:
        raise ParseError(f"unexpected trailing rho input at byte {parser.pos}")
    return proc


def _single_drop_in_par(proc: Proc) -> Optional[Name]:
    """Return the dropped Name iff `proc` is a single Drop up to P | 0 = P."""
    found: List[Proc] = []

    def visit(p: Proc) -> None:
        if len(found) > 1:
            return
        if isinstance(p, Nil):
            return
        if isinstance(p, Par):
            for item in p.items:
                visit(item)
                if len(found) > 1:
                    return
            return
        found.append(p)

    visit(proc)
    if len(found) == 1 and isinstance(found[0], Drop):
        return found[0].name
    return None


def elaborate_rho(proc: Proc) -> Proc:
    """Resolve bound vs free names under strict-core rho scoping:
    - Each Recv introduces a unique binder_id shadowing outer binders.
    - A quote of a single drop (up to P | 0 = P) preserves outer scope.
    - Any other quote seals off outer receive binders (inner unbound names
      become rigid FreeNames, while inner Recv binders still bind within it).
    """
    next_id = 1
    bindings: List[Tuple[str, int]] = []

    def lookup(spelling: str, floor: int) -> Optional[int]:
        for idx in range(len(bindings) - 1, floor - 1, -1):
            if bindings[idx][0] == spelling:
                return bindings[idx][1]
        return None

    def elab_name(name: Name, floor: int) -> Name:
        if isinstance(name, RawVarName):
            bid = lookup(name.spelling, floor)
            if bid is not None:
                return BoundName(bid, name.spelling)
            return FreeName(name.spelling)
        if isinstance(name, Quote):
            if _single_drop_in_par(name.proc) is not None:
                return Quote(elab_proc(name.proc, floor))
            return Quote(elab_proc(name.proc, len(bindings)))
        return name

    def elab_proc(p: Proc, floor: int) -> Proc:
        nonlocal next_id
        if isinstance(p, Nil):
            return p
        if isinstance(p, Par):
            return Par(tuple(elab_proc(item, floor) for item in p.items))
        if isinstance(p, Send):
            return Send(elab_name(p.chan, floor), elab_proc(p.payload, floor))
        if isinstance(p, Drop):
            return Drop(elab_name(p.name, floor))
        if isinstance(p, RawRecv):
            chan = elab_name(p.chan, floor)
            bid = next_id
            next_id += 1
            bindings.append((p.binder, bid))
            body = elab_proc(p.body, floor)
            bindings.pop()
            return Recv(chan, bid, p.binder, body)
        return p

    return elab_proc(proc, 0)


def parse_and_elaborate(text: str, syntax: str) -> Proc:
    if syntax == "mrho":
        return elaborate_rho(parse_mrho_raw(text))
    if syntax == "rho":
        return elaborate_rho(parse_rho_raw(text))
    raise ValueError(f"unsupported syntax: {syntax}")


def ast_to_mrho(proc: Proc) -> str:
    """Emit alpha-safe .mrho for native lts:rho:transitions."""
    free_names: Set[str] = set()

    def collect_name(n: Name) -> None:
        if isinstance(n, FreeName):
            free_names.add(n.spelling)
        elif isinstance(n, Quote):
            collect_proc(n.proc)

    def collect_proc(p: Proc) -> None:
        if isinstance(p, Par):
            for it in p.items:
                collect_proc(it)
        elif isinstance(p, Send):
            collect_name(p.chan)
            collect_proc(p.payload)
        elif isinstance(p, Recv):
            collect_name(p.chan)
            collect_proc(p.body)
        elif isinstance(p, Drop):
            collect_name(p.name)

    collect_proc(proc)
    binder_map: Dict[int, str] = {}
    counter = 0

    def alloc(bid: int) -> str:
        nonlocal counter
        if bid in binder_map:
            return binder_map[bid]
        while True:
            cand = f"b{counter}"
            counter += 1
            if cand not in free_names and cand not in binder_map.values():
                binder_map[bid] = cand
                return cand

    def fmt_name(n: Name) -> str:
        if isinstance(n, BoundName):
            return f"${binder_map[n.binder_id]}"
        if isinstance(n, FreeName):
            return f"${n.spelling}"
        if isinstance(n, Quote):
            return f"(rho:quote {fmt_proc(n.proc)})"
        raise TypeError(n)

    def fmt_proc(p: Proc) -> str:
        if isinstance(p, Nil):
            return "rho:nil"
        if isinstance(p, Par):
            if not p.items:
                return "(rho:par)"
            return "(rho:par " + " ".join(fmt_proc(it) for it in p.items) + ")"
        if isinstance(p, Send):
            return f"(rho:send {fmt_name(p.chan)} {fmt_proc(p.payload)})"
        if isinstance(p, Recv):
            chan_s = fmt_name(p.chan)
            bname = alloc(p.binder_id)
            return f"(rho:recv {chan_s} ${bname} {fmt_proc(p.body)})"
        if isinstance(p, Drop):
            return f"(rho:drop {fmt_name(p.name)})"
        raise TypeError(p)

    return fmt_proc(proc)


# ---------------------------------------------------------------------------
# Independent Python Semantics Oracle (strict-core AND reflective two-sided)
# ---------------------------------------------------------------------------

def _flatten_par_items(proc: Proc) -> List[Proc]:
    out: List[Proc] = []

    def visit(p: Proc) -> None:
        if isinstance(p, Nil):
            return
        if isinstance(p, Par):
            for it in p.items:
                visit(it)
            return
        out.append(p)

    visit(proc)
    return out


def _canon_key_name(n: Name, db: Dict[int, int], depth: int, *, two_sided: bool) -> object:
    if isinstance(n, BoundName):
        return ("B", depth - db[n.binder_id])
    if isinstance(n, FreeName):
        return ("F", n.spelling)
    if isinstance(n, Quote):
        inner = _norm_proc(n.proc, two_sided=two_sided)
        if isinstance(inner, Drop):
            return _canon_key_name(inner.name, db, depth, two_sided=two_sided)
        return ("Q", _canon_key_proc(inner, db, depth, two_sided=two_sided))
    raise TypeError(n)


def _canon_key_proc(p: Proc, db: Dict[int, int], depth: int, *, two_sided: bool) -> object:
    p = _norm_proc(p, two_sided=two_sided)
    if isinstance(p, Nil):
        return ("0",)
    if isinstance(p, Par):
        sub = sorted(
            (_canon_key_proc(it, db, depth, two_sided=two_sided) for it in p.items),
            key=repr,
        )
        return ("|", tuple(sub))
    if isinstance(p, Send):
        return (
            "!",
            _canon_key_name(p.chan, db, depth, two_sided=two_sided),
            _canon_key_proc(p.payload, db, depth, two_sided=two_sided),
        )
    if isinstance(p, Recv):
        chan_k = _canon_key_name(p.chan, db, depth, two_sided=two_sided)
        inner_db = dict(db)
        inner_db[p.binder_id] = depth
        body_k = _canon_key_proc(p.body, inner_db, depth + 1, two_sided=two_sided)
        return ("?", chan_k, body_k)
    if isinstance(p, Drop):
        return ("*", _canon_key_name(p.name, db, depth, two_sided=two_sided))
    raise TypeError(p)


def _norm_name(n: Name, *, two_sided: bool) -> Name:
    if isinstance(n, Quote):
        inner = _norm_proc(n.proc, two_sided=two_sided)
        if isinstance(inner, Drop):
            return inner.name
        return Quote(inner)
    return n


def _norm_proc(p: Proc, *, two_sided: bool) -> Proc:
    if isinstance(p, Nil):
        return p
    if isinstance(p, Par):
        flat: List[Proc] = []
        for it in p.items:
            nit = _norm_proc(it, two_sided=two_sided)
            if isinstance(nit, Nil):
                continue
            if isinstance(nit, Par):
                flat.extend(nit.items)
            else:
                flat.append(nit)
        if not flat:
            return Nil()
        if len(flat) == 1:
            return flat[0]
        return Par(tuple(flat))
    if isinstance(p, Send):
        return Send(
            _norm_name(p.chan, two_sided=two_sided),
            _norm_proc(p.payload, two_sided=two_sided),
        )
    if isinstance(p, Recv):
        return Recv(
            _norm_name(p.chan, two_sided=two_sided),
            p.binder_id,
            p.hint,
            _norm_proc(p.body, two_sided=two_sided),
        )
    if isinstance(p, Drop):
        inner_n = _norm_name(p.name, two_sided=two_sided)
        if two_sided and isinstance(inner_n, Quote):
            return inner_n.proc
        return Drop(inner_n)
    raise TypeError(p)


def canonical_key(proc: Proc, *, two_sided: bool) -> object:
    """Alpha-invariant canonical structural key modulo Par ACU and
    one-sided (@(*n)=n) or two-sided (@(*n)=n, *(@P)=P) cancellation."""
    return _canon_key_proc(proc, {}, 0, two_sided=two_sided)


def _freshen_binders(proc: Proc, counter: List[int]) -> Proc:
    """Assign globally fresh binder_ids to every Recv in proc to make
    substitution capture-free even when payloads are duplicated."""
    remap: Dict[int, int] = {}

    def fn_name(n: Name) -> Name:
        if isinstance(n, BoundName) and n.binder_id in remap:
            return BoundName(remap[n.binder_id], n.hint)
        if isinstance(n, Quote):
            return Quote(fn_proc(n.proc))
        return n

    def fn_proc(p: Proc) -> Proc:
        if isinstance(p, Nil):
            return p
        if isinstance(p, Par):
            return Par(tuple(fn_proc(it) for it in p.items))
        if isinstance(p, Send):
            return Send(fn_name(p.chan), fn_proc(p.payload))
        if isinstance(p, Drop):
            return Drop(fn_name(p.name))
        if isinstance(p, Recv):
            chan = fn_name(p.chan)
            new_id = counter[0]
            counter[0] += 1
            old_prev = remap.get(p.binder_id)
            remap[p.binder_id] = new_id
            body = fn_proc(p.body)
            if old_prev is None:
                del remap[p.binder_id]
            else:
                remap[p.binder_id] = old_prev
            return Recv(chan, new_id, p.hint, body)
        return p

    return fn_proc(proc)


def _freshen_name(name: Name, counter: List[int]) -> Name:
    if isinstance(name, Quote):
        return Quote(_freshen_binders(name.proc, counter))
    return name


def _oracle_subst_name(
    name: Name, bid: int, repl_name: Name, payload: Proc, counter: List[int], *, two_sided: bool
) -> Name:
    if isinstance(name, BoundName):
        if name.binder_id == bid:
            return _freshen_name(repl_name, counter)
        return name
    if isinstance(name, Quote):
        inner = _oracle_subst_proc(name.proc, bid, repl_name, payload, counter, two_sided=two_sided)
        return _norm_name(Quote(inner), two_sided=two_sided)
    return name


def _oracle_subst_proc(
    proc: Proc, bid: int, repl_name: Name, payload: Proc, counter: List[int], *, two_sided: bool
) -> Proc:
    if isinstance(proc, Nil):
        return proc
    if isinstance(proc, Par):
        return _norm_proc(
            Par(
                tuple(
                    _oracle_subst_proc(it, bid, repl_name, payload, counter, two_sided=two_sided)
                    for it in proc.items
                )
            ),
            two_sided=two_sided,
        )
    if isinstance(proc, Send):
        return Send(
            _oracle_subst_name(proc.chan, bid, repl_name, payload, counter, two_sided=two_sided),
            _oracle_subst_proc(proc.payload, bid, repl_name, payload, counter, two_sided=two_sided),
        )
    if isinstance(proc, Recv):
        chan = _oracle_subst_name(proc.chan, bid, repl_name, payload, counter, two_sided=two_sided)
        if proc.binder_id == bid:
            return Recv(chan, proc.binder_id, proc.hint, proc.body)
        return Recv(
            chan,
            proc.binder_id,
            proc.hint,
            _oracle_subst_proc(proc.body, bid, repl_name, payload, counter, two_sided=two_sided),
        )
    if isinstance(proc, Drop):
        if isinstance(proc.name, BoundName) and proc.name.binder_id == bid:
            # In strict-core rho (--lang rhocalc), substituting payload Q into
            # *x produces Q directly (without reducing any static inner
            # Drop(Quote(R)) inside Q).
            # Under two-sided reflective cancellation, *(@Q) = Q and static
            # inner *(@R) also normalizes to R.
            fresh_payload = _freshen_binders(payload, counter)
            return _norm_proc(fresh_payload, two_sided=two_sided)
        new_n = _oracle_subst_name(proc.name, bid, repl_name, payload, counter, two_sided=two_sided)
        if two_sided and isinstance(new_n, Quote):
            return _norm_proc(new_n.proc, two_sided=True)
        return Drop(new_n)
    raise TypeError(proc)


def oracle_one_step(proc: Proc, *, two_sided: bool, counter: List[int]) -> List[Proc]:
    """Compute all one-step COMM successors of `proc`."""
    norm = _norm_proc(proc, two_sided=two_sided)
    comps = _flatten_par_items(norm)
    sends = [(i, c) for i, c in enumerate(comps) if isinstance(c, Send)]
    recvs = [(i, c) for i, c in enumerate(comps) if isinstance(c, Recv)]
    succs: Dict[object, Proc] = {}
    for si, send in sends:
        s_chan_k = _canon_key_name(send.chan, {}, 0, two_sided=two_sided)
        for ri, recv in recvs:
            r_chan_k = _canon_key_name(recv.chan, {}, 0, two_sided=two_sided)
            if s_chan_k != r_chan_k:
                continue
            repl_name = _norm_name(Quote(send.payload), two_sided=two_sided)
            body = _oracle_subst_proc(
                recv.body, recv.binder_id, repl_name, send.payload, counter, two_sided=two_sided
            )
            rebuilt = [c for idx, c in enumerate(comps) if idx not in (si, ri)]
            rebuilt.append(body)
            nxt = _norm_proc(Par(tuple(rebuilt)), two_sided=two_sided)
            nk = canonical_key(nxt, two_sided=two_sided)
            succs[nk] = nxt
    return list(succs.values())


def oracle_all_outcomes(
    initial: Proc,
    *,
    two_sided: bool,
    max_states: int = 128,
) -> Tuple[Set[object], int, bool, bool]:
    """Independent BFS over the Python semantics oracle.
    Returns (terminal_canonical_keys, visited_count, finished, cycle_detected).
    """
    counter = [100000]
    start = _freshen_binders(_norm_proc(initial, two_sided=two_sided), counter)
    start_k = canonical_key(start, two_sided=two_sided)
    visited: Dict[object, Proc] = {start_k: start}
    terminals: Set[object] = set()
    edges: Dict[object, Set[object]] = {}
    frontier: List[Tuple[object, Proc]] = [(start_k, start)]
    finished = True

    while frontier:
        if len(visited) >= max_states:
            finished = False
            break
        k, p = frontier.pop(0)
        succs = oracle_one_step(p, two_sided=two_sided, counter=counter)
        if not succs:
            terminals.add(k)
            edges[k] = set()
        else:
            skeys: Set[object] = set()
            for s in succs:
                sk = canonical_key(s, two_sided=two_sided)
                skeys.add(sk)
                if sk not in visited:
                    if len(visited) >= max_states:
                        finished = False
                        break
                    visited[sk] = s
                    frontier.append((sk, s))
            edges[k] = skeys

    cycle = _graph_has_cycle(edges)
    return terminals, len(visited), finished, cycle


def _graph_has_cycle(edges: Dict[object, Set[object]]) -> bool:
    color: Dict[object, int] = {}

    def dfs(u: object) -> bool:
        color[u] = 1
        for v in edges.get(u, ()):
            c = color.get(v, 0)
            if c == 1:
                return True
            if c == 0 and v in edges and dfs(v):
                return True
        color[u] = 2
        return False

    for node in list(edges.keys()):
        if color.get(node, 0) == 0 and dfs(node):
            return True
    return False


# ---------------------------------------------------------------------------
# Encoders: Elaborated AST -> Reflective 0-transform & 1-transform .tcalc
# ---------------------------------------------------------------------------

def encode_reflective_rho(proc: Proc) -> str:
    """Faithfully translate an elaborated rho Proc into reflective HO Transform
    syntax with ZERO fixed transforms:
      - Receiver `for(x <- n) P`:
          (await (vK. (clauses (take (Send n vK)) (make P))))
      - Send `n!(P)`: (Send n (@ P))
      - Drop `*n`: (* n)
      - Quote `@(P)`: (@ P)
      - Nil: (Nil)
      - Par: (Par P1 ... Pk)
    Does NOT pre-cancel `@(*...)`, `*(@...)`, or flatten `Par` in Python, so
    the engine's native two-sided `@`/`*` and open `Par` normalizers are
    genuinely exercised.
    """
    counter = [0]

    def enc_name(n: Name, scope: Dict[int, str]) -> str:
        if isinstance(n, BoundName):
            return scope[n.binder_id]
        if isinstance(n, FreeName):
            return f"(FreeName {n.spelling})"
        if isinstance(n, Quote):
            return f"(@ {enc_proc(n.proc, scope)})"
        raise TypeError(n)

    def enc_proc(p: Proc, scope: Dict[int, str]) -> str:
        if isinstance(p, Nil):
            return "(Nil)"
        if isinstance(p, Par):
            if not p.items:
                return "(Nil)"
            return "(Par " + " ".join(enc_proc(it, scope) for it in p.items) + ")"
        if isinstance(p, Send):
            return f"(Send {enc_name(p.chan, scope)} (@ {enc_proc(p.payload, scope)}))"
        if isinstance(p, Drop):
            return f"(* {enc_name(p.name, scope)})"
        if isinstance(p, Recv):
            chan_s = enc_name(p.chan, scope)
            v = f"v{counter[0]}"
            counter[0] += 1
            inner_scope = dict(scope)
            inner_scope[p.binder_id] = v
            body_s = enc_proc(p.body, inner_scope)
            return f"(await ({v}. (clauses (take (Send {chan_s} {v})) (make {body_s}))))"
        raise TypeError(p)

    return enc_proc(proc, {})


def _unwrap_bound_quote_drop(n: Name, scope_ids) -> Optional[BoundName]:
    """Unwrap structural `Quote(Drop(...))` retractions ONLY when they reduce
    to an in-scope bound name, matching `normalize-retractions` for twin binders
    without pre-cancelling static `Drop(Quote(P))` or free `Quote(Drop(a))`."""
    cur = n
    while isinstance(cur, Quote) and isinstance(cur.proc, Drop):
        cur = cur.proc.name
    if isinstance(cur, BoundName) and cur.binder_id in scope_ids:
        return cur
    return None


def encode_strict_zero_tf_rho(proc: Proc) -> str:
    """Faithfully translate an elaborated rho Proc into strict-core zero-transform
    HO Transform syntax using ordinary named constructors (`NQuote`/`PDrop`) and
    a single one-directional `(normal-cancel (NQuote (PDrop $x)) $x)` declaration:
      - Receiver `for(y <- n) P`:
          (await (vK. (clauses (take (Send n vK)) (make P[NQuote(vK)/y, vK/*y]))))
      - Send `n!(Q)`: (Send n Q)
      - Bound drop `*y` (or `*@{*y}`): vK (substituted directly in one step)
      - Static/free drop `*m`: (PDrop m) (so static `PDrop(NQuote(P))` stays inert!)
      - Quote `@(P)`: (NQuote P)
    Does NOT pre-cancel free `NQuote(PDrop(...))` or flatten `Par` in Python.
    """
    counter = [0]

    def enc_name(n: Name, scope: Dict[int, str]) -> str:
        if isinstance(n, BoundName):
            return f"(NQuote {scope[n.binder_id]})"
        if isinstance(n, FreeName):
            return f"(FreeName {n.spelling})"
        if isinstance(n, Quote):
            return f"(NQuote {enc_proc(n.proc, scope)})"
        raise TypeError(n)

    def enc_proc(p: Proc, scope: Dict[int, str]) -> str:
        if isinstance(p, Nil):
            return "(Nil)"
        if isinstance(p, Par):
            if not p.items:
                return "(Nil)"
            return "(Par " + " ".join(enc_proc(it, scope) for it in p.items) + ")"
        if isinstance(p, Send):
            return f"(Send {enc_name(p.chan, scope)} {enc_proc(p.payload, scope)})"
        if isinstance(p, Drop):
            bound = _unwrap_bound_quote_drop(p.name, scope)
            if bound is not None:
                return scope[bound.binder_id]
            return f"(PDrop {enc_name(p.name, scope)})"
        if isinstance(p, Recv):
            chan_s = enc_name(p.chan, scope)
            v = f"v{counter[0]}"
            counter[0] += 1
            inner_scope = dict(scope)
            inner_scope[p.binder_id] = v
            body_s = enc_proc(p.body, inner_scope)
            return f"(await ({v}. (clauses (take (Send {chan_s} {v})) (make {body_s}))))"
        raise TypeError(p)

    return enc_proc(proc, {})


def encode_one_transform_rho(proc: Proc) -> str:
    """Translate an elaborated rho Proc into the 1-transform presentation of
    examples/rho_in_one_transform.tcalc (`For` twin-binder + `(transform Comm ...)`
    + one-sided `(normal-cancel (Quote (Drop $x)) $x)`)."""
    counter = [0]

    def enc_name(n: Name, scope: Dict[int, Tuple[str, str]]) -> str:
        if isinstance(n, BoundName):
            return scope[n.binder_id][0]
        if isinstance(n, FreeName):
            return f"(FreeName {n.spelling})"
        if isinstance(n, Quote):
            return f"(Quote {enc_proc(n.proc, scope)})"
        raise TypeError(n)

    def enc_proc(p: Proc, scope: Dict[int, Tuple[str, str]]) -> str:
        if isinstance(p, Nil):
            return "(Nil)"
        if isinstance(p, Par):
            if not p.items:
                return "(Nil)"
            return "(Par " + " ".join(enc_proc(it, scope) for it in p.items) + ")"
        if isinstance(p, Send):
            return f"(Send {enc_name(p.chan, scope)} {enc_proc(p.payload, scope)})"
        if isinstance(p, Drop):
            bound = _unwrap_bound_quote_drop(p.name, scope)
            if bound is not None:
                return scope[bound.binder_id][1]
            return f"(Drop {enc_name(p.name, scope)})"
        if isinstance(p, Recv):
            chan_s = enc_name(p.chan, scope)
            x0 = f"x{counter[0]}"
            x1 = f"px{counter[0]}"
            counter[0] += 1
            inner_scope = dict(scope)
            inner_scope[p.binder_id] = (x0, x1)
            body_s = enc_proc(p.body, inner_scope)
            return f"(For {chan_s} ({x0}. ({x1}. {body_s})))"
        raise TypeError(p)

    return enc_proc(proc, {})


# ---------------------------------------------------------------------------
# Decoders: tcalc output lines -> elaborated Proc AST (for independent checks)
# ---------------------------------------------------------------------------

def _decode_reflective_name(expr: object, env: Dict[str, int], next_id: List[int]) -> Name:
    if isinstance(expr, str):
        if expr in env:
            return BoundName(env[expr], expr)
        raise ParseError(f"unbound name atom in reflective output: {expr!r}")
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "@":
        return Quote(_decode_reflective_proc(expr[1], env, next_id))
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "FreeName" and isinstance(expr[1], str):
        return FreeName(expr[1])
    raise ParseError(f"malformed reflective name: {expr!r}")


def _decode_reflective_proc(expr: object, env: Dict[str, int], next_id: List[int]) -> Proc:
    if not isinstance(expr, list) or not expr:
        raise ParseError(f"malformed reflective proc: {expr!r}")
    head = expr[0]
    if head == "Nil" and len(expr) == 1:
        return Nil()
    if head == "Par":
        return Par(tuple(_decode_reflective_proc(it, env, next_id) for it in expr[1:]))
    if head == "*" and len(expr) == 2:
        return Drop(_decode_reflective_name(expr[1], env, next_id))
    if head == "Send" and len(expr) == 3:
        chan = _decode_reflective_name(expr[1], env, next_id)
        payload_name = _decode_reflective_name(expr[2], env, next_id)
        # Reject unreduced `@(*n)` in Send's payload position before unwrapping `(@ P)`.
        if isinstance(payload_name, Quote) and isinstance(payload_name.proc, Drop):
            raise AssertionError(f"unreduced @(*...) in Send payload: {expr!r}")
        # Because Send carries (@ payload) and @(*n) = n, a non-Quote payload
        # name represents Drop(payload_name), while (@ P) represents P.
        payload = payload_name.proc if isinstance(payload_name, Quote) else Drop(payload_name)
        return Send(chan, payload)
    if head == "await" and len(expr) == 2:
        lam = expr[1]
        if not (isinstance(lam, list) and len(lam) == 2 and isinstance(lam[0], str) and lam[0].endswith(".")):
            raise ParseError(f"expected named binder in await, got {lam!r}")
        vname = lam[0][:-1]
        clauses = lam[1]
        if not (isinstance(clauses, list) and len(clauses) == 3 and clauses[0] == "clauses"):
            raise ParseError(f"expected (clauses (take ...) (make ...)), got {clauses!r}")
        take_c, make_c = clauses[1], clauses[2]
        if not (isinstance(take_c, list) and len(take_c) == 2 and take_c[0] == "take"):
            raise ParseError(f"malformed take clause in await: {take_c!r}")
        if not (isinstance(make_c, list) and len(make_c) == 2 and make_c[0] == "make"):
            raise ParseError(f"malformed make clause in await: {make_c!r}")
        send_pat = take_c[1]
        if not (isinstance(send_pat, list) and len(send_pat) == 3 and send_pat[0] == "Send" and send_pat[2] == vname):
            raise ParseError(f"malformed Send pattern in await take: {send_pat!r}")
        chan = _decode_reflective_name(send_pat[1], env, next_id)
        bid = next_id[0]
        next_id[0] += 1
        inner_env = dict(env)
        inner_env[vname] = bid
        body = _decode_reflective_proc(make_c[1], inner_env, next_id)
        return Recv(chan, bid, vname, body)
    raise ParseError(f"unknown reflective constructor: {expr!r}")


def decode_reflective_store_line(line: str) -> Proc:
    parsed = parse_sexprs(line)
    if len(parsed) != 1 or not isinstance(parsed[0], list) or not parsed[0]:
        raise ParseError(f"malformed store line: {line!r}")
    tag = parsed[0][0]
    if tag not in ("outcome", "state"):
        raise ParseError(f"expected (outcome ...) or (state ...), got {tag!r}")
    atoms = parsed[0][1:]
    if not atoms:
        return Nil()
    next_id = [1]
    decoded = [_decode_reflective_proc(a, {}, next_id) for a in atoms]
    for raw, proc in zip(atoms, decoded):
        if isinstance(proc, (Nil, Par)):
            raise AssertionError(f"open carrier invariant violated: top-level {raw!r} in {line!r}")
    return decoded[0] if len(decoded) == 1 else Par(tuple(decoded))


def _decode_strict_zero_tf_name(expr: object, env: Dict[str, int], next_id: List[int]) -> Name:
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "NQuote":
        if isinstance(expr[1], str) and expr[1] in env:
            return BoundName(env[expr[1]], expr[1])
        return Quote(_decode_strict_zero_tf_proc(expr[1], env, next_id))
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "FreeName" and isinstance(expr[1], str):
        return FreeName(expr[1])
    raise ParseError(f"malformed strict zero-transform name: {expr!r}")


def _decode_strict_zero_tf_proc(expr: object, env: Dict[str, int], next_id: List[int]) -> Proc:
    if isinstance(expr, str):
        if expr in env:
            return Drop(BoundName(env[expr], expr))
        raise ParseError(f"unbound proc atom in strict zero-transform output: {expr!r}")
    if not isinstance(expr, list) or not expr:
        raise ParseError(f"malformed strict zero-transform proc: {expr!r}")
    head = expr[0]
    if head == "Nil" and len(expr) == 1:
        return Nil()
    if head == "Par":
        return Par(tuple(_decode_strict_zero_tf_proc(it, env, next_id) for it in expr[1:]))
    if head == "PDrop" and len(expr) == 2:
        if (
            isinstance(expr[1], list)
            and len(expr[1]) == 2
            and expr[1][0] == "NQuote"
            and isinstance(expr[1][1], str)
            and expr[1][1] in env
        ):
            raise AssertionError(
                f"unreduced PDrop(NQuote({expr[1][1]})) for bound variable in strict output: {expr!r}"
            )
        return Drop(_decode_strict_zero_tf_name(expr[1], env, next_id))
    if head == "Send" and len(expr) == 3:
        return Send(
            _decode_strict_zero_tf_name(expr[1], env, next_id),
            _decode_strict_zero_tf_proc(expr[2], env, next_id),
        )
    if head == "await" and len(expr) == 2:
        lam = expr[1]
        if not (isinstance(lam, list) and len(lam) == 2 and isinstance(lam[0], str) and lam[0].endswith(".")):
            raise ParseError(f"expected named binder in strict await, got {lam!r}")
        vname = lam[0][:-1]
        clauses = lam[1]
        if not (isinstance(clauses, list) and len(clauses) == 3 and clauses[0] == "clauses"):
            raise ParseError(f"expected (clauses (take ...) (make ...)), got {clauses!r}")
        take_c, make_c = clauses[1], clauses[2]
        if not (isinstance(take_c, list) and len(take_c) == 2 and take_c[0] == "take"):
            raise ParseError(f"malformed take clause in strict await: {take_c!r}")
        if not (isinstance(make_c, list) and len(make_c) == 2 and make_c[0] == "make"):
            raise ParseError(f"malformed make clause in strict await: {make_c!r}")
        send_pat = take_c[1]
        if not (isinstance(send_pat, list) and len(send_pat) == 3 and send_pat[0] == "Send" and send_pat[2] == vname):
            raise ParseError(f"malformed Send pattern in strict await take: {send_pat!r}")
        chan = _decode_strict_zero_tf_name(send_pat[1], env, next_id)
        bid = next_id[0]
        next_id[0] += 1
        inner_env = dict(env)
        inner_env[vname] = bid
        body = _decode_strict_zero_tf_proc(make_c[1], inner_env, next_id)
        return Recv(chan, bid, vname, body)
    raise ParseError(f"unknown strict zero-transform constructor: {expr!r}")


def decode_strict_zero_tf_store_line(line: str) -> Proc:
    parsed = parse_sexprs(line)
    if len(parsed) != 1 or not isinstance(parsed[0], list) or not parsed[0]:
        raise ParseError(f"malformed store line: {line!r}")
    tag = parsed[0][0]
    if tag not in ("outcome", "state"):
        raise ParseError(f"expected (outcome ...) or (state ...), got {tag!r}")
    atoms = parsed[0][1:]
    if not atoms:
        return Nil()
    next_id = [1]
    decoded = [_decode_strict_zero_tf_proc(a, {}, next_id) for a in atoms]
    for raw, proc in zip(atoms, decoded):
        if isinstance(proc, (Nil, Par)):
            raise AssertionError(f"open carrier invariant violated: top-level {raw!r} in {line!r}")
    return decoded[0] if len(decoded) == 1 else Par(tuple(decoded))


def assert_engine_normal_form(proc: Proc, *, two_sided: bool, top_level: bool = True) -> None:
    """Assert engine output is ALREADY normal BEFORE Python canonical_key runs,
    so Python post-normalization can never mask a missing engine reduction."""
    def check_name(n: Name) -> None:
        if isinstance(n, Quote):
            if isinstance(n.proc, Drop):
                raise AssertionError(f"unreduced Quote(Drop(...)) in engine output: {n!r}")
            check_proc(n.proc, top=False)

    def check_proc(p: Proc, *, top: bool) -> None:
        if isinstance(p, Nil):
            return
        if isinstance(p, Par):
            if len(p.items) < 2:
                raise AssertionError(f"un-simplified Par with <2 items in engine output: {p!r}")
            for it in p.items:
                if isinstance(it, (Nil, Par)):
                    raise AssertionError(f"un-flattened Nil/Par inside Par in engine output: {p!r}")
                check_proc(it, top=False)
            return
        if isinstance(p, Drop):
            if two_sided and isinstance(p.name, Quote):
                raise AssertionError(f"unreduced Drop(Quote(...)) in two-sided engine output: {p!r}")
            check_name(p.name)
            return
        if isinstance(p, Send):
            check_name(p.chan)
            check_proc(p.payload, top=False)
            return
        if isinstance(p, Recv):
            check_name(p.chan)
            check_proc(p.body, top=False)
            return
        raise TypeError(p)

    check_proc(proc, top=top_level)


def _decode_one_tf_name(expr: object, env: Dict[str, Tuple[str, int]], next_id: List[int]) -> Name:
    if isinstance(expr, str):
        if expr in env and env[expr][0] == "name":
            return BoundName(env[expr][1], expr)
        raise ParseError(f"unbound name atom in 1-transform output: {expr!r}")
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "Quote":
        return Quote(_decode_one_tf_proc(expr[1], env, next_id))
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "FreeName" and isinstance(expr[1], str):
        return FreeName(expr[1])
    raise ParseError(f"malformed 1-transform name: {expr!r}")


def _decode_one_tf_proc(expr: object, env: Dict[str, Tuple[str, int]], next_id: List[int]) -> Proc:
    if isinstance(expr, str):
        if expr in env and env[expr][0] == "drop":
            return Drop(BoundName(env[expr][1], expr))
        raise ParseError(f"unbound proc atom in 1-transform output: {expr!r}")
    if not isinstance(expr, list) or not expr:
        raise ParseError(f"malformed 1-transform proc: {expr!r}")
    head = expr[0]
    if head == "Nil" and len(expr) == 1:
        return Nil()
    if head == "Par":
        return Par(tuple(_decode_one_tf_proc(it, env, next_id) for it in expr[1:]))
    if head == "Drop" and len(expr) == 2:
        return Drop(_decode_one_tf_name(expr[1], env, next_id))
    if head == "Send" and len(expr) == 3:
        return Send(
            _decode_one_tf_name(expr[1], env, next_id),
            _decode_one_tf_proc(expr[2], env, next_id),
        )
    if head == "For" and len(expr) == 3:
        chan = _decode_one_tf_name(expr[1], env, next_id)
        lam0 = expr[2]
        if not (isinstance(lam0, list) and len(lam0) == 2 and isinstance(lam0[0], str) and lam0[0].endswith(".")):
            raise ParseError(f"malformed outer binder in For: {lam0!r}")
        lam1 = lam0[1]
        if not (isinstance(lam1, list) and len(lam1) == 2 and isinstance(lam1[0], str) and lam1[0].endswith(".")):
            raise ParseError(f"malformed inner binder in For: {lam1!r}")
        v0 = lam0[0][:-1]
        v1 = lam1[0][:-1]
        bid = next_id[0]
        next_id[0] += 1
        inner_env = dict(env)
        inner_env[v0] = ("name", bid)
        inner_env[v1] = ("drop", bid)
        body = _decode_one_tf_proc(lam1[1], inner_env, next_id)
        return Recv(chan, bid, v0, body)
    raise ParseError(f"unknown 1-transform constructor: {expr!r}")


def decode_one_tf_store_line(line: str) -> Proc:
    parsed = parse_sexprs(line)
    if len(parsed) != 1 or not isinstance(parsed[0], list) or not parsed[0]:
        raise ParseError(f"malformed store line: {line!r}")
    tag = parsed[0][0]
    if tag not in ("outcome", "state"):
        raise ParseError(f"expected (outcome ...) or (state ...), got {tag!r}")
    atoms = parsed[0][1:]
    if not atoms:
        return Nil()
    next_id = [1]
    decoded = [_decode_one_tf_proc(a, {}, next_id) for a in atoms]
    for raw, proc in zip(atoms, decoded):
        if isinstance(proc, (Nil, Par)):
            raise AssertionError(f"open carrier invariant violated: top-level {raw!r} in {line!r}")
    return decoded[0] if len(decoded) == 1 else Par(tuple(decoded))


# ---------------------------------------------------------------------------
# Subprocess runner for CeTTa (--lang tcalc, --lang rhocalc, lts:rho)
# ---------------------------------------------------------------------------

def _split_he_result_set(inner: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    in_str = False
    i = 0
    while i < len(inner):
        c = inner[i]
        if in_str:
            if c == "\\" and i + 1 < len(inner):
                i += 2
                continue
            if c == '"':
                in_str = False
        else:
            if c == '"':
                in_str = True
            elif c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
            elif c == "," and depth == 0:
                part = inner[start:i].strip()
                if part:
                    parts.append(part)
                start = i + 1
        i += 1
    tail = inner[start:].strip()
    if tail:
        parts.append(tail)
    return parts


class CettaRunner:
    def __init__(self, cetta_bin: Path, work_dir: Path, timeout_s: float = 30.0) -> None:
        self.cetta_bin = cetta_bin.resolve(strict=True)
        self.work_dir = work_dir.resolve()
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.timeout_s = timeout_s
        self._seq = 0

    def _next_path(self, prefix: str, suffix: str) -> Path:
        self._seq += 1
        return self.work_dir / f"{prefix}_{self._seq:04d}{suffix}"

    def run(self, args: Sequence[str], *, allow_rc: Sequence[int] = (0,)) -> Tuple[int, str, str, float]:
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(self.cetta_bin), *args],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=self.timeout_s,
        )
        ms = (time.monotonic() - t0) * 1000.0
        if proc.returncode not in allow_rc:
            raise RuntimeError(
                f"cetta failed (rc={proc.returncode}): {args}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
        return proc.returncode, proc.stdout, proc.stderr, ms

    def run_tcalc_program(
        self,
        program_text: str,
        *,
        observe: str = "outcomes",
        tag: str = "prog",
    ) -> Dict[str, object]:
        path = self._next_path(tag, ".tcalc")
        path.write_text(program_text, encoding="utf-8")
        args = ["--lang", "tcalc"]
        if observe != "outcomes":
            args.extend(["--profile", f"observe={observe}"])
        args.append(str(path))
        _, stdout, stderr, ms = self.run(args)
        outcomes: List[str] = []
        states: List[str] = []
        explored = {"states": 0, "work": 0, "finished": False, "cycle": False}
        for line in stdout.splitlines():
            s = line.strip()
            if s.startswith("(outcome"):
                outcomes.append(s)
            elif s.startswith("(state"):
                states.append(s)
            elif s.startswith("(explored "):
                m_states = re.search(r"\(states (\d+)\)", s)
                m_work = re.search(r"\(work (\d+)\)", s)
                m_fin = re.search(r"\(finished (true|false)\)", s)
                m_cyc = re.search(r"\(cycle (true|false)\)", s)
                if m_states:
                    explored["states"] = int(m_states.group(1))
                if m_work:
                    explored["work"] = int(m_work.group(1))
                if m_fin:
                    explored["finished"] = m_fin.group(1) == "true"
                if m_cyc:
                    explored["cycle"] = m_cyc.group(1) == "true"
        return {
            "stdout": stdout,
            "stderr": stderr,
            "outcomes": outcomes,
            "states": states,
            "explored": explored,
            "ms": ms,
        }

    def run_native_rhocalc(
        self,
        source_text: str,
        syntax: str,
        *,
        source_path: Optional[Path] = None,
        reduction_limit: Optional[int] = None,
    ) -> Tuple[int, str, str, float]:
        if source_path is None:
            ext = ".mrho" if syntax == "mrho" else ".rho"
            source_path = self._next_path("native_rho", ext)
            source_path.write_text(source_text, encoding="utf-8")
        args = ["--lang", "rhocalc", "--syntax", syntax]
        if reduction_limit is not None:
            args.extend(["--rho-reduction-limit", str(reduction_limit)])
        args.append(str(source_path))
        return self.run(args, allow_rc=(0, 3))

    def native_one_step_frontier(self, procs: Sequence[Proc]) -> Tuple[List[List[Proc]], float]:
        if not procs:
            return [], 0.0
        lines = ["!(import! &self lts:rho)"]
        for idx, p in enumerate(procs):
            lines.append(f"!(Marker {idx})")
            lines.append(f"!(lts:rho:transitions {ast_to_mrho(p)})")
        script = self._next_path("lts_step", ".metta")
        script.write_text("\n".join(lines) + "\n", encoding="utf-8")
        _, stdout, _, ms = self.run(["--lang", "he", str(script)])
        results: List[List[Proc]] = [[] for _ in procs]
        current_idx: Optional[int] = None
        marker_re = re.compile(r"^\[\(Marker (\d+)\)\]$")
        for raw in (ln.strip() for ln in stdout.splitlines() if ln.strip()):
            if raw == "[()]":
                continue
            m = marker_re.match(raw)
            if m:
                current_idx = int(m.group(1))
                continue
            if current_idx is None:
                raise RuntimeError(f"unexpected HE output before Marker: {raw!r}")
            if not (raw.startswith("[") and raw.endswith("]")):
                raise RuntimeError(f"unexpected HE result set format: {raw!r}")
            inner = raw[1:-1].strip()
            if inner:
                for part in _split_he_result_set(inner):
                    results[current_idx].append(parse_and_elaborate(part, "mrho"))
        return results, ms

    def native_all_end_states(
        self,
        initial: Proc,
        *,
        max_states: int = 128,
    ) -> Tuple[Set[object], int, bool, bool, float]:
        init_k = canonical_key(initial, two_sided=False)
        visited: Dict[object, Proc] = {init_k: initial}
        terminals: Set[object] = set()
        edges: Dict[object, Set[object]] = {}
        frontier: List[Tuple[object, Proc]] = [(init_k, initial)]
        total_ms = 0.0
        finished = True

        while frontier:
            if len(visited) >= max_states:
                finished = False
                break
            batch_keys = [k for k, _ in frontier]
            batch_procs = [p for _, p in frontier]
            succ_lists, ms = self.native_one_step_frontier(batch_procs)
            total_ms += ms
            next_frontier: List[Tuple[object, Proc]] = []
            for key, succs in zip(batch_keys, succ_lists):
                if not succs:
                    terminals.add(key)
                    edges[key] = set()
                else:
                    skeys: Set[object] = set()
                    for s in succs:
                        sk = canonical_key(s, two_sided=False)
                        skeys.add(sk)
                        if sk not in visited:
                            if len(visited) >= max_states:
                                finished = False
                                break
                            visited[sk] = s
                            next_frontier.append((sk, s))
                    edges[key] = skeys
            frontier = next_frontier

        return terminals, len(visited), finished, _graph_has_cycle(edges), total_ms


def build_reflective_tcalc(proc: Proc, *, budget: int = 100000) -> str:
    body = encode_reflective_rho(proc)
    text = f"{REFLECTIVE_HEADER}(budget {budget})\n{body}\n"
    # Verify invariant: zero fixed transforms and zero normal-cancel declarations.
    for ln in text.splitlines():
        s = ln.strip()
        assert not s.startswith("(transform "), f"unexpected fixed transform: {s}"
        assert not s.startswith("(normal-cancel "), f"unexpected normal-cancel: {s}"
    return text


def build_strict_zero_tf_tcalc(proc: Proc, *, budget: int = 100000) -> str:
    body = encode_strict_zero_tf_rho(proc)
    text = f"{STRICT_ZERO_TF_HEADER}(budget {budget})\n{body}\n"
    # Verify invariant: zero fixed transforms (only one named normal-cancel).
    for ln in text.splitlines():
        s = ln.strip()
        assert not s.startswith("(transform "), f"unexpected fixed transform: {s}"
    return text


def build_one_transform_tcalc(proc: Proc, *, budget: int = 100000) -> str:
    body = encode_one_transform_rho(proc)
    return f"{ONE_TRANSFORM_HEADER}(budget {budget})\n{body}\n"


# ---------------------------------------------------------------------------
# 48 Deterministic Generated Name Cases (matching check_space_program_parity)
# ---------------------------------------------------------------------------

def generate_48_name_cases(seed: int = 20261226) -> List[Tuple[str, str, str, str]]:
    """Generate 48 deterministic structural name-equivalence cases covering:
    - dynamic @(*(@(P))) = @(P) with 0-padded/nested Par bags
    - 2-hop dynamic @(*a) chains
    - quoted bag ACU + alpha-equivalence under binders inside quotes
    - shadowed binders + dynamic drop + reordered quoted bags
    - nondeterministic races on dynamically constructed equal channels
    - negative controls: genuinely distinct quoted channels that must NOT match
    """
    rng = random.Random(seed)
    atoms = [
        "@{0}!(0)",
        "for ($u <- @{0}) { 0 }",
        "@{@{0}!(0)}!(0)",
        "*@{0}",
        "for ($v <- @{@{0}!(0)}) { *$v }",
        "@{@{0}!(0)}!(@{0}!(0))",
    ]
    base_chans = [
        "@{0}",
        "@{@{0}!(0)}",
        "@{*@{0}}",
    ]

    def pad_par(items: Sequence[str], nested: bool = True) -> str:
        xs = list(items)
        for _ in range(rng.randint(0, 2)):
            xs.insert(rng.randint(0, len(xs)), "0")
        rng.shuffle(xs)
        if nested and len(xs) >= 3 and rng.random() < 0.6:
            cut = rng.randint(1, len(xs) - 1)
            left = " | ".join(xs[:cut])
            right = " | ".join(xs[cut:])
            return f"{{{left}}} | {{{right}}}"
        return " | ".join(xs)

    cases: List[Tuple[str, str, str, str]] = []
    for i in range(48):
        kind = i % 6
        subset = rng.sample(atoms, k=rng.randint(2, 3))
        b = rng.choice(base_chans)
        if kind == 0:
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            payload = rng.choice(["0", "@{0}!(0)", "*@{0}"])
            src = (
                f"for ($x <- {b}) {{ $x!({payload}) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ *$y }}"
            )
            desc = "dynamic @(*a) + quoted Par normalization"
        elif kind == 1:
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            p3 = pad_par(subset[:2])
            src = (
                f"for ($x <- @{{0}}) {{ @{{{p3}}}!(*$x) }} | "
                f"@{{0}}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p3}}}) {{ $y!(0) }} | "
                f"for ($z <- @{{{p2}}}) {{ 0 }}"
            )
            desc = "2-hop dynamic @(*a) chain"
        elif kind == 2:
            q_items = [
                "for ($k <- @{0}) { *$k }",
                f"@{{0}}!({rng.choice(['0', '*@{0}'])})",
                rng.choice(subset),
            ]
            p1 = pad_par(q_items)
            p2 = pad_par(q_items)
            src = f"for ($x <- @{{{p1}}}) {{ 0 }} | @{{{p2}}}!(0)"
            desc = "quoted bag ACU + binder alpha"
        elif kind == 3:
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            src = (
                f"for ($x <- {b}) {{ for ($x <- $x) {{ *$x }} }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"@{{{p2}}}!(@{{0}}!(0))"
            )
            desc = "shadowing + dynamic @(*a) + quoted Par"
        elif kind == 4:
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            p3 = pad_par(subset)
            src = (
                f"for ($x <- {b}) {{ $x!(0) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ @{{0}}!(0) }} | "
                f"for ($z <- @{{{p3}}}) {{ * @{{0}} }}"
            )
            desc = "nondet race on dynamic equal channels"
        else:
            other = [a for a in atoms if a not in subset][0]
            p1 = pad_par(subset)
            p2 = pad_par(list(subset) + [other])
            src = (
                f"for ($x <- {b}) {{ $x!(0) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ 0 }}"
            )
            desc = "distinct dynamic channels negative control"
        cases.append((f"name_case_{i:02d}", "rho", src, desc))
    return cases


# ---------------------------------------------------------------------------
# Case evaluation: Reflective 0-transform vs 1-transform vs Native vs Oracle
# ---------------------------------------------------------------------------

def evaluate_rho_case(
    runner: CettaRunner,
    label: str,
    source_text: str,
    syntax: str,
    *,
    source_path: Optional[Path] = None,
    budget: int = 100000,
    reduction_limit: Optional[int] = None,
    check_one_transform: bool = True,
    check_native: bool = True,
) -> Dict[str, object]:
    ast = parse_and_elaborate(source_text, syntax)

    # 1. Independent Python semantics oracles (both one-sided strict-core and
    #    two-sided reflective).
    ora_strict_keys, ora_strict_vis, ora_strict_fin, ora_strict_cyc = oracle_all_outcomes(
        ast, two_sided=False, max_states=128
    )
    ora_refl_keys, ora_refl_vis, ora_refl_fin, ora_refl_cyc = oracle_all_outcomes(
        ast, two_sided=True, max_states=128
    )
    static_drop_split = (
        ora_strict_keys != ora_refl_keys
        or ora_strict_cyc != ora_refl_cyc
    )

    row: Dict[str, object] = {
        "label": label,
        "status": "FAIL",
        "static_drop_split": static_drop_split,
        "strict_states": None,
        "strict_work": None,
        "strict_ms": None,
        "refl_states": None,
        "refl_work": None,
        "refl_ms": None,
        "one_tf_states": None,
        "one_tf_work": None,
        "one_tf_ms": None,
        "native_ms": None,
        "note": "",
    }

    # 2a. Run strict-core zero-transform HO Transform (ordinary NQuote/PDrop +
    #     single normal-cancel, ZERO fixed transforms) — must match native floor
    #     on ALL 66/66 cases including static drop(quote(P))!
    strict_prog = build_strict_zero_tf_tcalc(ast, budget=min(budget, 2000) if ora_strict_cyc else budget)
    strict_res = runner.run_tcalc_program(strict_prog, observe="outcomes", tag="strict0")
    strict_exp = strict_res["explored"]
    assert isinstance(strict_exp, dict)
    row["strict_states"] = strict_exp["states"]
    row["strict_work"] = strict_exp["work"]
    row["strict_ms"] = round(float(strict_res["ms"]), 2)
    strict_out_lines = strict_res["outcomes"]
    assert isinstance(strict_out_lines, list)
    strict_asts = [decode_strict_zero_tf_store_line(ln) for ln in strict_out_lines]
    for a in strict_asts:
        assert_engine_normal_form(a, two_sided=False)
    strict_keys = {canonical_key(a, two_sided=False) for a in strict_asts}

    # 2b. Run two-sided reflective zero-transform HO Transform (native @/*,
    #     ZERO fixed transforms, ZERO normal-cancel declarations).
    refl_prog = build_reflective_tcalc(ast, budget=min(budget, 2000) if ora_refl_cyc else budget)
    refl_res = runner.run_tcalc_program(refl_prog, observe="outcomes", tag="refl")
    refl_exp = refl_res["explored"]
    assert isinstance(refl_exp, dict)
    row["refl_states"] = refl_exp["states"]
    row["refl_work"] = refl_exp["work"]
    row["refl_ms"] = round(float(refl_res["ms"]), 2)

    refl_out_lines = refl_res["outcomes"]
    assert isinstance(refl_out_lines, list)
    refl_asts = [decode_reflective_store_line(ln) for ln in refl_out_lines]
    for a in refl_asts:
        assert_engine_normal_form(a, two_sided=True)
    refl_keys = {canonical_key(a, two_sided=True) for a in refl_asts}

    # 3. Run 1-transform rho_in_one_transform encoding (optional)
    one_tf_keys: Optional[Set[object]] = None
    one_tf_exp: Optional[Dict[str, object]] = None
    if check_one_transform:
        tf_prog = build_one_transform_tcalc(ast, budget=min(budget, 2000) if ora_strict_cyc else budget)
        tf_res = runner.run_tcalc_program(tf_prog, observe="outcomes", tag="one_tf")
        one_tf_exp = tf_res["explored"]
        assert isinstance(one_tf_exp, dict)
        row["one_tf_states"] = one_tf_exp["states"]
        row["one_tf_work"] = one_tf_exp["work"]
        row["one_tf_ms"] = round(float(tf_res["ms"]), 2)
        tf_lines = tf_res["outcomes"]
        assert isinstance(tf_lines, list)
        one_tf_asts = [decode_one_tf_store_line(ln) for ln in tf_lines]
        for a in one_tf_asts:
            assert_engine_normal_form(a, two_sided=False)
        one_tf_keys = {canonical_key(a, two_sided=False) for a in one_tf_asts}

    # 4. Run native --lang rhocalc (optional)
    nat_keys: Optional[Set[object]] = None
    nat_cyc = False
    nat_rc = 0
    if check_native:
        nat_rc, nat_out, _, nat_ms = runner.run_native_rhocalc(
            source_text, syntax, source_path=source_path, reduction_limit=reduction_limit
        )
        row["native_ms"] = round(nat_ms, 2)
        nat_keys, _, nat_fin, nat_cyc, _ = runner.native_all_end_states(ast, max_states=128)
        if nat_rc == 0:
            nat_res_ast = parse_and_elaborate(nat_out.strip(), syntax)
            nat_res_key = canonical_key(nat_res_ast, two_sided=False)
            if nat_res_key not in nat_keys:
                row["note"] = "native single-run residual missing from lts:rho terminal set"
                return row

    # 5. Divergent self-recreation handling
    if ora_refl_cyc or ora_strict_cyc:
        strict_ok = bool(strict_exp["cycle"]) and len(strict_keys) == 0 and ora_strict_cyc
        refl_ok = bool(refl_exp["cycle"]) and len(refl_keys) == 0 and ora_refl_cyc
        tf_ok = True if one_tf_exp is None else (bool(one_tf_exp["cycle"]) and len(one_tf_keys or set()) == 0)
        nat_ok = True if not check_native else (nat_rc == 3 and nat_cyc and len(nat_keys or set()) == 0)
        if strict_ok and refl_ok and tf_ok and nat_ok:
            row["status"] = "PASS"
            row["note"] = "divergent self-recreation: cycle=true, 0 terminal outcomes across all 4 engines"
        else:
            row["note"] = (
                f"divergence mismatch: strict0_cyc={strict_exp['cycle']}/outs={len(strict_keys)}, "
                f"refl_cyc={refl_exp['cycle']}/outs={len(refl_keys)}, "
                f"one_tf_cyc={one_tf_exp['cycle'] if one_tf_exp else None}, nat_rc={nat_rc}/cyc={nat_cyc}"
            )
        return row

    # 6. Terminating verification
    problems: List[str] = []
    if not (ora_strict_fin and bool(strict_exp["finished"]) and strict_keys == ora_strict_keys):
        problems.append(
            f"strict 0-tf != strict-core oracle (got {len(strict_keys)} vs expected {len(ora_strict_keys)}; "
            f"finished={strict_exp['finished']}; raw={strict_out_lines})"
        )
    if check_native and nat_keys is not None and strict_keys != nat_keys:
        problems.append("strict 0-tf != native --lang rhocalc")
    if check_one_transform and one_tf_keys is not None and strict_keys != one_tf_keys:
        problems.append("strict 0-tf != one-transform")
    if not (ora_refl_fin and bool(refl_exp["finished"]) and refl_keys == ora_refl_keys):
        problems.append(
            f"two-sided reflective != two-sided oracle (got {len(refl_keys)} vs expected {len(ora_refl_keys)}; "
            f"finished={refl_exp['finished']}; raw={refl_out_lines})"
        )
    if check_one_transform and one_tf_exp is not None and one_tf_keys is not None:
        if not (ora_strict_fin and bool(one_tf_exp["finished"]) and one_tf_keys == ora_strict_keys):
            problems.append(
                f"one-transform != strict-core oracle (got {len(one_tf_keys)} vs {len(ora_strict_keys)})"
            )
    if check_native and nat_keys is not None:
        if nat_keys != ora_strict_keys:
            problems.append(
                f"native --lang rhocalc != strict-core oracle (got {len(nat_keys)} vs {len(ora_strict_keys)})"
            )

    if not static_drop_split:
        # No inert static drop(quote(P)): strict-core and two-sided outcomes
        # MUST match identically across all engines!
        if check_native and nat_keys is not None and refl_keys != nat_keys:
            problems.append("two-sided reflective != native on static-drop-free program")
        if check_one_transform and one_tf_keys is not None and refl_keys != one_tf_keys:
            problems.append("two-sided reflective != one-transform on static-drop-free program")

    if problems:
        row["status"] = "FAIL"
        row["note"] = "; ".join(problems)
    elif static_drop_split:
        row["status"] = "PASS_SPLIT"
        row["note"] = (
            f"strict 0-tf == native == 1-tf ({len(strict_keys)} inert out); "
            f"two-sided @/* 0-tf reduced *(@P)->P ({len(refl_keys)} out)"
        )
    else:
        row["status"] = "PASS"
        n_out = len(strict_keys)
        row["note"] = f"exact 4-way parity ({n_out} outcome{'s' if n_out != 1 else ''})"
    return row


# ---------------------------------------------------------------------------
# Core reflective primitives & mandatory wrong-twin negative controls
# ---------------------------------------------------------------------------

def outcome_atoms(line: str) -> List[object]:
    """Parse an `(outcome ATOM1 ATOM2 ...)` line into its top-level S-expr atoms."""
    parsed = parse_sexprs(line)
    assert len(parsed) == 1 and isinstance(parsed[0], list) and parsed[0] and parsed[0][0] == "outcome", (
        f"malformed outcome line: {line!r}"
    )
    return parsed[0][1:]


def atom_heads(atoms: Sequence[object]) -> List[str]:
    return [a[0] for a in atoms if isinstance(a, list) and a and isinstance(a[0], str)]


def run_wrong_twins_and_primitives(runner: CettaRunner) -> List[Dict[str, object]]:
    results: List[Dict[str, object]] = []

    def check(name: str, program: str, predicate, desc: str) -> None:
        # Verify zero fixed transforms on every reflective primitive & negative control.
        for ln in program.splitlines():
            s = ln.strip()
            assert not s.startswith("(transform "), f"{name}: unexpected fixed transform"
            assert not s.startswith("(normal-cancel "), f"{name}: unexpected normal-cancel"
        res = runner.run_tcalc_program(program, observe="outcomes", tag=name)
        exp = res["explored"]
        assert isinstance(exp, dict)
        parsed_outcomes = [outcome_atoms(ln) for ln in res["outcomes"]]
        ok, detail = predicate(res, parsed_outcomes)
        results.append({
            "label": name,
            "status": "PASS" if ok else "FAIL",
            "refl_states": exp["states"],
            "refl_work": exp["work"],
            "refl_ms": round(float(res["ms"]), 2),
            "note": f"{desc} | {detail}",
        })

    # WT1: Missing message -> receiver stays waiting, target output never appears at top level
    check(
        "wt1_missing_message_stays_waiting",
        REFLECTIVE_HEADER + "(await (x. (clauses (take (Send (a) x)) (make (Got x)))))\n",
        lambda r, outs: (
            r["explored"]["states"] == 1
            and len(outs) == 1
            and atom_heads(outs[0]) == ["await"],
            f"heads={[atom_heads(o) for o in outs]}",
        ),
        "missing message leaves await waiting with no top-level Got",
    )

    # WT2: Channel mismatch -> zero firings
    check(
        "wt2_channel_mismatch_zero_firings",
        REFLECTIVE_HEADER
        + "(Send (a) (@ (Payload)))\n"
        + "(await (x. (clauses (take (Send (b) x)) (make (Fired x)))))\n",
        lambda r, outs: (
            r["explored"]["states"] == 1
            and len(outs) == 1
            and sorted(atom_heads(outs[0])) == ["Send", "await"]
            and ["Send", ["a"], ["@", ["Payload"]]] in outs[0],
            f"heads={[atom_heads(o) for o in outs]}",
        ),
        "channel a != b produces 0 firings and no top-level Fired",
    )

    # WT3a: Linear race (1 receiver, 2 messages) -> exactly 2 mutually exclusive outcomes
    check(
        "wt3a_linear_race_two_messages_one_receiver",
        REFLECTIVE_HEADER
        + "(Send (a) (@ (One)))\n"
        + "(Send (a) (@ (Two)))\n"
        + "(await (x. (clauses (take (Send (a) x)) (make (Won x)))))\n",
        lambda r, outs: (
            len(outs) == 2
            and all("await" not in atom_heads(o) for o in outs)
            and sum(
                ["Won", ["@", ["One"]]] in o and ["Send", ["a"], ["@", ["Two"]]] in o
                and ["Won", ["@", ["Two"]]] not in o
                for o in outs
            ) == 1
            and sum(
                ["Won", ["@", ["Two"]]] in o and ["Send", ["a"], ["@", ["One"]]] in o
                and ["Won", ["@", ["One"]]] not in o
                for o in outs
            ) == 1,
            f"outcomes={r['outcomes']}",
        ),
        "linear await fires once across 2 competing messages (never both)",
    )

    # WT3b: Linear race (2 receivers, 1 message) -> exactly 2 mutually exclusive outcomes
    check(
        "wt3b_linear_race_two_receivers_one_message",
        REFLECTIVE_HEADER
        + "(Send (a) (@ (Msg)))\n"
        + "(await (x. (clauses (take (Send (a) x)) (make (Left x)))))\n"
        + "(await (y. (clauses (take (Send (a) y)) (make (Right y)))))\n",
        lambda r, outs: (
            len(outs) == 2
            and sum(
                ["Left", ["@", ["Msg"]]] in o
                and "Right" not in atom_heads(o)
                and atom_heads(o).count("await") == 1
                for o in outs
            ) == 1
            and sum(
                ["Right", ["@", ["Msg"]]] in o
                and "Left" not in atom_heads(o)
                and atom_heads(o).count("await") == 1
                for o in outs
            ) == 1,
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "2 competing linear awaits on 1 message give 2 exclusive outcomes",
    )

    # WT4a/b: Quoted receiver inert until activated by (* ...); positive & negative twins
    check(
        "wt4a_quoted_receiver_activated_at_dest_positive",
        REFLECTIVE_HEADER
        + "(Send (install) (@ (await (y. (clauses (take (Send (work) y)) (make (Done y)))))))\n"
        + "(await (x. (clauses (take (Send (install) x)) (make (* x)))))\n"
        + "(Send (work) (@ (Water)))\n",
        lambda r, outs: (
            outs == [[["Done", ["@", ["Water"]]]]],
            f"outcomes={r['outcomes']}",
        ),
        "quoted await activates after (* x) and serves work channel",
    )
    check(
        "wt4b_quoted_receiver_unactivated_stays_inert_negative",
        REFLECTIVE_HEADER
        + "(Send (install) (@ (await (y. (clauses (take (Send (work) y)) (make (Done y)))))))\n"
        + "(await (x. (clauses (take (Send (install) x)) (make (Stored x)))))\n"
        + "(Send (work) (@ (Water)))\n",
        lambda r, outs: (
            len(outs) == 1
            and sorted(atom_heads(outs[0])) == ["Send", "Stored"]
            and "Done" not in atom_heads(outs[0])
            and ["Send", ["work"], ["@", ["Water"]]] in outs[0],
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "quoted await without (* x) stays inert and never consumes work",
    )

    # WT5a/b/c: Capture-avoidance twins (free name y must not be captured by inner binder y,
    # and distinct-vs-shadowed nested receivers select the exact intended channel)
    check(
        "wt5a_capture_avoidance_free_name_preserved",
        REFLECTIVE_HEADER
        + "(Send (c1) (FreeName y))\n"
        + "(Send (c2) (@ (Inner)))\n"
        + "(await (x. (clauses (take (Send (c1) x))\n"
        + "  (make (await (y. (clauses (take (Send (c2) y)) (make (Pair x y)))))))))\n",
        lambda r, outs: (
            outs == [[["Pair", ["FreeName", "y"], ["@", ["Inner"]]]]],
            f"outcomes={r['outcomes']}",
        ),
        "outer x=(FreeName y) is not captured by inner binder y",
    )
    check(
        "wt5b_nested_shadowed_receiver_positive_vs_wrong_channel",
        REFLECTIVE_HEADER
        + "(Send (@ (Nil)) (@ (Send (outer) (@ (Nil)))))\n"
        + "(Send (@ (Send (outer) (@ (Nil)))) (@ (InnerHit)))\n"
        + "(await (v0. (clauses (take (Send (@ (Nil)) v0))\n"
        + "  (make (await (v1. (clauses (take (Send v0 v1)) (make (* v1)))))))))\n",
        lambda r, outs: (
            outs == [[["InnerHit"]]],
            f"outcomes={r['outcomes']}",
        ),
        "nested distinct-binder receiver forwards outer channel to inner take",
    )
    check(
        "wt5c_nested_receiver_wrong_inner_channel_negative",
        REFLECTIVE_HEADER
        + "(Send (@ (Nil)) (@ (Send (outer) (@ (Nil)))))\n"
        + "(Send (@ (Send (other) (@ (Nil)))) (@ (InnerHit)))\n"
        + "(await (v0. (clauses (take (Send (@ (Nil)) v0))\n"
        + "  (make (await (v1. (clauses (take (Send v0 v1)) (make (* v1)))))))))\n",
        lambda r, outs: (
            len(outs) == 1
            and sorted(atom_heads(outs[0])) == ["Send", "await"]
            and "InnerHit" not in atom_heads(outs[0]),
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "nested receiver on mismatched inner channel stays waiting",
    )

    check(
        "wt5d_same_name_binder_shadowing_literal",
        REFLECTIVE_HEADER
        + "(Send (c1) (@ (Outer)))\n"
        + "(Send (c2) (@ (Inner)))\n"
        + "(await (x. (clauses (take (Send (c1) x))\n"
        + "  (make (await (x. (clauses (take (Send (c2) x)) (make (InnerOnly x)))))))))\n",
        lambda r, outs: (
            outs == [[["InnerOnly", ["@", ["Inner"]]]]],
            f"outcomes={r['outcomes']}",
        ),
        "literal same-name inner binder (x. ...) shadows outer (x. ...) in make",
    )

    # WT6: Persistent whenever vs linear await twin
    check(
        "wt6_whenever_persistent_serves_both_messages",
        REFLECTIVE_HEADER
        + "(whenever (x. (clauses (take (Send (chan) x)) (make (Got x)))))\n"
        + "(Send (chan) (@ (A)))\n"
        + "(Send (chan) (@ (B)))\n",
        lambda r, outs: (
            len(outs) == 1
            and len(outs[0]) == 3
            and ["Got", ["@", ["A"]]] in outs[0]
            and ["Got", ["@", ["B"]]] in outs[0]
            and "whenever" in atom_heads(outs[0])
            and "Send" not in atom_heads(outs[0]),
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "persistent whenever consumes both messages and remains active",
    )

    # WT7a/b: Binderless await positive & negative twins
    check(
        "wt7a_binderless_await_positive",
        REFLECTIVE_HEADER
        + "(go)\n"
        + "(await (take (go)) (make (tea)))\n",
        lambda r, outs: (
            outs == [[["tea"]]],
            f"outcomes={r['outcomes']}",
        ),
        "binderless await fires when (go) is present",
    )
    check(
        "wt7b_binderless_await_negative",
        REFLECTIVE_HEADER
        + "(stop)\n"
        + "(await (take (go)) (make (tea)))\n",
        lambda r, outs: (
            r["explored"]["states"] == 1
            and len(outs) == 1
            and sorted(atom_heads(outs[0])) == ["await", "stop"]
            and "tea" not in atom_heads(outs[0]),
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "binderless await does not fire on (stop)",
    )

    # WT8: Distinct quoted names negative control
    check(
        "wt8_distinct_quoted_channels_negative",
        REFLECTIVE_HEADER
        + "(Send (@ (Send (@ (Nil)) (@ (Nil)))) (@ (Payload)))\n"
        + "(await (x. (clauses (take (Send (@ (Nil)) x)) (make (Wrong x)))))\n",
        lambda r, outs: (
            r["explored"]["states"] == 1
            and len(outs) == 1
            and sorted(atom_heads(outs[0])) == ["Send", "await"]
            and "Wrong" not in atom_heads(outs[0]),
            f"heads={[sorted(atom_heads(o)) for o in outs]}",
        ),
        "distinct quoted channels @(@0!(0)) != @0 never match",
    )

    # WT9a/b: Two-sided inverse pattern matching (@ x) against (@ (Done)) and (FreeName k)
    check(
        "wt9a_inverse_pattern_quote_matches_quote",
        REFLECTIVE_HEADER
        + "(Send (a) (@ (Done)))\n"
        + "(await (x. (clauses (take (Send (a) (@ x))) (make x))))\n",
        lambda r, outs: (
            outs == [[["Done"]]],
            f"outcomes={r['outcomes']}",
        ),
        "inverse pattern (@ x) matches (@ (Done)) with x = (Done)",
    )
    check(
        "wt9b_inverse_pattern_quote_inverts_freename",
        REFLECTIVE_HEADER
        + "(Send (a) (FreeName k))\n"
        + "(await (x. (clauses (take (Send (a) (@ x))) (make x))))\n",
        lambda r, outs: (
            outs == [[["*", ["FreeName", "k"]]]],
            f"outcomes={r['outcomes']}",
        ),
        "inverse pattern (@ x) matches (FreeName k) with x = (* (FreeName k))",
    )

    # WT10a/b: Explicit contrast between two-sided native @/* cancellation and
    # one-directional named-constructor retraction (NQuote/PDrop)
    check(
        "wt10a_native_at_star_cancels_both_directions",
        REFLECTIVE_HEADER
        + "(Both (* (@ (Ping))) (@ (* (FreeName k))))\n",
        lambda r, outs: (
            outs == [[["Both", ["Ping"], ["FreeName", "k"]]]],
            f"outcomes={r['outcomes']}",
        ),
        "native @/* cancels both *(@P)=P and @(*k)=k",
    )
    one_dir_prog = (
        REFLECTIVE_HEADER
        + "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        + "(Both (PDrop (NQuote (Ping))) (NQuote (PDrop (FreeName k))))\n"
    )
    one_dir_res = runner.run_tcalc_program(one_dir_prog, observe="outcomes", tag="wt10b_one_dir")
    one_dir_exp = one_dir_res["explored"]
    assert isinstance(one_dir_exp, dict)
    one_dir_outs = [outcome_atoms(ln) for ln in one_dir_res["outcomes"]]
    one_dir_ok = one_dir_outs == [[["Both", ["PDrop", ["NQuote", ["Ping"]]], ["FreeName", "k"]]]]
    results.append({
        "label": "wt10b_named_nquote_pdrop_cancels_one_direction_only",
        "status": "PASS" if one_dir_ok else "FAIL",
        "refl_states": one_dir_exp["states"],
        "refl_work": one_dir_exp["work"],
        "refl_ms": round(float(one_dir_res["ms"]), 2),
        "note": f"named NQuote/PDrop keeps static PDrop(NQuote(Ping)) inert while cancelling NQuote(PDrop(k))=k | outcomes={one_dir_res['outcomes']}",
    })

    # WT10c: Bound `*(@{*$x})` retracts `Quote(Drop(x))=x` across all 4 engines
    results.append(
        evaluate_rho_case(
            runner,
            "wt10c_bound_drop_quote_drop_4way_parity",
            "for ($x <- @{0}) { *@{*$x} } | @{0}!(@{0}!(0))",
            "rho",
            budget=100000,
            check_one_transform=True,
            check_native=True,
        )
    )

    return results


# ---------------------------------------------------------------------------
# Direct comparison against examples/rho_in_one_transform.tcalc
# ---------------------------------------------------------------------------

def check_one_transform_example_comparison(runner: CettaRunner) -> Dict[str, object]:
    one_tf_text = ONE_TRANSFORM_EXAMPLE.read_text(encoding="utf-8")
    one_tf_res = runner.run_tcalc_program(one_tf_text, observe="outcomes", tag="example_one_tf")
    one_tf_exp = one_tf_res["explored"]
    assert isinstance(one_tf_exp, dict)

    reflective_equiv = (
        REFLECTIVE_HEADER
        + "(Par (Send (Name a) (@ (Send (Name c) (@ (Nil)))))\n"
        + "     (Par (Send (Name a) (@ (Done))) (Nil))\n"
        + "     (await (x. (clauses (take (Send (Name a) x))\n"
        + "                        (make (Send (Name b) (@ (* x))))))))\n"
        + "(Send (Name d) (@ (Hello)))\n"
        + "(await (x. (clauses (take (Send (Name d) x))\n"
        + "                    (make (Par (Send x (@ (World)))\n"
        + "                               (await (y. (clauses (take (Send (@ (* (@ (Hello)))) y))\n"
        + "                                                   (make (* y))))))))))\n"
    )
    strict_equiv = (
        STRICT_ZERO_TF_HEADER
        + "(Par (Send (Name a) (Send (Name c) (Nil)))\n"
        + "     (Par (Send (Name a) (Done)) (Nil))\n"
        + "     (await (x. (clauses (take (Send (Name a) x))\n"
        + "                        (make (Send (Name b) x))))))\n"
        + "(Send (Name d) (Hello))\n"
        + "(await (x. (clauses (take (Send (Name d) x))\n"
        + "                    (make (Par (Send (NQuote x) (World))\n"
        + "                               (await (y. (clauses (take (Send (NQuote (PDrop (NQuote (Hello)))) y))\n"
        + "                                                   (make y)))))))))\n"
    )
    for ln in reflective_equiv.splitlines():
        s = ln.strip()
        assert not s.startswith("(transform ") and not s.startswith("(normal-cancel "), s
    for ln in strict_equiv.splitlines():
        s = ln.strip()
        assert not s.startswith("(transform "), s

    refl_res = runner.run_tcalc_program(reflective_equiv, observe="outcomes", tag="example_refl")
    refl_exp = refl_res["explored"]
    assert isinstance(refl_exp, dict)
    strict_res = runner.run_tcalc_program(strict_equiv, observe="outcomes", tag="example_strict0")
    strict_exp = strict_res["explored"]
    assert isinstance(strict_exp, dict)

    one_outs = one_tf_res["outcomes"]
    refl_outs = refl_res["outcomes"]
    strict_outs = strict_res["outcomes"]
    assert isinstance(one_outs, list) and isinstance(refl_outs, list) and isinstance(strict_outs, list)

    def has_expected_example_outcomes(outs: List[str], *, reflective: bool) -> bool:
        if len(outs) != 2:
            return False
        parsed = [outcome_atoms(o) for o in outs]
        if not all(len(atoms) == 3 for atoms in parsed):
            return False
        world = ["World"]
        if reflective:
            b_done = ["Send", ["Name", "b"], ["@", ["Done"]]]
            a_done = ["Send", ["Name", "a"], ["@", ["Done"]]]
            b_sendc = ["Send", ["Name", "b"], ["@", ["Send", ["Name", "c"], ["@", ["Nil"]]]]]
            a_sendc = ["Send", ["Name", "a"], ["@", ["Send", ["Name", "c"], ["@", ["Nil"]]]]]
        else:
            b_done = ["Send", ["Name", "b"], ["Done"]]
            a_done = ["Send", ["Name", "a"], ["Done"]]
            b_sendc = ["Send", ["Name", "b"], ["Send", ["Name", "c"], ["Nil"]]]
            a_sendc = ["Send", ["Name", "a"], ["Send", ["Name", "c"], ["Nil"]]]
        want1 = sorted([world, b_done, a_sendc], key=repr)
        want2 = sorted([world, b_sendc, a_done], key=repr)
        got_sets = sorted((sorted(atoms, key=repr) for atoms in parsed), key=repr)
        return got_sets == sorted([want1, want2], key=repr)

    ok_one = has_expected_example_outcomes(one_outs, reflective=False)
    ok_refl = has_expected_example_outcomes(refl_outs, reflective=True)
    ok_strict = has_expected_example_outcomes(strict_outs, reflective=False)
    return {
        "label": "examples/rho_in_one_transform.tcalc vs 0-transform (strict & 2-sided)",
        "status": "PASS" if (ok_one and ok_refl and ok_strict) else "FAIL",
        "strict_states": strict_exp["states"],
        "strict_work": strict_exp["work"],
        "strict_ms": round(float(strict_res["ms"]), 2),
        "refl_states": refl_exp["states"],
        "refl_work": refl_exp["work"],
        "refl_ms": round(float(refl_res["ms"]), 2),
        "one_tf_states": one_tf_exp["states"],
        "one_tf_work": one_tf_exp["work"],
        "one_tf_ms": round(float(one_tf_res["ms"]), 2),
        "native_ms": None,
        "note": (
            f"exact 2x3-atom multisets + top-level (World) in all 3 "
            f"(1-tf: {one_tf_exp['states']}st/{one_tf_exp['work']}w; "
            f"strict 0-tf: {strict_exp['states']}st/{strict_exp['work']}w; "
            f"2-sided 0-tf: {refl_exp['states']}st/{refl_exp['work']}w)"
            if (ok_one and ok_refl and ok_strict)
            else f"mismatch: one_tf={one_outs} strict0={strict_outs} refl={refl_outs}"
        ),
    }


# ---------------------------------------------------------------------------
# Main driver & reporting
# ---------------------------------------------------------------------------

def collect_18_core_programs() -> List[Tuple[str, str, str, Optional[Path], Optional[int]]]:
    items: List[Tuple[str, str, str, Optional[Path], Optional[int]]] = []
    for path in sorted(p for p in RHOCALC_RUN_DIR.iterdir() if p.is_file() and p.suffix in (".mrho", ".rho")):
        syntax = "mrho" if path.suffix == ".mrho" else "rho"
        items.append((str(path.relative_to(ROOT)), syntax, path.read_text(encoding="utf-8"), path, None))
    items.append((
        f"{DIVERGENCE_SOURCE.relative_to(ROOT)} [limit=4]",
        "mrho",
        DIVERGENCE_SOURCE.read_text(encoding="utf-8"),
        DIVERGENCE_SOURCE,
        4,
    ))
    for path in sorted(p for p in PURE_EXAMPLES_DIR.iterdir() if p.is_file() and p.suffix in (".mrho", ".rho")):
        syntax = "mrho" if path.suffix == ".mrho" else "rho"
        items.append((str(path.relative_to(ROOT)), syntax, path.read_text(encoding="utf-8"), path, None))
    assert len(items) == 18, f"expected 18 core rho programs, found {len(items)}"
    return items


def print_section(title: str, rows: Sequence[Dict[str, object]]) -> None:
    print(f"\n=== {title} ===")
    hdr = f"{'Case':<58} {'Status':<10} {'S0(st/w/ms)':<16} {'R0(st/w/ms)':<16} {'1tf(st/w/ms)':<16} {'Nat(ms)':<8} Note"
    print(hdr)
    print("-" * len(hdr))
    for r in rows:
        rs = (
            f"{r['strict_states']}/{r['strict_work']}/{r['strict_ms']}"
            if r.get("strict_states") is not None
            else "-"
        )
        r0 = (
            f"{r['refl_states']}/{r['refl_work']}/{r['refl_ms']}"
            if r.get("refl_states") is not None
            else "-"
        )
        r1 = (
            f"{r['one_tf_states']}/{r['one_tf_work']}/{r['one_tf_ms']}"
            if r.get("one_tf_states") is not None
            else "-"
        )
        rn = f"{r['native_ms']}" if r.get("native_ms") is not None else "-"
        print(f"{str(r['label']):<58} {str(r['status']):<10} {rs:<16} {r0:<16} {r1:<16} {rn:<8} {r['note']}")


def run_suite(cetta_bin: Path, work_dir: Path, *, budget: int, timeout_s: float) -> int:
    runner = CettaRunner(cetta_bin, work_dir, timeout_s=timeout_s)

    # Self-check open-carrier, Send-payload @(*n), bound PDrop(NQuote v), and raw normal-form invariants.
    for bad in (
        "(outcome (Nil))",
        "(outcome (Par (Nil) (Nil)))",
        "(outcome (Send (FreeName c) (@ (* (FreeName a)))))",
    ):
        try:
            decode_reflective_store_line(bad)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"reflective decoder failed to reject {bad!r}")
    try:
        decode_strict_zero_tf_store_line(
            "(outcome (await (v0. (clauses (take (Send (NQuote (Nil)) v0)) (make (PDrop (NQuote v0)))))))"
        )
    except AssertionError:
        pass
    else:
        raise AssertionError("strict decoder failed to reject unreduced PDrop(NQuote v0)")
    for bad_proc, two_sided in (
        (Drop(Quote(Nil())), True),
        (Send(Quote(Drop(FreeName("a"))), Nil()), False),
        (Send(Quote(Par((Nil(), Send(FreeName("a"), Nil())))), Nil()), False),
    ):
        try:
            assert_engine_normal_form(bad_proc, two_sided=two_sided)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"assert_engine_normal_form failed to reject {bad_proc!r}")

    # 1. All 18 core rho programs
    core_rows: List[Dict[str, object]] = []
    for label, syntax, text, path, limit in collect_18_core_programs():
        core_rows.append(
            evaluate_rho_case(
                runner,
                label,
                text,
                syntax,
                source_path=path,
                budget=budget,
                reduction_limit=limit,
                check_one_transform=True,
                check_native=True,
            )
        )

    # 2. examples/rho_in_one_transform.tcalc direct comparison
    example_row = check_one_transform_example_comparison(runner)

    # 3. 48 deterministic generated name cases
    name_rows: List[Dict[str, object]] = []
    for label, syntax, src, desc in generate_48_name_cases(seed=20261226):
        row = evaluate_rho_case(
            runner,
            label,
            src,
            syntax,
            budget=budget,
            check_one_transform=True,
            check_native=True,
        )
        row["note"] = f"{desc} | {row['note']}"
        name_rows.append(row)

    # 4. Wrong twins & reflective primitives
    twin_rows = run_wrong_twins_and_primitives(runner)

    print_section("1. 18 CORE RHO PROGRAMS (0-transform vs 1-transform vs native)", core_rows)
    print_section("2. EXAMPLES/RHO_IN_ONE_TRANSFORM COMPARISON", [example_row])

    name_pass = sum(1 for r in name_rows if str(r["status"]).startswith("PASS"))
    name_split = sum(1 for r in name_rows if r["status"] == "PASS_SPLIT")
    name_fail = [r for r in name_rows if not str(r["status"]).startswith("PASS")]
    print(
        f"\n=== 3. 48 GENERATED NAME CASES ===\n"
        f"  passed={name_pass}/{len(name_rows)} "
        f"(direct_parity={name_pass - name_split}, static_drop_split_verified={name_split}, failed={len(name_fail)})"
    )
    if name_fail:
        print_section("3b. GENERATED NAME CASE FAILURES", name_fail)

    print_section("4. WRONG TWINS & REFLECTIVE PRIMITIVES", twin_rows)

    core_fail = [r for r in core_rows if not str(r["status"]).startswith("PASS")]
    twin_fail = [r for r in twin_rows if not str(r["status"]).startswith("PASS")]
    example_fail = [] if str(example_row["status"]).startswith("PASS") else [example_row]

    core_split = sum(1 for r in core_rows if r["status"] == "PASS_SPLIT")
    strict_core_ms = round(sum(float(r["strict_ms"] or 0.0) for r in core_rows), 2)
    refl_core_ms = round(sum(float(r["refl_ms"] or 0.0) for r in core_rows), 2)
    tf_core_ms = round(sum(float(r["one_tf_ms"] or 0.0) for r in core_rows), 2)
    nat_core_ms = round(sum(float(r["native_ms"] or 0.0) for r in core_rows), 2)
    strict_core_work = sum(int(r["strict_work"] or 0) for r in core_rows)
    refl_core_work = sum(int(r["refl_work"] or 0) for r in core_rows)
    tf_core_work = sum(int(r["one_tf_work"] or 0) for r in core_rows)

    total_fail = len(core_fail) + len(example_fail) + len(name_fail) + len(twin_fail)
    total_cases = len(core_rows) + 1 + len(name_rows) + len(twin_rows)
    total_pass = total_cases - total_fail
    strict_66_pass = (len(core_rows) - len(core_fail)) + name_pass

    print(
        f"\n=== SUMMARY ===\n"
        f"  total={total_pass}/{total_cases} passed (failed={total_fail})\n"
        f"  strict 0-tf (named NQuote/PDrop) vs native floor: {strict_66_pass}/66 exact parity (0 splits)\n"
        f"  two-sided @/* 0-tf: {strict_66_pass}/66 passed "
        f"(direct_parity={strict_66_pass - core_split - name_split}, static_drop_split_verified={core_split + name_split})\n"
        f"  core_18 totals: strict 0-tf work={strict_core_work} ({strict_core_ms}ms) | "
        f"two-sided 0-tf work={refl_core_work} ({refl_core_ms}ms) | "
        f"1-tf work={tf_core_work} ({tf_core_ms}ms) | native ({nat_core_ms}ms)\n"
        f"  example_one_tf: {example_row['status']}\n"
        f"  name_48: {name_pass}/48 passed\n"
        f"  wrong_twins_and_primitives: {len(twin_rows) - len(twin_fail)}/{len(twin_rows)} passed"
    )

    return 0 if total_fail == 0 else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="Path to cetta executable")
    parser.add_argument(
        "--work",
        type=Path,
        default=None,
        help="Optional working directory (cleaned temporary directory used if omitted)",
    )
    parser.add_argument("--budget", type=int, default=100000, help="tcalc exploration budget")
    parser.add_argument("--timeout", type=float, default=30.0, help="Per-invocation timeout in seconds")
    args = parser.parse_args()

    if args.work is not None:
        args.work.mkdir(parents=True, exist_ok=True)
        return run_suite(args.cetta, args.work, budget=args.budget, timeout_s=args.timeout)

    base = ROOT / "runtime" if (ROOT / "runtime").is_dir() else None
    with tempfile.TemporaryDirectory(prefix="reflective-rho-", dir=base) as tmp:
        return run_suite(args.cetta, Path(tmp), budget=args.budget, timeout_s=args.timeout)


if __name__ == "__main__":
    raise SystemExit(main())
