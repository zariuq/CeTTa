#!/usr/bin/env python3
"""Parity harness comparing pure rho-calculus programs across native --lang rhocalc
and the generically derived Transform presentation from Rho.module (with
construction-time smart-constructor normalization).

Covers every file in tests/rhocalc_run/ and examples/rho/pure/, accounts for
tests/rhocalc_run_outcomes.tsv, and runs explicit shadowing, nondeterminism,
normalization controls, and seeded randomized dynamic-quoted-name parity tests.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import time
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parents[2]
SPACE_PROGRAM_IMPL_REL = Path("lib/gslt/compilation/space_program.metta")
SPACE_PROGRAM_ENTRY_REL = Path("lib/tcalc_gslt_space_program.metta")
RHO_MODULE_REL = Path("tests/tcalc/modules/gslt/Rho.module")
RHOCALC_RUN_DIR = ROOT / "tests/rhocalc_run"
PURE_EXAMPLES_DIR = ROOT / "examples/rho/pure"
RHOCALC_RUN_OUTCOMES_TSV = ROOT / "tests/rhocalc_run_outcomes.tsv"
DIVERGENCE_SOURCE = ROOT / "tests/rhocalc/paper_divergence_self_recreates_h4.mrho"
DIVERGENCE_EXPECTED = RHOCALC_RUN_DIR / "paper_divergence_self_recreates_reduction_limit.expected"


# ---------------------------------------------------------------------------
# Pure 6-constructor rho AST (plus rigid FreeName for open/sealed names)
# ---------------------------------------------------------------------------

class OutOfCoreSyntax(Exception):
    """Raised when a program uses syntax outside pure 6-constructor rho."""

    def __init__(self, feature: str, detail: str = "") -> None:
        super().__init__(f"{feature}: {detail}" if detail else feature)
        self.feature = feature
        self.detail = detail


class ParseError(Exception):
    """Raised on malformed .mrho, .rho, or .tcalc syntax."""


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
# Generic S-expression reader (used for .mrho and .tcalc output)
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
# .mrho parser -> raw AST
# ---------------------------------------------------------------------------

OUT_OF_CORE_HEADS = {
    "rho:cost:nil": "cost-profile nil",
    "rho:cost:par": "cost-profile par",
    "rho:cost:signed": "cost-profile signed process",
    "rho:cost:purse": "cost-profile purse",
    "rho:cost:stack-cons": "cost-profile token stack",
    "rho:cost:stack-empty": "cost-profile token stack",
    "rho:cost:sig-mul": "cost-profile signature product",
    "rho:recv-persistent": "persistent receive (<=)",
    "rho:val": "rhometta ground value",
    "rho:eval-payload": "rhometta eval payload",
    "rhometta:eval": "rhometta eval payload",
    "rho:new": "fresh name binder (new)",
    "rho:join": "joined receive",
}


def _mrho_to_name(expr: object) -> Name:
    if isinstance(expr, str):
        if expr.startswith("$") and len(expr) > 1:
            return RawVarName(expr[1:], bare=False)
        if expr in OUT_OF_CORE_HEADS:
            raise OutOfCoreSyntax(OUT_OF_CORE_HEADS[expr], expr)
        raise OutOfCoreSyntax("non-core name atom", expr)
    if isinstance(expr, list) and expr:
        head = expr[0]
        if isinstance(head, str) and head in OUT_OF_CORE_HEADS:
            raise OutOfCoreSyntax(OUT_OF_CORE_HEADS[head], head)
        if head == "rho:quote" and len(expr) == 2:
            return Quote(_mrho_to_proc(expr[1]))
    raise ParseError(f"invalid mrho name: {expr!r}")


def _mrho_to_proc(expr: object) -> Proc:
    if isinstance(expr, str):
        if expr == "rho:nil":
            return Nil()
        if expr in OUT_OF_CORE_HEADS:
            raise OutOfCoreSyntax(OUT_OF_CORE_HEADS[expr], expr)
        raise OutOfCoreSyntax("non-core process atom", expr)
    if isinstance(expr, list) and expr:
        head = expr[0]
        if isinstance(head, str) and head in OUT_OF_CORE_HEADS:
            raise OutOfCoreSyntax(OUT_OF_CORE_HEADS[head], head)
        if head == "rho:par":
            return Par(tuple(_mrho_to_proc(arg) for arg in expr[1:]))
        if head == "rho:send":
            if len(expr) != 3:
                raise OutOfCoreSyntax("non-monadic or continuation send", repr(expr))
            return Send(_mrho_to_name(expr[1]), _mrho_to_proc(expr[2]))
        if head == "rho:recv":
            if len(expr) != 4:
                raise OutOfCoreSyntax("non-monadic or joined recv", repr(expr))
            binder = expr[2]
            if not (isinstance(binder, str) and binder.startswith("$") and len(binder) > 1):
                raise ParseError(f"expected $var binder in rho:recv, got {binder!r}")
            return RawRecv(_mrho_to_name(expr[1]), binder[1:], _mrho_to_proc(expr[3]))
        if head == "rho:drop" and len(expr) == 2:
            return Drop(_mrho_to_name(expr[1]))
    raise ParseError(f"invalid mrho process: {expr!r}")


def parse_mrho_raw(text: str) -> Proc:
    exprs = parse_sexprs(text, line_comment=";")
    if len(exprs) != 1:
        raise ParseError(f"expected 1 top-level mrho process, got {len(exprs)}")
    return _mrho_to_proc(exprs[0])


# ---------------------------------------------------------------------------
# .rho parser (matching src/rhocalc_syntax.c pure grammar) -> raw AST
# ---------------------------------------------------------------------------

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

    def peek(self) -> str:
        self.skip_ws()
        return self.text[self.pos] if self.pos < self.n else ""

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
        raise ParseError(f"expected rho name at byte {self.pos}: {self.text[self.pos:self.pos+16]!r}")

    def parse_proc(self) -> Proc:
        items = [self.parse_proc_atom()]
        while self.consume_char("|"):
            items.append(self.parse_proc_atom())
        return items[0] if len(items) == 1 else Par(tuple(items))

    def parse_proc_atom(self) -> Proc:
        self.skip_ws()
        if self.consume_keyword("new"):
            raise OutOfCoreSyntax("new name binder")
        if self.consume_keyword("purse"):
            raise OutOfCoreSyntax("cost-profile purse")
        if self.consume_char("{"):
            inner = self.parse_proc()
            if not self.consume_char("}"):
                raise ParseError(f"expected '}}' at byte {self.pos}")
            # Detect cost-profile signed process `{P}sig`
            self.skip_ws()
            if self.pos < self.n and self._is_ident_start(self.text[self.pos]):
                raise OutOfCoreSyntax("cost-profile signed process")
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
            if self.consume_span("<="):
                raise OutOfCoreSyntax("persistent receive (<=)")
            if not self.consume_span("<-"):
                raise ParseError(f"expected '<-' in input at byte {self.pos}")
            chan = self.parse_name()
            if self.consume_char(";"):
                raise OutOfCoreSyntax("joined receive")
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
        if self.consume_char(","):
            raise OutOfCoreSyntax("polyadic send")
        if not self.consume_char(")"):
            raise ParseError(f"expected ')' after output payload at byte {self.pos}")
        return Send(chan, payload)


def parse_rho_raw(text: str) -> Proc:
    parser = RhoTextParser(text)
    proc = parser.parse_proc()
    parser.skip_ws()
    if parser.pos != parser.n:
        raise ParseError(f"unexpected trailing rho input at byte {parser.pos}: {text[parser.pos:parser.pos+20]!r}")
    return proc


# ---------------------------------------------------------------------------
# Concrete-syntax scope elaboration (faithful to src/rhocalc_syntax.c:rho_elab_atom)
# ---------------------------------------------------------------------------

def _single_drop_in_par(proc: Proc) -> Optional[Name]:
    """Return the dropped Name iff `proc` has exactly 1 non-Nil parallel
    component and it is a Drop, up to P | 0 = P (matches rho_quote_dropped_name).
    Does NOT rewrite or discard any Par/Nil nodes."""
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


def elaborate_rho(proc: Proc, *, allow_unbound_bare: bool = False) -> Proc:
    """Resolve bound vs free names following src/rhocalc_syntax.c's exact
    scoping law (see docs/rhocalc.md section 1):
    - Each Recv introduces a unique binder_id shadowing outer binders of the
      same spelling.
    - A quote whose process is a single drop (up to P | 0 = P) keeps the
      surrounding binder scope open (without altering its AST structure).
    - Any other quote is a closed name that seals off outer receive binders
      (floor = len(bindings)), while binders inside it still bind within it.

    Calculus-semantics note (Meredith-Radestock 2005 vs Rholang/MeTTaIL HOAS):
    Meredith & Radestock (2005, section 2.0.4) define substitution atomically
    modulo name equivalence (@(*y) = y): a quoted process @{Q} is impervious
    to substitution unless Q is name-equivalent to *y, so in fixtures such as
    `closed_quote_keeps_its_name` (`for ($y <- @{0}) { @{*$y | *$y}!(0) }`),
    the closed quote keeps its inner $y unbound by the outer receive.
    Rholang / MeTTaIL HOAS substitution (as in `Rho.module`'s `[^p:[Name -> Proc]]`
    and `["NQuote"(q)/#0]p`) instead substitutes structurally under every
    constructor including `NQuote`. Sealing closed quotes here maps their
    unbound inner names to rigid `FreeName`s before HOAS encoding, aligning
    the derived Transform presentation with Meredith-Radestock name-equivalence
    substitution.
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
            if name.bare and not allow_unbound_bare:
                raise OutOfCoreSyntax("unbound bare name", name.spelling)
            return FreeName(name.spelling)
        if isinstance(name, Quote):
            if _single_drop_in_par(name.proc) is not None:
                return Quote(elab_proc(name.proc, floor))
            inner_floor = len(bindings)
            return Quote(elab_proc(name.proc, inner_floor))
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


# ---------------------------------------------------------------------------
# Printers: AST -> .mrho (for native lts:rho:transitions) & Rho.module term
# ---------------------------------------------------------------------------

def ast_to_mrho(proc: Proc) -> str:
    """Emit alpha-safe .mrho for an elaborated Proc (distinct spellings for
    bound vs free names so native lts:rho:transitions never conflates them)."""
    free_names: Set[str] = set()

    def collect_free_name(n: Name) -> None:
        if isinstance(n, FreeName):
            free_names.add(n.spelling)
        elif isinstance(n, Quote):
            collect_free_proc(n.proc)

    def collect_free_proc(p: Proc) -> None:
        if isinstance(p, Par):
            for it in p.items:
                collect_free_proc(it)
        elif isinstance(p, Send):
            collect_free_name(p.chan)
            collect_free_proc(p.payload)
        elif isinstance(p, Recv):
            collect_free_name(p.chan)
            collect_free_proc(p.body)
        elif isinstance(p, Drop):
            collect_free_name(p.name)

    collect_free_proc(proc)
    binder_spelling: Dict[int, str] = {}
    counter = 0

    def alloc_name(bid: int, hint: str) -> str:
        nonlocal counter
        if bid in binder_spelling:
            return binder_spelling[bid]
        cand = f"b{counter}"
        counter += 1
        while cand in free_names or cand in binder_spelling.values():
            cand = f"b{counter}"
            counter += 1
        binder_spelling[bid] = cand
        return cand

    def fmt_name(n: Name) -> str:
        if isinstance(n, BoundName):
            return f"${binder_spelling[n.binder_id]}"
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
            bname = alloc_name(p.binder_id, p.hint)
            return f"(rho:recv {chan_s} ${bname} {fmt_proc(p.body)})"
        if isinstance(p, Drop):
            return f"(rho:drop {fmt_name(p.name)})"
        raise TypeError(p)

    return fmt_proc(proc)


def ast_has_free_names(proc: Proc) -> bool:
    def check_name(n: Name) -> bool:
        if isinstance(n, FreeName):
            return True
        if isinstance(n, Quote):
            return check_proc(n.proc)
        return False

    def check_proc(p: Proc) -> bool:
        if isinstance(p, Par):
            return any(check_proc(it) for it in p.items)
        if isinstance(p, Send):
            return check_name(p.chan) or check_proc(p.payload)
        if isinstance(p, Recv):
            return check_name(p.chan) or check_proc(p.body)
        if isinstance(p, Drop):
            return check_name(p.name)
        return False

    return check_proc(proc)


def ast_to_rho_module_term(proc: Proc) -> str:
    """Emit closed Rho.module concrete pattern syntax (for cross-checking our
    encoder directly against space-program:compile-with-terms)."""
    binder_spelling: Dict[int, str] = {}
    counter = 0

    def alloc_name(bid: int) -> str:
        nonlocal counter
        name = f"v{counter}"
        counter += 1
        binder_spelling[bid] = name
        return name

    def fmt_name(n: Name) -> str:
        if isinstance(n, BoundName):
            return binder_spelling[n.binder_id]
        if isinstance(n, Quote):
            return f'"NQuote"({fmt_proc(n.proc)})'
        raise ValueError(f"closed Rho.module term cannot contain {n!r}")

    def fmt_proc(p: Proc) -> str:
        if isinstance(p, Nil):
            return '"PZero"'
        if isinstance(p, Par):
            return "{" + ", ".join(fmt_proc(it) for it in p.items) + "}"
        if isinstance(p, Send):
            return f'"POutput"({fmt_name(p.chan)}, {fmt_proc(p.payload)})'
        if isinstance(p, Recv):
            chan_s = fmt_name(p.chan)
            bname = alloc_name(p.binder_id)
            return f'"PInput"({chan_s}, ^{bname}.{fmt_proc(p.body)})'
        if isinstance(p, Drop):
            return f'"PDrop"({fmt_name(p.name)})'
        raise TypeError(p)

    return fmt_proc(proc)


# ---------------------------------------------------------------------------
# Twin-binder + static QuoteDrop encoder into derived Rho.module .tcalc terms
# ---------------------------------------------------------------------------

def normalize_static_quotedrop_name(name: Name) -> Name:
    """Apply ONLY syntactic QuoteDrop retraction NQuote(PDrop(n)) -> n bottom-up
    (matching space-program:normalize-retractions in lib/gslt/compilation/space_program.metta).
    Does NOT flatten Par or drop Nil inside Quote."""
    if isinstance(name, Quote):
        inner = normalize_static_quotedrop_proc(name.proc)
        if isinstance(inner, Drop):
            return inner.name
        return Quote(inner)
    return name


def normalize_static_quotedrop_proc(proc: Proc) -> Proc:
    if isinstance(proc, Nil):
        return proc
    if isinstance(proc, Par):
        return Par(tuple(normalize_static_quotedrop_proc(it) for it in proc.items))
    if isinstance(proc, Send):
        return Send(
            normalize_static_quotedrop_name(proc.chan),
            normalize_static_quotedrop_proc(proc.payload),
        )
    if isinstance(proc, Recv):
        return Recv(
            normalize_static_quotedrop_name(proc.chan),
            proc.binder_id,
            proc.hint,
            normalize_static_quotedrop_proc(proc.body),
        )
    if isinstance(proc, Drop):
        return Drop(normalize_static_quotedrop_name(proc.name))
    raise TypeError(proc)


def encode_rho_to_tcalc(proc: Proc) -> str:
    """Encode an elaborated Proc into the derived normalizer .tcalc signature:
    - static @(*(n)) -> n normalization (bottom-up)
    - twin-binder encoding for PInput: bound x -> x0, *x -> x1
    - PPar rendered directly as n-ary (PPar e1 e2 ...) matching space-program:encode-term
    - rigid free names encoded as ground (FreeName <spelling>)
    """
    norm = normalize_static_quotedrop_proc(proc)

    def enc_name(n: Name, scope: Dict[int, Tuple[str, str]]) -> str:
        if isinstance(n, BoundName):
            if n.binder_id not in scope:
                raise AssertionError(f"unbound binder_id {n.binder_id}")
            return scope[n.binder_id][0]
        if isinstance(n, FreeName):
            return f"(FreeName {n.spelling})"
        if isinstance(n, Quote):
            return f"(NQuote {enc_proc(n.proc, scope, len(scope) * 2)})"
        raise TypeError(n)

    def enc_proc(p: Proc, scope: Dict[int, Tuple[str, str]], next_idx: int) -> str:
        if isinstance(p, Nil):
            return "(PZero)"
        if isinstance(p, Par):
            if not p.items:
                return "(PPar)"
            encoded = [enc_proc(it, scope, next_idx) for it in p.items]
            return "(PPar " + " ".join(encoded) + ")"
        if isinstance(p, Send):
            return f"(POutput {enc_name(p.chan, scope)} {enc_proc(p.payload, scope, next_idx)})"
        if isinstance(p, Recv):
            chan_s = enc_name(p.chan, scope)
            x0 = f"x{next_idx}"
            x1 = f"x{next_idx + 1}"
            inner_scope = dict(scope)
            inner_scope[p.binder_id] = (x0, x1)
            body_s = enc_proc(p.body, inner_scope, next_idx + 2)
            return f"(PInput {chan_s} ({x0}. ({x1}. {body_s})))"
        if isinstance(p, Drop):
            if isinstance(p.name, BoundName) and p.name.binder_id in scope:
                return scope[p.name.binder_id][1]
            return f"(PDrop {enc_name(p.name, scope)})"
        raise TypeError(p)

    return enc_proc(norm, {}, 0)


# ---------------------------------------------------------------------------
# Decode tcalc store atoms back into elaborated Proc AST
# ---------------------------------------------------------------------------

def _decode_cons_list(expr: object, env: Dict[str, Tuple[str, int]], next_id: List[int]) -> List[Proc]:
    out: List[Proc] = []
    cur = expr
    while True:
        if isinstance(cur, list) and cur == ["nil"]:
            return out
        if isinstance(cur, list) and len(cur) == 3 and cur[0] == "cons":
            out.append(_decode_tcalc_proc(cur[1], env, next_id))
            cur = cur[2]
            continue
        raise ParseError(f"malformed PPar cons-list in tcalc output: {cur!r}")


def _decode_tcalc_name(expr: object, env: Dict[str, Tuple[str, int]], next_id: List[int]) -> Name:
    if isinstance(expr, str):
        if expr in env and env[expr][0] == "name":
            return BoundName(env[expr][1], expr)
        raise ParseError(f"unexpected name atom in tcalc output: {expr!r}")
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "NQuote":
        return Quote(_decode_tcalc_proc(expr[1], env, next_id))
    if isinstance(expr, list) and len(expr) == 2 and expr[0] == "FreeName" and isinstance(expr[1], str):
        return FreeName(expr[1])
    raise ParseError(f"malformed name in tcalc output: {expr!r}")


def _decode_tcalc_proc(expr: object, env: Dict[str, Tuple[str, int]], next_id: List[int]) -> Proc:
    if isinstance(expr, str):
        if expr in env and env[expr][0] == "drop":
            return Drop(BoundName(env[expr][1], expr))
        raise ParseError(f"unexpected proc atom in tcalc output: {expr!r}")
    if not isinstance(expr, list) or not expr:
        raise ParseError(f"malformed proc in tcalc output: {expr!r}")
    head = expr[0]
    if head == "PZero" and len(expr) == 1:
        return Nil()
    if head == "PPar":
        if len(expr) == 2 and isinstance(expr[1], list) and expr[1] and expr[1][0] in ("cons", "nil"):
            return Par(tuple(_decode_cons_list(expr[1], env, next_id)))
        return Par(tuple(_decode_tcalc_proc(item, env, next_id) for item in expr[1:]))
    if head == "PDrop" and len(expr) == 2:
        return Drop(_decode_tcalc_name(expr[1], env, next_id))
    if head == "POutput" and len(expr) == 3:
        return Send(
            _decode_tcalc_name(expr[1], env, next_id),
            _decode_tcalc_proc(expr[2], env, next_id),
        )
    if head == "PInput" and len(expr) == 3:
        chan = _decode_tcalc_name(expr[1], env, next_id)
        lam0 = expr[2]
        if not (isinstance(lam0, list) and len(lam0) == 2 and isinstance(lam0[0], str) and lam0[0].endswith(".")):
            raise ParseError(f"expected outer twin binder in PInput, got {lam0!r}")
        lam1 = lam0[1]
        if not (isinstance(lam1, list) and len(lam1) == 2 and isinstance(lam1[0], str) and lam1[0].endswith(".")):
            raise ParseError(f"expected inner twin binder in PInput, got {lam1!r}")
        v0 = lam0[0][:-1]
        v1 = lam1[0][:-1]
        bid = next_id[0]
        next_id[0] += 1
        inner_env = dict(env)
        inner_env[v0] = ("name", bid)
        inner_env[v1] = ("drop", bid)
        body = _decode_tcalc_proc(lam1[1], inner_env, next_id)
        return Recv(chan, bid, v0, body)
    raise ParseError(f"unknown constructor in tcalc output: {expr!r}")


def decode_tcalc_store_line(line: str) -> Proc:
    parsed = parse_sexprs(line)
    if len(parsed) != 1 or not isinstance(parsed[0], list) or not parsed[0]:
        raise ParseError(f"malformed tcalc store line: {line!r}")
    tag = parsed[0][0]
    if tag not in ("outcome", "state"):
        raise ParseError(f"expected (outcome ...) or (state ...), got {tag!r}")
    atoms = parsed[0][1:]
    if not atoms:
        return Nil()
    next_id = [1]
    decoded = [_decode_tcalc_proc(a, {}, next_id) for a in atoms]
    for raw_atom, proc in zip(atoms, decoded):
        if isinstance(proc, (Nil, Par)):
            raise AssertionError(
                f"open carrier invariant violated: top-level tcalc atom decoded to {type(proc).__name__}: "
                f"{raw_atom!r} in {line!r}"
            )
    return decoded[0] if len(decoded) == 1 else Par(tuple(decoded))


# ---------------------------------------------------------------------------
# Canonical alpha-invariant keys & comparison
# ---------------------------------------------------------------------------

def _alpha_key_name(n: Name, db: Dict[int, int], depth: int, *, deep_struct: bool, sort_par: bool = False) -> object:
    if deep_struct:
        if isinstance(n, Quote):
            inner = _deep_normalize_proc(n.proc)
            if isinstance(inner, Drop):
                return _alpha_key_name(inner.name, db, depth, deep_struct=True, sort_par=sort_par)
            return ("Q", _alpha_key_proc(inner, db, depth, deep_struct=True, sort_par=sort_par))
    if isinstance(n, BoundName):
        return ("B", depth - db[n.binder_id])
    if isinstance(n, FreeName):
        return ("F", n.spelling)
    if isinstance(n, Quote):
        return ("Q", _alpha_key_proc(n.proc, db, depth, deep_struct=deep_struct, sort_par=sort_par))
    raise TypeError(n)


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


def _deep_normalize_proc(proc: Proc) -> Proc:
    items = _flatten_par_items(proc)
    if not items:
        return Nil()
    if len(items) == 1:
        return items[0]
    return Par(tuple(items))


def _alpha_key_proc(p: Proc, db: Dict[int, int], depth: int, *, deep_struct: bool, sort_par: bool = False) -> object:
    if isinstance(p, Nil):
        return ("0",)
    if isinstance(p, Par):
        if deep_struct:
            items = _flatten_par_items(p)
            if not items:
                return ("0",)
            if len(items) == 1:
                return _alpha_key_proc(items[0], db, depth, deep_struct=True, sort_par=sort_par)
            sub = sorted(
                (_alpha_key_proc(it, db, depth, deep_struct=True, sort_par=sort_par) for it in items),
                key=repr,
            )
            return ("|", tuple(sub))
        sub = [_alpha_key_proc(it, db, depth, deep_struct=False, sort_par=sort_par) for it in p.items]
        if sort_par:
            sub.sort(key=repr)
        return ("|", tuple(sub))
    if isinstance(p, Send):
        return (
            "!",
            _alpha_key_name(p.chan, db, depth, deep_struct=deep_struct, sort_par=sort_par),
            _alpha_key_proc(p.payload, db, depth, deep_struct=deep_struct, sort_par=sort_par),
        )
    if isinstance(p, Recv):
        chan_k = _alpha_key_name(p.chan, db, depth, deep_struct=deep_struct, sort_par=sort_par)
        inner_db = dict(db)
        inner_db[p.binder_id] = depth
        body_k = _alpha_key_proc(p.body, inner_db, depth + 1, deep_struct=deep_struct, sort_par=sort_par)
        return ("?", chan_k, body_k)
    if isinstance(p, Drop):
        return ("*", _alpha_key_name(p.name, db, depth, deep_struct=deep_struct, sort_par=sort_par))
    raise TypeError(p)


def top_par_bag_key(proc: Proc) -> Tuple[object, ...]:
    """Canonical key up to bag element order of Par at every depth and alpha-equivalence,
    without hiding unflattened Par, unstripped 0, or uncancelled @(*n)."""
    items = _flatten_par_items(proc)
    keys = [_alpha_key_proc(it, {}, 0, deep_struct=False, sort_par=True) for it in items]
    return tuple(sorted(keys, key=repr))


def top_par_ordered_key(proc: Proc) -> Tuple[object, ...]:
    """Ordered top-level parallel components (checks exact order agreement)."""
    items = _flatten_par_items(proc)
    return tuple(_alpha_key_proc(it, {}, 0, deep_struct=False) for it in items)


def full_structural_key(proc: Proc) -> object:
    """Diagnostic key modulo P|Q=Q|P, P|0=P, and @(*n)=n at all depths."""
    return _alpha_key_proc(_deep_normalize_proc(proc), {}, 0, deep_struct=True)


# ---------------------------------------------------------------------------
# Sequential runner & staged clean workspace (optional --archive-ref)
# ---------------------------------------------------------------------------

class CettaRunner:
    """Runs strictly one cetta subprocess at a time, keeping all artifacts under work_dir."""

    def __init__(
        self,
        cetta_bin: Path,
        work_dir: Path,
        archive_ref: Optional[str] = None,
    ) -> None:
        self._orig_bin = cetta_bin.resolve(strict=True)
        self._work_dir = work_dir.resolve()
        self._archive_ref = archive_ref
        self.work_root: Path = ROOT
        self.cetta_bin: Path = self._orig_bin

    def __enter__(self) -> "CettaRunner":
        self._work_dir.mkdir(parents=True, exist_ok=True)
        if self._archive_ref:
            stage = self._work_dir / "_stage"
            if stage.exists():
                shutil.rmtree(stage)
            stage.mkdir(parents=True, exist_ok=True)
            # Export clean read-only lib, langdef, tests/tcalc from archive ref
            # and overlay current space-program compiler entry + implementation.
            p = subprocess.Popen(
                ["git", "archive", self._archive_ref, "lib", "langdef", "tests/tcalc"],
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            assert p.stdout is not None
            tar = subprocess.run(
                ["tar", "-x", "-C", str(stage)],
                stdin=p.stdout,
                capture_output=True,
                text=True,
            )
            _, git_err = p.communicate()
            if p.returncode != 0 or tar.returncode != 0:
                raise RuntimeError(
                    f"git archive {self._archive_ref} failed: {git_err.decode(errors='replace')} {tar.stderr}"
                )
            for rel in (SPACE_PROGRAM_IMPL_REL, SPACE_PROGRAM_ENTRY_REL, RHO_MODULE_REL):
                src = ROOT / rel
                dst = stage / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
            (stage / "runtime").mkdir(exist_ok=True)
            staged_bin = stage / "runtime" / "cetta"
            try:
                os.link(self._orig_bin, staged_bin)
            except OSError:
                shutil.copy2(self._orig_bin, staged_bin)
            self.work_root = stage
            self.cetta_bin = staged_bin
        else:
            self.work_root = ROOT
            self.cetta_bin = self._orig_bin
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        return None

    def temp_dir(self) -> Path:
        scratch = self._work_dir / "_work"
        scratch.mkdir(parents=True, exist_ok=True)
        return scratch

    def run(self, args: Sequence[str], *, cwd: Optional[Path] = None, allow_rc: Sequence[int] = (0,)) -> Tuple[int, str, str, float]:
        t0 = time.monotonic()
        res = subprocess.run(
            [str(self.cetta_bin), *args],
            cwd=cwd or self.work_root,
            capture_output=True,
            text=True,
        )
        ms = (time.monotonic() - t0) * 1000.0
        if res.returncode not in allow_rc:
            raise RuntimeError(
                f"cetta failed (rc={res.returncode}): {args}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        return res.returncode, res.stdout, res.stderr, ms

    def derive_rho_rules(self, mode: str = "reflective") -> str:
        """Dynamically derive the .tcalc presentation via lib/tcalc_gslt_space_program.metta."""
        out_path = self.temp_dir() / f"derived_rho_{mode}.tcalc"
        status_path = self.temp_dir() / f"derived_status_{mode}.txt"
        mod_path = self.work_root / RHO_MODULE_REL
        script = (
            '!(import! &self fs)\n'
            '!(import! &self "lib/tcalc_gslt_space_program.metta")\n'
            f'!(case (space-program:compile-theory {mode} {json.dumps(str(mod_path))} "")\n'
            f'   (((SpaceCompiled $shape $rules $text)\n'
            f'     (let $_w (fs:write {json.dumps(str(out_path))} $text)\n'
            f'       (fs:write {json.dumps(str(status_path))} "OK")))\n'
            f'    ($other\n'
            f'     (fs:write {json.dumps(str(status_path))} (repr $other)))))\n'
        )
        self.run(["--lang", "petta", "-e", script])
        if not status_path.exists():
            raise RuntimeError("space-program:compile-theory produced no status file")
        status = status_path.read_text(encoding="utf-8")
        if status != "OK":
            raise RuntimeError(f"space-program:compile-theory refused Rho.module ({mode}): {status}")
        rules_text = out_path.read_text(encoding="utf-8")
        transform_lines = [ln for ln in rules_text.splitlines() if ln.startswith("(transform ")]
        normal_lines = [ln for ln in rules_text.splitlines() if ln.startswith("(normal")]
        if len(transform_lines) != 1 or len(normal_lines) != 2:
            raise RuntimeError(
                f"expected 2 normalizer declarations + 1 Comm transform from Rho.module ({mode}), "
                f"got {len(normal_lines)} normalizers and {len(transform_lines)} transforms:\n{rules_text}"
            )
        return rules_text

    def compile_closed_term_with_space_program(self, rho_module_term: str) -> Tuple[str, str]:
        """Ask space-program:compile-with-terms directly to encode a closed Rho.module term.
        Returns ("OK", encoded_line) or ("REFUSED", refusal_atom)."""
        out_path = self.temp_dir() / "space_program_encoded.tcalc"
        status_path = self.temp_dir() / "space_program_encoded_status.txt"
        if out_path.exists():
            out_path.unlink()
        if status_path.exists():
            status_path.unlink()
        mod_path = self.work_root / RHO_MODULE_REL
        script = (
            '!(import! &self fs)\n'
            '!(import! &self "lib/tcalc_gslt_space_program.metta")\n'
            f'!(case (space-program:compile-with-terms reflective {json.dumps(str(mod_path))} "" '
            f'(LCons {json.dumps(rho_module_term)} LNil))\n'
            f'   (((SpaceCompiled $shape $rules $text)\n'
            f'     (let $_w (fs:write {json.dumps(str(out_path))} $text)\n'
            f'       (fs:write {json.dumps(str(status_path))} "OK")))\n'
            f'    ($other\n'
            f'     (fs:write {json.dumps(str(status_path))} (repr $other)))))\n'
        )
        self.run(["--lang", "petta", "-e", script])
        status = status_path.read_text(encoding="utf-8")
        if status != "OK":
            return "REFUSED", status
        lines = [ln for ln in out_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        return "OK", lines[-1]

    def verify_closed_terms_with_space_program_batch(
        self, items: Sequence[Tuple[str, str, str]]
    ) -> List[Tuple[str, str, str]]:
        """Batch-verify Python encoder outputs against space-program:compile-with-terms
        for closed terms (label, rho_module_term, python_encoded).
        Returns list of (label, status, detail) for every term."""
        if not items:
            return []
        # Test all terms in a single PeTTa session so module grammar loads once.
        out_path = self.temp_dir() / "space_program_batch.txt"
        if out_path.exists():
            out_path.unlink()
        mod_path = self.work_root / RHO_MODULE_REL
        sp_entry = self.work_root / SPACE_PROGRAM_ENTRY_REL
        lines = [
            '!(import! &self fs)',
            f'!(import! &self {json.dumps(str(sp_entry))})',
        ]
        # Build one MeTTa expression that compiles Rho.module once and encodes each term.
        term_list = "LNil"
        for label, mod_term, _ in reversed(items):
            term_list = f"(LCons (Pair {json.dumps(label)} {json.dumps(mod_term)}) {term_list})"
        lines.append(
            """(= (batch-encode $reader $shape $lang LNil) "")
(= (batch-encode $reader $shape $lang (LCons (Pair $lbl $txt) $rest))
   (let* (($line
           (case (space-program:encode-term-with $reader $shape $lang $txt)
             (((Ok $enc) (str:concat $lbl (str:concat "\tOK\t" $enc)))
              ((Err $ref) (str:concat $lbl (str:concat "\tREFUSED\t" (repr $ref)))))))
          ($tail (batch-encode $reader $shape $lang $rest)))
     (if (== $tail "") $line (str:concat $line (str:concat "\n" $tail)))))"""
        )
        lines.append(
            f"""!(case (gslt:read-module-theory {json.dumps(str(mod_path))} "")
   (((gslt:language $lang)
     (case (space-program:compile-language reflective $lang)
       (((SpaceCompiled $shape $rules $text)
         (let* (($reader (gslt:pattern-reader))
                ($report (batch-encode $reader $shape $lang {term_list})))
           (fs:write {json.dumps(str(out_path))} $report)))
        ($ref (fs:write {json.dumps(str(out_path))} (repr $ref))))))
    ($err (fs:write {json.dumps(str(out_path))} (repr $err)))))"""
        )
        script_file = self.temp_dir() / "batch_encode.metta"
        script_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        self.run(["--lang", "petta", str(script_file)])
        raw = out_path.read_text(encoding="utf-8")
        by_label: Dict[str, Tuple[str, str]] = {}
        for ln in raw.splitlines():
            if not ln.strip():
                continue
            parts = ln.split("\t", 2)
            if len(parts) != 3:
                raise RuntimeError(f"unexpected batch encode line: {ln!r}\n{raw}")
            by_label[parts[0]] = (parts[1], parts[2])
        results: List[Tuple[str, str, str]] = []
        for label, _, py_enc in items:
            st, detail = by_label[label]
            if st == "OK":
                if detail != py_enc:
                    raise AssertionError(
                        f"Encoder mismatch against space-program:encode-term on {label}:\n"
                        f"  python: {py_enc}\n"
                        f"  space-program: {detail}"
                    )
                results.append((label, "MATCH", ""))
            else:
                results.append((label, "SPACE_PROGRAM_REFUSED", detail))
        return results

    def run_native_rhocalc(
        self,
        source_path: Path,
        *,
        syntax: Optional[str] = None,
        reduction_limit: Optional[int] = None,
    ) -> Tuple[int, str, str, float]:
        args = ["--lang", "rhocalc"]
        if syntax:
            args.extend(["--syntax", syntax])
        if reduction_limit is not None:
            args.extend(["--rho-reduction-limit", str(reduction_limit)])
        args.append(str(source_path))
        return self.run(args, allow_rc=(0, 3))

    def run_native_rhocalc_text(
        self,
        text: str,
        syntax: str,
        *,
        reduction_limit: Optional[int] = None,
    ) -> Tuple[int, str, str, float]:
        ext = ".mrho" if syntax == "mrho" else ".rho"
        tmp_file = self.temp_dir() / f"probe{ext}"
        tmp_file.write_text(text, encoding="utf-8")
        return self.run_native_rhocalc(tmp_file, syntax=syntax, reduction_limit=reduction_limit)

    def native_one_step_frontier(self, procs: Sequence[Proc]) -> Tuple[List[List[Proc]], float]:
        """Query native C lts:rho:transitions for a batch of elaborated Procs."""
        if not procs:
            return [], 0.0
        lines = ['!(import! &self lts:rho)']
        for idx, p in enumerate(procs):
            lines.append(f"!(Marker {idx})")
            lines.append(f"!(lts:rho:transitions {ast_to_mrho(p)})")
        script_file = self.temp_dir() / "lts_step.metta"
        script_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        _, stdout, _, ms = self.run(["--lang", "he", str(script_file)])
        out_lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
        results: List[List[Proc]] = [[] for _ in procs]
        current_idx: Optional[int] = None
        marker_re = re.compile(r"^\[\(Marker (\d+)\)\]$")
        for raw in out_lines:
            if raw == "[()]":
                continue
            m = marker_re.match(raw)
            if m:
                current_idx = int(m.group(1))
                continue
            if current_idx is None:
                raise RuntimeError(f"unexpected HE output before first Marker: {raw!r}\n{stdout}")
            if not (raw.startswith("[") and raw.endswith("]")):
                raise RuntimeError(f"unexpected HE result set format: {raw!r}")
            inner = raw[1:-1].strip()
            if inner:
                parts = _split_he_result_set(inner)
                results[current_idx].extend(parse_and_elaborate(part, "mrho") for part in parts)
        return results, ms

    def native_all_end_states(
        self,
        initial: Proc,
        *,
        max_states: int = 128,
    ) -> Tuple[Dict[Tuple[object, ...], Proc], int, bool, bool, float]:
        """BFS over native C lts:rho:transitions returning:
        (terminal_map_by_top_bag_key, visited_count, finished, cycle_detected, total_ms).
        """
        init_key = top_par_bag_key(initial)
        visited: Dict[Tuple[object, ...], Proc] = {init_key: initial}
        terminals: Dict[Tuple[object, ...], Proc] = {}
        frontier: List[Tuple[Tuple[object, ...], Proc]] = [(init_key, initial)]
        edges: Dict[Tuple[object, ...], Set[Tuple[object, ...]]] = {}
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
            next_frontier: List[Tuple[Tuple[object, ...], Proc]] = []
            for key, proc, succs in zip(batch_keys, batch_procs, succ_lists):
                if not succs:
                    terminals[key] = proc
                    edges[key] = set()
                else:
                    skeys: Set[Tuple[object, ...]] = set()
                    for succ in succs:
                        sk = top_par_bag_key(succ)
                        skeys.add(sk)
                        if sk not in visited:
                            if len(visited) >= max_states:
                                finished = False
                                break
                            visited[sk] = succ
                            next_frontier.append((sk, succ))
                    edges[key] = skeys
            frontier = next_frontier

        cycle = _graph_has_cycle(edges)
        return terminals, len(visited), finished, cycle, total_ms

    def run_tcalc(
        self,
        rules_text: str,
        initial_atom: str,
        *,
        observe: str = "outcomes",
        budget: Optional[int] = None,
    ) -> Dict[str, object]:
        tcalc_lines = [rules_text.rstrip()]
        if budget is not None:
            tcalc_lines.append(f"(budget {budget})")
        tcalc_lines.append(initial_atom)
        tcalc_file = self.temp_dir() / "run.tcalc"
        tcalc_file.write_text("\n".join(tcalc_lines) + "\n", encoding="utf-8")
        args = ["--lang", "tcalc"]
        if observe == "run":
            args.extend(["--profile", "observe=run"])
        args.append(str(tcalc_file))
        _, stdout, _, ms = self.run(args)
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
            "outcomes": outcomes,
            "states": states,
            "explored": explored,
            "ms": ms,
        }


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


def _graph_has_cycle(edges: Dict[Tuple[object, ...], Set[Tuple[object, ...]]]) -> bool:
    color: Dict[Tuple[object, ...], int] = {}

    def dfs(u: Tuple[object, ...]) -> bool:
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
# Parity evaluation for a single program
# ---------------------------------------------------------------------------

def check_program_parity(
    runner: CettaRunner,
    rules_text: str,
    label: str,
    source_text: str,
    syntax: str,
    *,
    source_path: Optional[Path] = None,
    budget: int = 100000,
    verify_sink: Optional[List[Tuple[str, str, str]]] = None,
    reduction_limit: Optional[int] = None,
) -> Dict[str, object]:
    result: Dict[str, object] = {
        "label": label,
        "syntax": syntax,
        "category": "",
        "residual_match": None,
        "exact_order_match": None,
        "native_outcomes_count": None,
        "tcalc_outcomes_count": None,
        "all_outcomes_match": None,
        "tcalc_run_work": None,
        "tcalc_run_ms": None,
        "tcalc_outcomes_work": None,
        "tcalc_outcomes_ms": None,
        "native_ms": None,
        "note": "",
    }

    try:
        ast = parse_and_elaborate(source_text, syntax)
    except OutOfCoreSyntax as exc:
        result["category"] = "OUT_OF_CORE_SYNTAX"
        result["note"] = str(exc)
        return result

    encoded = encode_rho_to_tcalc(ast)
    if verify_sink is not None and not ast_has_free_names(ast):
        verify_sink.append((label, ast_to_rho_module_term(ast), encoded))

    # 1. Run native --lang rhocalc
    if source_path is not None:
        nat_rc, nat_out, nat_err, nat_ms = runner.run_native_rhocalc(
            source_path, syntax=syntax, reduction_limit=reduction_limit
        )
    else:
        nat_rc, nat_out, nat_err, nat_ms = runner.run_native_rhocalc_text(
            source_text, syntax=syntax, reduction_limit=reduction_limit
        )
    result["native_ms"] = round(nat_ms, 2)

    # Handle bounded divergent case (native exit code 3 = reduction limit exhausted)
    if nat_rc == 3:
        tc_out = runner.run_tcalc(rules_text, encoded, observe="outcomes", budget=min(budget, 2000))
        tc_run = runner.run_tcalc(rules_text, encoded, observe="run", budget=min(budget, 500))
        nat_terms, nat_vis, nat_fin, nat_cyc, _ = runner.native_all_end_states(ast, max_states=32)
        tc_exp = tc_out["explored"]
        assert isinstance(tc_exp, dict)
        tc_run_exp = tc_run["explored"]
        assert isinstance(tc_run_exp, dict)
        tc_states = tc_run["states"]
        assert isinstance(tc_states, list) and tc_states
        # Native stdout line 0 is the bounded residual; stderr carries the limit warning.
        nat_first_line = next(
            (ln.strip() for ln in nat_out.splitlines() if ln.strip() and not ln.strip().startswith("warning:")),
            "",
        )
        nat_res_ast = parse_and_elaborate(nat_first_line, syntax)
        tc_run_ast = decode_tcalc_store_line(tc_states[-1])
        residual_match = top_par_bag_key(nat_res_ast) == top_par_bag_key(tc_run_ast)
        result["tcalc_run_work"] = tc_run_exp["work"]
        result["tcalc_run_ms"] = round(float(tc_run["ms"]), 2)
        result["tcalc_outcomes_work"] = tc_exp["work"]
        result["tcalc_outcomes_ms"] = round(float(tc_out["ms"]), 2)
        result["native_outcomes_count"] = len(nat_terms)
        result["tcalc_outcomes_count"] = len(tc_out["outcomes"])
        both_divergent = (
            len(nat_terms) == 0
            and len(tc_out["outcomes"]) == 0
            and nat_cyc
            and bool(tc_exp["cycle"])
            and bool(tc_run_exp["cycle"])
        )
        result["residual_match"] = residual_match
        result["exact_order_match"] = top_par_ordered_key(nat_res_ast) == top_par_ordered_key(tc_run_ast)
        result["all_outcomes_match"] = both_divergent
        result["category"] = "EXACT_MATCH" if (both_divergent and residual_match) else "DIVERGE_TCALC_GAP"
        result["note"] = (
            f"divergent self-recreation: native rc=3 (cycle={nat_cyc}, 0 terminals), "
            f"tcalc observe=run cycle={tc_run_exp['cycle']} (work={tc_run_exp['work']}, residual matches), "
            f"observe=outcomes cycle={tc_exp['cycle']} (0 outcomes)"
        )
        return result

    nat_residual_text = nat_out.strip()
    nat_residual_ast = parse_and_elaborate(nat_residual_text, syntax)
    nat_residual_bag = top_par_bag_key(nat_residual_ast)
    nat_residual_ord = top_par_ordered_key(nat_residual_ast)

    # 2. Run derived 4 rules via --lang tcalc (both observe=run and observe=outcomes)
    tc_run = runner.run_tcalc(rules_text, encoded, observe="run", budget=budget)
    tc_out = runner.run_tcalc(rules_text, encoded, observe="outcomes", budget=budget)

    tc_run_exp = tc_run["explored"]
    tc_out_exp = tc_out["explored"]
    assert isinstance(tc_run_exp, dict) and isinstance(tc_out_exp, dict)

    result["tcalc_run_work"] = tc_run_exp["work"]
    result["tcalc_run_ms"] = round(float(tc_run["ms"]), 2)
    result["tcalc_outcomes_work"] = tc_out_exp["work"]
    result["tcalc_outcomes_ms"] = round(float(tc_out["ms"]), 2)

    tc_states = tc_run["states"]
    assert isinstance(tc_states, list) and tc_states
    tc_run_ast = decode_tcalc_store_line(tc_states[-1])
    tc_run_bag = top_par_bag_key(tc_run_ast)
    tc_run_ord = top_par_ordered_key(tc_run_ast)

    tc_outcome_lines = tc_out["outcomes"]
    assert isinstance(tc_outcome_lines, list)
    tc_outcome_asts = [decode_tcalc_store_line(ln) for ln in tc_outcome_lines]
    tc_outcome_bags = {top_par_bag_key(a): a for a in tc_outcome_asts}
    result["tcalc_outcomes_count"] = len(tc_outcome_bags)

    # 3. Compute ALL reachable end states in native C engine via lts:rho:transitions
    nat_terminals, nat_vis, nat_fin, nat_cyc, nat_bfs_ms = runner.native_all_end_states(ast, max_states=128)
    result["native_outcomes_count"] = len(nat_terminals)

    all_outcomes_match = (
        nat_fin
        and bool(tc_out_exp["finished"])
        and set(nat_terminals.keys()) == set(tc_outcome_bags.keys())
    )
    result["all_outcomes_match"] = all_outcomes_match

    # Deterministic vs nondeterministic residual comparison
    is_nondet = len(nat_terminals) > 1 or len(tc_outcome_bags) > 1
    if not is_nondet:
        residual_match = nat_residual_bag == tc_run_bag
        exact_order = nat_residual_ord == tc_run_ord
    else:
        # For nondeterministic programs, each engine's canonical schedule may
        # pick a different branch; parity requires mutual membership AND exact
        # equality of the complete reachable end-state sets.
        residual_match = (
            nat_residual_bag in tc_outcome_bags
            and tc_run_bag in nat_terminals
            and all_outcomes_match
        )
        exact_order = nat_residual_ord == tc_run_ord

    result["residual_match"] = residual_match
    result["exact_order_match"] = exact_order

    if residual_match and all_outcomes_match:
        result["category"] = "EXACT_MATCH"
        notes: List[str] = []
        if is_nondet:
            notes.append(f"nondeterministic: all {len(nat_terminals)} reachable end states match")
            if nat_residual_bag != tc_run_bag:
                notes.append("canonical single-run chose different valid branches")
        elif exact_order:
            notes.append("exact match (parallel order identical)")
        else:
            notes.append("match up to parallel order")
        if ast_has_free_names(ast):
            notes.append("uses closed-quote scope sealing + ground (FreeName ...)")
        result["note"] = "; ".join(notes)
    else:
        result["category"] = "DIVERGE_TCALC_GAP"
        same_deep = full_structural_key(nat_residual_ast) == full_structural_key(tc_run_ast)
        diag = (
            f"native={ast_to_mrho(nat_residual_ast)} vs tcalc={ast_to_mrho(tc_run_ast)} "
            f"(native_outcomes={len(nat_terminals)}, tcalc_outcomes={len(tc_outcome_bags)}, "
            f"full_struct_eq={same_deep})"
        )
        result["note"] = diag

    return result


# ---------------------------------------------------------------------------
# Explicit self-tests: shadowing, nondeterminism, and calculus-boundary probes
# ---------------------------------------------------------------------------

EXTRA_PROBES: List[Tuple[str, str, str, str]] = [
    (
        "probe_shadowing_nested_recv_uses_inner_and_outer",
        "rho",
        "for ($x <- @{0}) { for ($x <- $x) { *$x } } | @{0}!(@{0}!(0)) | @{@{0}!(0)}!(@{0}!(0))",
        "shadowing: outer $x as inner channel, inner $x shadows outer in body",
    ),
    (
        "probe_shadowing_quotedrop_in_nested_body",
        "rho",
        "for ($x <- @{0}) { for ($y <- @{0}) { @{*$x}!(0) | *$y } } | @{0}!(@{0}!(0)) | @{0}!(0) | for ($z <- @{@{0}!(0)}) { 0 }",
        "nested non-shadowing binders with @{*$x} -> x0 and *$y -> x3",
    ),
    (
        "probe_nondet_two_receivers_one_send",
        "rho",
        "@{0}!(0) | for ($x <- @{0}) { @{0}!(*$x) } | for ($y <- @{0}) { @{@{0}!(0)}!(*$y) }",
        "nondeterministic race: 2 distinct receivers compete for 1 send (2 end states)",
    ),
    (
        "probe_nondet_diamond_confluent",
        "rho",
        "@{0}!(0) | for ($x <- @{0}) { 0 } | @{@{0}!(0)}!(0) | for ($y <- @{@{0}!(0)}) { 0 }",
        "nondeterministic diamond: 2 independent redexes converge to 1 end state",
    ),
    (
        "probe_nondet_three_way_send_race",
        "rho",
        "@{0}!(0) | @{0}!(@{0}!(0)) | @{0}!(@{@{0}!(0)}!(0)) | for ($x <- @{0}) { *$x }",
        "nondeterministic 3-way send race (3 distinct reachable end states)",
    ),
    (
        "probe_gap_dynamic_quotedrop_cancel",
        "rho",
        "for ($x <- @{0}) { @{@{0}!(0)}!(*$x) } | @{0}!(*@{@{@{0}!(0)}!(0)}) | for ($y <- @{@{0}!(0)}) { $y!(0) } | for ($z <- @{@{@{0}!(0)}!(0)}) { 0 }",
        "boundary probe: dynamic @(*(@r)) = @r created at runtime by Comm",
    ),
    (
        "probe_gap_quoted_bag_commutativity",
        "mrho",
        "(rho:par (rho:send (rho:quote (rho:par (rho:send (rho:quote rho:nil) rho:nil) (rho:recv (rho:quote rho:nil) $z rho:nil))) rho:nil) (rho:recv (rho:quote (rho:par (rho:recv (rho:quote rho:nil) $z rho:nil) (rho:send (rho:quote rho:nil) rho:nil))) $x rho:nil))",
        "boundary probe: quoted-bag commutativity @(P | Q) = @(Q | P) in channel name",
    ),
    (
        "probe_gap_quoted_zero_identity",
        "mrho",
        "(rho:par (rho:send (rho:quote (rho:par rho:nil (rho:send (rho:quote rho:nil) rho:nil))) rho:nil) (rho:recv (rho:quote (rho:send (rho:quote rho:nil) rho:nil)) $x rho:nil))",
        "boundary probe: quoted-zero @(0 | P) = @(P) in channel name",
    ),
    (
        "probe_quoted_alpha_equivalence",
        "mrho",
        "(rho:par (rho:send (rho:quote (rho:recv (rho:quote rho:nil) $x (rho:drop $x))) rho:nil) (rho:recv (rho:quote (rho:recv (rho:quote rho:nil) $w (rho:drop $w))) $z rho:nil))",
        "boundary probe: alpha-equivalence of quoted PInput under NQuote",
    ),
    (
        "control1_quoted_zero_par_comm",
        "rho",
        "for ($x <- @{0 | @{0}!(0)}) { 0 } | @{@{0}!(0)}!(0)",
        "control 1: { @({0 | A})?.{0} | @(A)!(0) } -> 0",
    ),
    (
        "control2_dynamic_quotedrop_comm",
        "rho",
        "for ($x <- @{0}) { $x!(0) } | @{0}!(*@{@{0}!(0)}) | for ($y <- @{@{0}!(0)}) { 0 }",
        "control 2: { b?.{x!(0)} | b!(*(a)) | a?.{0} } -> 0",
    ),
    (
        "control3b_reflective_static_drop_quote",
        "rho",
        "*@{0}",
        "control 3b1: reflective *@{0} stays *@{0}",
    ),
    (
        "control3b_reflective_static_drop_after_comm",
        "rho",
        "for ($x <- @{0}) { *@{0} } | @{0}!(0)",
        "control 3b2: reflective for($x<-@{0}){*@{0}} | @{0}!(0) stays *@{0}",
    ),
]


def generate_random_dynamic_name_programs(count: int = 48, seed: int = 20261226) -> List[Tuple[str, str, str, str]]:
    """Deterministic seeded generator of terminating pure rho programs that
    dynamically construct quoted channels via Comm from dropped names *(@r),
    nested/reordered/0-padded Par bags under @(...), shadowing binders,
    multi-hop chains, and races."""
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
    for i in range(count):
        kind = i % 6
        subset = rng.sample(atoms, k=rng.randint(2, 3))
        b = rng.choice(base_chans)
        if kind == 0:
            # 1-hop dynamic @(*(@(P))) = @(P) with 0-padded/nested P
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            payload = rng.choice(["0", "@{0}!(0)", "*@{0}"])
            src = (
                f"for ($x <- {b}) {{ $x!({payload}) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ *$y }}"
            )
            desc = "rand dynamic @(*a) + quoted Par normalization"
        elif kind == 1:
            # 2-hop chain dynamically passing a dropped quoted Par twice
            b2 = "@{@{0}!(0) | 0}"
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            p3 = pad_par(subset[:2])
            src = (
                f"for ($x <- @{{0}}) {{ @{{{p3}}}!(*$x) }} | "
                f"@{{0}}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p3}}}) {{ $y!(0) }} | "
                f"for ($z <- @{{{p2}}}) {{ 0 }}"
            )
            desc = "rand 2-hop dynamic @(*a) chain"
        elif kind == 2:
            # Quoted bag commutativity + associativity + zero identity with binders inside quote
            q_items = [
                f"for ($k <- @{{0}}) {{ *$k }}",
                f"@{{0}}!({rng.choice(['0', '*@{0}'])})",
                rng.choice(subset),
            ]
            p1 = pad_par(q_items)
            p2 = pad_par(q_items)
            src = f"for ($x <- @{{{p1}}}) {{ 0 }} | @{{{p2}}}!(0)"
            desc = "rand quoted bag ACU + binder alpha"
        elif kind == 3:
            # Shadowing receiver with dynamic drop and reordered quoted bag
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            src = (
                f"for ($x <- {b}) {{ for ($x <- $x) {{ *$x }} }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"@{{{p2}}}!(@{{0}}!(0))"
            )
            desc = "rand shadowing + dynamic @(*a) + quoted Par"
        elif kind == 4:
            # Nondeterministic race on dynamically constructed equal channels (2 outcomes)
            p1 = pad_par(subset)
            p2 = pad_par(subset)
            p3 = pad_par(subset)
            src = (
                f"for ($x <- {b}) {{ $x!(0) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ @{{0}}!(0) }} | "
                f"for ($z <- @{{{p3}}}) {{ * @{{0}} }}"
            )
            desc = "rand nondet race on dynamic equal channels"
        else:
            # Negative control: genuinely inequivalent quoted bags must stay stuck
            other = [a for a in atoms if a not in subset][0]
            p1 = pad_par(subset)
            p2 = pad_par(list(subset) + [other])
            src = (
                f"for ($x <- {b}) {{ $x!(0) }} | "
                f"{b}!(*@{{{p1}}}) | "
                f"for ($y <- @{{{p2}}}) {{ 0 }}"
            )
            desc = "rand inequivalent dynamic channels negative control"
        cases.append((f"rand_dyn_{i:02d}", "rho", src, desc))
    return cases


def audit_rhocalc_run_outcomes_tsv() -> List[Dict[str, str]]:
    """Inspect tests/rhocalc_run_outcomes.tsv so every tests/rhocalc_run* entry
    is accounted for honestly."""
    rows: List[Dict[str, str]] = []
    if not RHOCALC_RUN_OUTCOMES_TSV.exists():
        return rows
    for line in RHOCALC_RUN_OUTCOMES_TSV.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split("\t")
        name, fixture, expected_count, mode, expr = parts[:5]
        if expr == "(pure:comm)":
            rows.append({
                "name": name,
                "expr": expr,
                "category": "PURE_ALIAS",
                "note": "identical to tests/rhocalc_run/core_comm_run.mrho",
            })
        else:
            rows.append({
                "name": name,
                "expr": expr,
                "category": "OUT_OF_CORE_SYNTAX",
                "note": f"rhometta extension (rhometta:eval / rho:val / MeTTa space+state; mode={mode})",
            })
    return rows


def discover_default_cetta() -> Path:
    fallback = ROOT / "runtime/cetta"
    if fallback.is_file() and os.access(fallback, os.X_OK):
        return fallback
    candidates = [
        p
        for p in (ROOT / "runtime").glob("cetta-core*")
        if p.is_file() and os.access(p, os.X_OK) and not p.name.endswith(".proc-scope")
    ]
    if candidates:
        candidates.sort(key=lambda p: p.stat().st_mtime, reverse=True)
        return candidates[0]
    raise FileNotFoundError("no default cetta binary found under runtime/; pass --cetta")


def print_table(title: str, rows: Sequence[Dict[str, object]]) -> None:
    print(f"\n=== {title} ===")
    header = (
        f"{'Program':<52} {'Category':<18} {'Res':<5} "
        f"{'EndStates(N/T)':<15} {'RunWork/ms':<15} {'OutWork/ms':<15} Notes"
    )
    print(header)
    print("-" * len(header))
    for r in rows:
        res_s = "YES" if r["residual_match"] else ("NO" if r["residual_match"] is False else "-")
        n_c = r["native_outcomes_count"]
        t_c = r["tcalc_outcomes_count"]
        eq_mark = "=" if r["all_outcomes_match"] else ("!=" if r["all_outcomes_match"] is False else "-")
        end_s = f"{n_c}/{t_c} ({eq_mark})" if n_c is not None else "-"
        rw = f"{r['tcalc_run_work']}/{r['tcalc_run_ms']}" if r["tcalc_run_work"] is not None else "-"
        ow = f"{r['tcalc_outcomes_work']}/{r['tcalc_outcomes_ms']}" if r["tcalc_outcomes_work"] is not None else "-"
        print(
            f"{str(r['label']):<52} {str(r['category']):<18} {res_s:<5} "
            f"{end_s:<15} {rw:<15} {ow:<15} {r['note']}"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="Path to cetta executable")
    parser.add_argument("work", type=Path, help="Working directory for compiled outputs")
    parser.add_argument(
        "--archive-ref",
        type=str,
        default=None,
        help="Optional git ref to stage clean lib/langdef/tests/tcalc under work",
    )
    parser.add_argument("--budget", type=int, default=100000, help="tcalc exploration work budget")
    parser.add_argument("--json", type=Path, default=None, help="Optional JSON report output path")
    args = parser.parse_args()

    cetta_bin = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    # Self-check: decode_tcalc_store_line must reject un-opened top-level PZero / PPar
    for bad_line in ("(outcome (PZero))", "(outcome (PPar (PZero) (PZero)))"):
        try:
            decode_tcalc_store_line(bad_line)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"decode_tcalc_store_line failed to reject top-level {bad_line!r}")

    with CettaRunner(cetta_bin, work, args.archive_ref) as runner:
        rules_text = runner.derive_rho_rules("reflective")
        rules_ord = runner.derive_rho_rules("ordinary")
        print("Derived .tcalc presentation dynamically from tests/tcalc/modules/gslt/Rho.module:")
        print(rules_text.rstrip())

        corpus_rows: List[Dict[str, object]] = []
        closed_verify_items: List[Tuple[str, str, str]] = []

        # 1. Every program file in tests/rhocalc_run/
        #    Note: `closed_quote_keeps_its_name` exercises Meredith-Radestock (2005)
        #    atomic name-equivalence substitution (a closed quote @{*y | *y} is
        #    impervious to outer receive substitution; see docs/rhocalc.md) rather
        #    than Rholang/MeTTaIL structural HOAS substitution under NQuote.
        run_files = sorted(
            p for p in RHOCALC_RUN_DIR.iterdir()
            if p.is_file() and p.suffix in (".mrho", ".rho")
        )
        for path in run_files:
            syntax = "mrho" if path.suffix == ".mrho" else "rho"
            text = path.read_text(encoding="utf-8")
            row = check_program_parity(
                runner,
                rules_text,
                str(path.relative_to(ROOT)),
                text,
                syntax,
                source_path=path,
                budget=args.budget,
                verify_sink=closed_verify_items,
            )
            corpus_rows.append(row)

        # 2. Standalone .expected in tests/rhocalc_run/ paired by Makefile with
        #    tests/rhocalc/paper_divergence_self_recreates_h4.mrho (--rho-reduction-limit 4)
        if DIVERGENCE_EXPECTED.exists() and DIVERGENCE_SOURCE.exists():
            row = check_program_parity(
                runner,
                rules_text,
                f"{DIVERGENCE_EXPECTED.relative_to(ROOT)} [src: {DIVERGENCE_SOURCE.name}]",
                DIVERGENCE_SOURCE.read_text(encoding="utf-8"),
                "mrho",
                source_path=DIVERGENCE_SOURCE,
                budget=args.budget,
                verify_sink=closed_verify_items,
                reduction_limit=4,
            )
            corpus_rows.append(row)

        # 3. Every program file in examples/rho/pure/
        example_files = sorted(
            p for p in PURE_EXAMPLES_DIR.iterdir()
            if p.is_file() and p.suffix in (".mrho", ".rho")
        )
        for path in example_files:
            syntax = "mrho" if path.suffix == ".mrho" else "rho"
            text = path.read_text(encoding="utf-8")
            row = check_program_parity(
                runner,
                rules_text,
                str(path.relative_to(ROOT)),
                text,
                syntax,
                source_path=path,
                budget=args.budget,
                verify_sink=closed_verify_items,
            )
            corpus_rows.append(row)

        # 4. Explicit shadowing, nondeterminism, and normalization controls
        probe_rows: List[Dict[str, object]] = []
        for label, syntax, src, desc in EXTRA_PROBES:
            row = check_program_parity(
                runner,
                rules_text,
                label,
                src,
                syntax,
                budget=args.budget,
                verify_sink=closed_verify_items,
            )
            row["note"] = f"{desc} | {row['note']}"
            probe_rows.append(row)

        # 4b. Control 3a: ordinary mode { a?.{*(x)} | a!(0) } must stay *(@(0)), NOT 0.
        ast_ord = parse_and_elaborate("for ($x <- @{0}) { *$x } | @{0}!(0)", "rho")
        enc_ord = encode_rho_to_tcalc(ast_ord)
        tc_ord = runner.run_tcalc(rules_ord, enc_ord, observe="outcomes", budget=args.budget)
        ord_ok = tc_ord["outcomes"] == ["(outcome (PDrop (NQuote (PZero))))"]
        print(f"\n=== CONTROL 3a (ordinary mode) ===")
        print(f"  {{ a?.{{*(x)}} | a!(0) }} -> {tc_ord['outcomes']} ({'PASS' if ord_ok else 'FAIL'})")

        # 5. Deterministic seeded randomized dynamic-quoted-name generator
        rand_rows: List[Dict[str, object]] = []
        for label, syntax, src, desc in generate_random_dynamic_name_programs(count=48, seed=20261226):
            row = check_program_parity(
                runner,
                rules_text,
                label,
                src,
                syntax,
                budget=args.budget,
                verify_sink=closed_verify_items,
            )
            row["note"] = f"{desc} | {row['note']}"
            rand_rows.append(row)

        encoder_audit = runner.verify_closed_terms_with_space_program_batch(closed_verify_items)
        tsv_rows = audit_rhocalc_run_outcomes_tsv()

    print_table("CORPUS: tests/rhocalc_run + examples/rho/pure", corpus_rows)
    print_table("PROBES: shadowing, nondeterminism, and normalization controls", probe_rows)
    rand_exact = sum(1 for r in rand_rows if r["category"] == "EXACT_MATCH")
    rand_gaps = sum(1 for r in rand_rows if r["category"] == "DIVERGE_TCALC_GAP")
    print(f"\n=== RANDOMIZED DYNAMIC-QUOTED-NAME PARITY ({len(rand_rows)} programs, seed=20261226) ===")
    print(f"  EXACT_MATCH={rand_exact}/{len(rand_rows)} DIVERGE_TCALC_GAP={rand_gaps}")
    if rand_gaps:
        print_table("RANDOMIZED FAILURES", [r for r in rand_rows if r["category"] != "EXACT_MATCH"])

    print(f"\n=== ENCODER CROSS-CHECK vs space-program:encode-term ({len(encoder_audit)} closed terms) ===")
    matched_enc = sum(1 for _, st, _ in encoder_audit if st == "MATCH")
    refused_enc = [(lbl, det) for lbl, st, det in encoder_audit if st != "MATCH"]
    print(f"  byte-identical to space-program:encode-term: {matched_enc}/{len(encoder_audit)}")
    for lbl, det in refused_enc:
        print(f"  space-program:encode-term refused {lbl}: {det}")

    print(f"\n=== tests/rhocalc_run_outcomes.tsv ({len(tsv_rows)} rows) ===")
    for r in tsv_rows:
        print(f"  {r['name']:<36} {r['category']:<18} {r['expr']:<28} {r['note']}")

    # Summary counts
    exact = sum(1 for r in corpus_rows if r["category"] == "EXACT_MATCH")
    gaps = sum(1 for r in corpus_rows if r["category"] == "DIVERGE_TCALC_GAP")
    ooc = sum(1 for r in corpus_rows if r["category"] == "OUT_OF_CORE_SYNTAX")
    probe_gaps = sum(1 for r in probe_rows if r["category"] != "EXACT_MATCH")
    print(
        f"\nCORPUS SUMMARY: total={len(corpus_rows)} "
        f"EXACT_MATCH={exact} DIVERGE_TCALC_GAP={gaps} OUT_OF_CORE_SYNTAX={ooc}"
    )

    if args.json is not None:
        payload = {
            "derived_rules": rules_text,
            "corpus": corpus_rows,
            "probes": probe_rows,
            "control3a_ordinary_outcomes": tc_ord["outcomes"],
            "randomized": rand_rows,
            "rhocalc_run_outcomes_tsv": tsv_rows,
        }
        args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if not ord_ok:
        print(f"FAIL: Control 3a (ordinary mode) unexpected outcomes: {tc_ord['outcomes']}", file=sys.stderr)
        return 1
    if gaps or probe_gaps or rand_gaps or refused_enc:
        print(
            f"FAIL: parity gaps detected (corpus={gaps}, probes={probe_gaps}, "
            f"randomized={rand_gaps}, encoder_refused={len(refused_enc)})",
            file=sys.stderr,
        )
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
