#!/usr/bin/env python3
"""Independent truth oracle and verification suite for derived OSLF modalities
over presented branching step relations of installed HO theories in Relay.

Verifies:
1. Standalone execution and every section of examples/relay/observations/modal_steps.metta
2. Independent Python truth oracle for Sealed (closed, mentions, normal, ready,
   reduce candidates & full derivation tree, step set) differential-checked
   against Relay — including OpenLift, InBody, mayApply(Quoted|OpenLift),
   mayDrop(Function), and congruence-wrapped duplicate redexes
3. Independent Python truth oracle for Dependent vs ExplicitPaths covering all
   19 contract rules (including IndG NatZero/NatNext/InspectNumber and
   WrittenJ WrittenReflexive/WrittenPath) differential-checked against Relay
4. Exhaustive OSLF adjunction checks over all 2^|U| x 2^|U| predicate pairs on
   live Relay-derived spans (16,384 Sealed pairs + 1,024 Dependent + 1,024
   ExplicitPaths), proving dia -| box_adj, dia_past -| box_fwd, refuting
   dia -| box_fwd, and proving strict revision monotonicity (Dep subsetneq Exp)
5. Duplicate derivation multiplicity preservation vs modal Boolean invariance
6. Dynamic hosting parity and scope-reset boundary checks on Sealed.module
   (guest:open vs guest:scoped (("Seal" 0)))
7. Live capability grants (world:grant/revoke/fork/duplicate grants/reissue)
8. Honest three-valued bounded/pending search, Kleene information monotonicity,
   and exhaustive 64-pair Relay modal:check exercising modal_steps.metta directly
9. Cross-theory replay refusals, swapped targets, arity/universe/span guards
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Iterable


ROOT = Path(__file__).resolve().parents[2]
CETTA = ROOT / "cetta"
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "modal_steps.metta"
SEALED_MODULE = ROOT / "langdef" / "relay" / "Sealed.module"


class CheckFailure(RuntimeError):
    pass


CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure(f"FAIL: {msg}")


def check_eq(actual: Any, expected: Any, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if actual != expected:
        raise CheckFailure(
            f"FAIL: {msg}\n  expected: {expected!r}\n  actual:   {actual!r}"
        )


# ---------------------------------------------------------------------------
# Minimal total S-expression parser for Relay output lines
# ---------------------------------------------------------------------------

def tokenize_sexp(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()[]":
            tokens.append(ch)
            i += 1
        elif ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                elif text[j] == '"':
                    j += 1
                    closed = True
                    break
                else:
                    j += 1
            if not closed:
                raise CheckFailure(f"unterminated string literal starting at index {i}")
            tokens.append(text[i:j])
            i = j
        else:
            j = i
            while j < n and (not text[j].isspace()) and text[j] not in "()[]":
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def parse_sexps(text: str) -> list[Any]:
    tokens = tokenize_sexp(text)
    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise CheckFailure("unexpected EOF while parsing S-expression")
        tok = tokens[pos]
        pos += 1
        if tok in ("(", "["):
            close = ")" if tok == "(" else "]"
            items: list[Any] = []
            while pos < len(tokens) and tokens[pos] != close:
                items.append(parse_one())
            if pos >= len(tokens) or tokens[pos] != close:
                raise CheckFailure(f"unclosed {tok!r} in S-expression")
            pos += 1
            return tuple(items)
        if tok in (")", "]"):
            raise CheckFailure(f"unexpected closing token {tok!r}")
        if tok.startswith('"') and tok.endswith('"'):
            return tok[1:-1]
        if tok == "True":
            return True
        if tok == "False":
            return False
        try:
            return int(tok)
        except ValueError:
            return tok

    out: list[Any] = []
    while pos < len(tokens):
        out.append(parse_one())
    return out


def run_relay_file(
    path: Path,
    extra_args: list[str] | None = None,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    cmd = [str(CETTA), "--lang", "relay"]
    if extra_args:
        cmd.extend(extra_args)
    cmd.append(str(path))
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    if proc.returncode != 0:
        raise CheckFailure(
            f"cetta exited with {proc.returncode}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    rows: list[Any] = []
    unit_lines = 0
    for line in proc.stdout.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        parsed = parse_sexps(stripped)
        if len(parsed) != 1 or not isinstance(parsed[0], tuple):
            raise CheckFailure(f"unexpected Relay output line: {stripped!r}")
        items = parsed[0]
        if items == ((),):
            unit_lines += 1
            continue
        for item in items:
            check(item != (), f"unexpected unit item () inside non-unit line: {stripped!r}")
            rows.append(item)
    if expected_unit_lines is not None:
        check_eq(unit_lines, expected_unit_lines, f"expected {expected_unit_lines} unit lines from {path.name}")
    return rows


def run_relay_snippet(
    source: str,
    extra_args: list[str] | None = None,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".metta", encoding="utf-8", delete=True
    ) as tf:
        tf.write(source)
        tf.flush()
        return run_relay_file(
            Path(tf.name),
            extra_args=extra_args,
            expected_unit_lines=expected_unit_lines,
        )


def tagged_dict(section: tuple[Any, ...], expected_tag: str) -> dict[str, tuple[Any, ...]]:
    check(len(section) >= 1 and section[0] == expected_tag, f"expected section {expected_tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 1, f"malformed entry {entry!r} in {expected_tag}")
        key = str(entry[0])
        check(key not in out, f"duplicate field {key!r} in {expected_tag}")
        out[key] = entry[1:]
    return out


# ---------------------------------------------------------------------------
# Independent Python Truth Oracle 1: Sealed (langdef/relay/Sealed.module)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SVar:
    idx: int


@dataclass(frozen=True)
class SSym:
    label: tuple[str, ...]


@dataclass(frozen=True)
class SAbs:
    body: "STerm"


@dataclass(frozen=True)
class SCall:
    fn: "STerm"
    arg: "STerm"


@dataclass(frozen=True)
class SSeal:
    inner: "STerm"


@dataclass(frozen=True)
class SLift:
    inner: "STerm"


@dataclass(frozen=True)
class SDrop:
    inner: "STerm"


STerm = SVar | SSym | SAbs | SCall | SSeal | SLift | SDrop


def s_shift(t: STerm, delta: int, cutoff: int = 0) -> STerm:
    if isinstance(t, SVar):
        return SVar(t.idx + delta) if t.idx >= cutoff else t
    if isinstance(t, SSym):
        return t
    if isinstance(t, SAbs):
        return SAbs(s_shift(t.body, delta, cutoff + 1))
    if isinstance(t, SCall):
        return SCall(s_shift(t.fn, delta, cutoff), s_shift(t.arg, delta, cutoff))
    if isinstance(t, SSeal):
        return SSeal(s_shift(t.inner, delta, cutoff))
    if isinstance(t, SLift):
        return SLift(s_shift(t.inner, delta, cutoff))
    if isinstance(t, SDrop):
        return SDrop(s_shift(t.inner, delta, cutoff))
    raise CheckFailure(f"unknown STerm: {t!r}")


def s_subst(body: STerm, arg: STerm, depth: int = 0) -> STerm:
    if isinstance(body, SVar):
        if body.idx == depth:
            return s_shift(arg, depth, 0)
        if body.idx > depth:
            return SVar(body.idx - 1)
        return body
    if isinstance(body, SSym):
        return body
    if isinstance(body, SAbs):
        return SAbs(s_subst(body.body, arg, depth + 1))
    if isinstance(body, SCall):
        return SCall(s_subst(body.fn, arg, depth), s_subst(body.arg, arg, depth))
    if isinstance(body, SSeal):
        return SSeal(s_subst(body.inner, arg, depth))
    if isinstance(body, SLift):
        return SLift(s_subst(body.inner, arg, depth))
    if isinstance(body, SDrop):
        return SDrop(s_subst(body.inner, arg, depth))
    raise CheckFailure(f"unknown STerm: {body!r}")


def s_scoped(local_depth: int, t: STerm) -> bool:
    if isinstance(t, SVar):
        return 0 <= t.idx < local_depth
    if isinstance(t, SSym):
        return True
    if isinstance(t, SAbs):
        return s_scoped(local_depth + 1, t.body)
    if isinstance(t, SCall):
        return s_scoped(local_depth, t.fn) and s_scoped(local_depth, t.arg)
    if isinstance(t, SSeal):
        return s_scoped(0, t.inner)
    if isinstance(t, SLift):
        return s_scoped(local_depth, t.inner)
    if isinstance(t, SDrop):
        return s_scoped(local_depth, t.inner)
    raise CheckFailure(f"unknown STerm: {t!r}")


def s_closed(t: STerm) -> bool:
    return s_scoped(0, t)


def s_mentions(stage_depth: int, binder_offset: int, t: STerm) -> bool:
    """Exact semantics of Sealed.mentions(s, t).
    `stage_depth` variables have localVar(s, x); `binder_offset` inner Abs
    binders introduced inside InBody do not have localVar(s, _)."""
    if isinstance(t, SVar):
        return binder_offset <= t.idx < binder_offset + stage_depth
    if isinstance(t, SSym):
        return False
    if isinstance(t, SAbs):
        return s_mentions(stage_depth, binder_offset + 1, t.body)
    if isinstance(t, SCall):
        return s_mentions(stage_depth, binder_offset, t.fn) or s_mentions(stage_depth, binder_offset, t.arg)
    if isinstance(t, SSeal):
        return False
    if isinstance(t, SLift):
        return s_mentions(stage_depth, binder_offset, t.inner)
    if isinstance(t, SDrop):
        return s_mentions(stage_depth, binder_offset, t.inner)
    raise CheckFailure(f"unknown STerm: {t!r}")


def s_normal_shape(stage_depth: int, t: STerm) -> str | None:
    if isinstance(t, SVar):
        return "Neutral" if 0 <= t.idx < stage_depth else None
    if isinstance(t, SSym):
        return "Neutral"
    if isinstance(t, SSeal):
        return "Quoted"
    if isinstance(t, SAbs):
        inner = s_normal_shape(stage_depth + 1, t.body)
        return "Function" if inner is not None else None
    if isinstance(t, SCall):
        h = s_normal_shape(stage_depth, t.fn)
        k = s_normal_shape(stage_depth, t.arg)
        if h in ("Neutral", "Quoted", "OpenLift") and k is not None:
            return "Neutral"
        return None
    if isinstance(t, SLift):
        k = s_normal_shape(stage_depth, t.inner)
        if k is not None and s_mentions(stage_depth, 0, t.inner):
            return "OpenLift"
        return None
    if isinstance(t, SDrop):
        k = s_normal_shape(stage_depth, t.inner)
        if k in ("Neutral", "Function"):
            return "Neutral"
        return None
    raise CheckFailure(f"unknown STerm: {t!r}")


def s_ready(t: STerm) -> bool:
    return s_closed(t) and s_normal_shape(0, t) is not None


def s_reduce_tree(t: STerm) -> list[tuple[str, STerm]]:
    """Full derivation-tree multiset of Sealed.reduce(Home, t, u)."""
    out: list[tuple[str, STerm]] = []
    if isinstance(t, SCall):
        if isinstance(t.fn, SAbs):
            out.append(("Beta", s_subst(t.fn.body, t.arg)))
        for rule, g in s_reduce_tree(t.fn):
            out.append((f"UnderHead({rule})", SCall(g, t.arg)))
        for rule, b in s_reduce_tree(t.arg):
            out.append((f"UnderArg({rule})", SCall(t.fn, b)))
    elif isinstance(t, SDrop):
        if isinstance(t.inner, SSeal):
            out.append(("RunName", t.inner.inner))
        if isinstance(t.inner, SLift):
            out.append(("RunLift", t.inner.inner))
        for rule, u in s_reduce_tree(t.inner):
            out.append((f"UnderDrop({rule})", SDrop(u)))
    elif isinstance(t, SLift):
        if s_ready(t.inner):
            out.append(("Name", SSeal(t.inner)))
        for rule, u in s_reduce_tree(t.inner):
            out.append((f"UnderLift({rule})", SLift(u)))
    elif isinstance(t, SAbs):
        for rule, c in s_reduce_tree(t.body):
            out.append((f"UnderAbs({rule})", SAbs(c)))
    return out


def s_reduce_candidates(t: STerm) -> list[tuple[str, STerm]]:
    """Relay theory:candidates multiplicity for Sealed.reduce(Home, t, u):
    distinct top-level rules keep separate occurrences, while recursive premise
    sub-queries deduplicate by output conclusion."""
    out: list[tuple[str, STerm]] = []
    if isinstance(t, SCall):
        if isinstance(t.fn, SAbs):
            out.append(("Beta", s_subst(t.fn.body, t.arg)))
        for g in dict.fromkeys(u for _r, u in s_reduce_candidates(t.fn)):
            out.append(("UnderHead", SCall(g, t.arg)))
        for b in dict.fromkeys(u for _r, u in s_reduce_candidates(t.arg)):
            out.append(("UnderArg", SCall(t.fn, b)))
    elif isinstance(t, SDrop):
        if isinstance(t.inner, SSeal):
            out.append(("RunName", t.inner.inner))
        if isinstance(t.inner, SLift):
            out.append(("RunLift", t.inner.inner))
        for u in dict.fromkeys(v for _r, v in s_reduce_candidates(t.inner)):
            out.append(("UnderDrop", SDrop(u)))
    elif isinstance(t, SLift):
        if s_ready(t.inner):
            out.append(("Name", SSeal(t.inner)))
        for u in dict.fromkeys(v for _r, v in s_reduce_candidates(t.inner)):
            out.append(("UnderLift", SLift(u)))
    elif isinstance(t, SAbs):
        for c in dict.fromkeys(v for _r, v in s_reduce_candidates(t.body)):
            out.append(("UnderAbs", SAbs(c)))
    return out


def s_step_set(t: STerm) -> list[STerm]:
    """Exact unique targets of Sealed.step(t, u) (PublicStep deduplicates premise u)."""
    if not s_closed(t):
        return []
    seen: list[STerm] = []
    for _rule, u in s_reduce_candidates(t):
        if s_closed(u) and u not in seen:
            seen.append(u)
    return seen


def s_label_to_sexp(label: tuple[str, ...]) -> Any:
    if len(label) == 1:
        return label[0]
    return (label[0], s_label_to_sexp(label[1:]))


def s_to_relay_sexp(t: STerm) -> Any:
    if isinstance(t, SVar):
        return ("idx", t.idx)
    if isinstance(t, SSym):
        return ("Sym", s_label_to_sexp(t.label))
    if isinstance(t, SAbs):
        return ("Abs", ("Lam", s_to_relay_sexp(t.body)))
    if isinstance(t, SCall):
        return ("Call", s_to_relay_sexp(t.fn), s_to_relay_sexp(t.arg))
    if isinstance(t, SSeal):
        return ("Seal", s_to_relay_sexp(t.inner))
    if isinstance(t, SLift):
        return ("Lift", s_to_relay_sexp(t.inner))
    if isinstance(t, SDrop):
        return ("Drop", s_to_relay_sexp(t.inner))
    raise CheckFailure(f"unknown STerm: {t!r}")


def s_to_relay_surface(t: STerm, depth: int = 0) -> str:
    if isinstance(t, SVar):
        lvl = depth - 1 - t.idx
        if lvl < 0:
            raise CheckFailure(f"open SVar({t.idx}) at depth {depth}")
        return f"x{lvl}"
    if isinstance(t, SSym):
        def render_lbl(lbl: tuple[str, ...]) -> str:
            if len(lbl) == 1:
                return lbl[0]
            return f"({lbl[0]} {render_lbl(lbl[1:])})"
        return f"(Sym {render_lbl(t.label)})"
    if isinstance(t, SAbs):
        v = f"x{depth}"
        return f"(Abs (fn {v} {s_to_relay_surface(t.body, depth + 1)}))"
    if isinstance(t, SCall):
        return f"(Call {s_to_relay_surface(t.fn, depth)} {s_to_relay_surface(t.arg, depth)})"
    if isinstance(t, SSeal):
        return f"(Seal {s_to_relay_surface(t.inner, depth)})"
    if isinstance(t, SLift):
        return f"(Lift {s_to_relay_surface(t.inner, depth)})"
    if isinstance(t, SDrop):
        return f"(Drop {s_to_relay_surface(t.inner, depth)})"
    raise CheckFailure(f"unknown STerm: {t!r}")


# ---------------------------------------------------------------------------
# Independent Python Truth Oracle 2: Dependent & ExplicitPaths (all 19 rules)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DVar:
    idx: int


@dataclass(frozen=True)
class DConst:
    name: str  # "zero", "Nat", "Bool", "True", "False"


@dataclass(frozen=True)
class DSucc:
    inner: "DTerm"


@dataclass(frozen=True)
class DLam:
    ty: "DTerm"
    body: "DTerm"


@dataclass(frozen=True)
class DBareLam:
    body: "DTerm"


@dataclass(frozen=True)
class DApp:
    fn: "DTerm"
    arg: "DTerm"


@dataclass(frozen=True)
class DPair:
    fst: "DTerm"
    snd: "DTerm"


@dataclass(frozen=True)
class DFst:
    inner: "DTerm"


@dataclass(frozen=True)
class DSnd:
    inner: "DTerm"


@dataclass(frozen=True)
class DAnn:
    ty: "DTerm"
    term: "DTerm"


@dataclass(frozen=True)
class DQuote:
    inner: "DTerm"


@dataclass(frozen=True)
class DUnquote:
    inner: "DTerm"


@dataclass(frozen=True)
class DCodeApp:
    fn: "DTerm"
    arg: "DTerm"


@dataclass(frozen=True)
class DId:
    ty: "DTerm"
    x: "DTerm"
    y: "DTerm"


@dataclass(frozen=True)
class DRefl:
    inner: "DTerm"


@dataclass(frozen=True)
class DJ:
    ty: "DTerm"
    x: "DTerm"
    motive: "DTerm"  # binds 2 vars (u, v)
    d: "DTerm"
    y: "DTerm"
    p: "DTerm"


@dataclass(frozen=True)
class DWrittenJ:
    """Displayed-motive J lowered to WrittenJ by theory:displayed-motive.
    Models standard typed displayed motives (DLam outer, DLam inner) without
    BareLambda inside Dependent profile."""
    ty: "DTerm"
    x: "DTerm"
    motive: "DLam"
    d: "DTerm"
    y: "DTerm"
    p: "DTerm"

    def __post_init__(self) -> None:
        if not isinstance(self.motive.body, DLam):
            raise CheckFailure(
                f"DWrittenJ requires a 2-level typed DLam motive, got {self.motive!r}"
            )


@dataclass(frozen=True)
class DIndG:
    motive: "DTerm"     # binds 1 var (x)
    zero_case: "DTerm"
    next_case: "DTerm"  # binds 2 vars (k = idx 1, r = idx 0)
    scrutinee: "DTerm"


DTerm = (
    DVar | DConst | DSucc | DLam | DBareLam | DApp | DPair | DFst | DSnd
    | DAnn | DQuote | DUnquote | DCodeApp | DId | DRefl | DJ | DWrittenJ | DIndG
)


def d_shift(t: DTerm, delta: int, cutoff: int = 0) -> DTerm:
    if isinstance(t, DVar):
        return DVar(t.idx + delta) if t.idx >= cutoff else t
    if isinstance(t, DConst):
        return t
    if isinstance(t, DSucc):
        return DSucc(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DLam):
        return DLam(d_shift(t.ty, delta, cutoff), d_shift(t.body, delta, cutoff + 1))
    if isinstance(t, DBareLam):
        return DBareLam(d_shift(t.body, delta, cutoff + 1))
    if isinstance(t, DApp):
        return DApp(d_shift(t.fn, delta, cutoff), d_shift(t.arg, delta, cutoff))
    if isinstance(t, DPair):
        return DPair(d_shift(t.fst, delta, cutoff), d_shift(t.snd, delta, cutoff))
    if isinstance(t, DFst):
        return DFst(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DSnd):
        return DSnd(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DAnn):
        return DAnn(d_shift(t.ty, delta, cutoff), d_shift(t.term, delta, cutoff))
    if isinstance(t, DQuote):
        return DQuote(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DUnquote):
        return DUnquote(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DCodeApp):
        return DCodeApp(d_shift(t.fn, delta, cutoff), d_shift(t.arg, delta, cutoff))
    if isinstance(t, DId):
        return DId(d_shift(t.ty, delta, cutoff), d_shift(t.x, delta, cutoff), d_shift(t.y, delta, cutoff))
    if isinstance(t, DRefl):
        return DRefl(d_shift(t.inner, delta, cutoff))
    if isinstance(t, DJ):
        return DJ(
            d_shift(t.ty, delta, cutoff),
            d_shift(t.x, delta, cutoff),
            d_shift(t.motive, delta, cutoff + 2),
            d_shift(t.d, delta, cutoff),
            d_shift(t.y, delta, cutoff),
            d_shift(t.p, delta, cutoff),
        )
    if isinstance(t, DWrittenJ):
        sm = d_shift(t.motive, delta, cutoff)
        check(isinstance(sm, DLam), "shifted WrittenJ motive remains DLam")
        return DWrittenJ(
            d_shift(t.ty, delta, cutoff),
            d_shift(t.x, delta, cutoff),
            sm,
            d_shift(t.d, delta, cutoff),
            d_shift(t.y, delta, cutoff),
            d_shift(t.p, delta, cutoff),
        )
    if isinstance(t, DIndG):
        return DIndG(
            d_shift(t.motive, delta, cutoff + 1),
            d_shift(t.zero_case, delta, cutoff),
            d_shift(t.next_case, delta, cutoff + 2),
            d_shift(t.scrutinee, delta, cutoff),
        )
    raise CheckFailure(f"unknown DTerm: {t!r}")


def d_subst(body: DTerm, arg: DTerm, depth: int = 0) -> DTerm:
    if isinstance(body, DVar):
        if body.idx == depth:
            return d_shift(arg, depth, 0)
        if body.idx > depth:
            return DVar(body.idx - 1)
        return body
    if isinstance(body, DConst):
        return body
    if isinstance(body, DSucc):
        return DSucc(d_subst(body.inner, arg, depth))
    if isinstance(body, DLam):
        return DLam(d_subst(body.ty, arg, depth), d_subst(body.body, arg, depth + 1))
    if isinstance(body, DBareLam):
        return DBareLam(d_subst(body.body, arg, depth + 1))
    if isinstance(body, DApp):
        return DApp(d_subst(body.fn, arg, depth), d_subst(body.arg, arg, depth))
    if isinstance(body, DPair):
        return DPair(d_subst(body.fst, arg, depth), d_subst(body.snd, arg, depth))
    if isinstance(body, DFst):
        return DFst(d_subst(body.inner, arg, depth))
    if isinstance(body, DSnd):
        return DSnd(d_subst(body.inner, arg, depth))
    if isinstance(body, DAnn):
        return DAnn(d_subst(body.ty, arg, depth), d_subst(body.term, arg, depth))
    if isinstance(body, DQuote):
        return DQuote(d_subst(body.inner, arg, depth))
    if isinstance(body, DUnquote):
        return DUnquote(d_subst(body.inner, arg, depth))
    if isinstance(body, DCodeApp):
        return DCodeApp(d_subst(body.fn, arg, depth), d_subst(body.arg, arg, depth))
    if isinstance(body, DId):
        return DId(d_subst(body.ty, arg, depth), d_subst(body.x, arg, depth), d_subst(body.y, arg, depth))
    if isinstance(body, DRefl):
        return DRefl(d_subst(body.inner, arg, depth))
    if isinstance(body, DJ):
        return DJ(
            d_subst(body.ty, arg, depth),
            d_subst(body.x, arg, depth),
            d_subst(body.motive, arg, depth + 2),
            d_subst(body.d, arg, depth),
            d_subst(body.y, arg, depth),
            d_subst(body.p, arg, depth),
        )
    if isinstance(body, DWrittenJ):
        sm = d_subst(body.motive, arg, depth)
        check(isinstance(sm, DLam), "substituted WrittenJ motive remains DLam")
        return DWrittenJ(
            d_subst(body.ty, arg, depth),
            d_subst(body.x, arg, depth),
            sm,
            d_subst(body.d, arg, depth),
            d_subst(body.y, arg, depth),
            d_subst(body.p, arg, depth),
        )
    if isinstance(body, DIndG):
        return DIndG(
            d_subst(body.motive, arg, depth + 1),
            d_subst(body.zero_case, arg, depth),
            d_subst(body.next_case, arg, depth + 2),
            d_subst(body.scrutinee, arg, depth),
        )
    raise CheckFailure(f"unknown DTerm: {body!r}")


def d_subst2(body: DTerm, outer_arg: DTerm, inner_arg: DTerm) -> DTerm:
    """Simultaneously substitute outer binder (idx 1 := outer_arg) and inner
    binder (idx 0 := inner_arg) in a 2-binder body."""
    after_inner = d_subst(body, d_shift(inner_arg, 1, 0), 0)
    return d_subst(after_inner, outer_arg, 0)


def d_has_bare(t: DTerm) -> bool:
    """In lib/relay_theory.metta, BareLambda is only lowered at Term sort under
    the ExplicitPaths profile; under Dependent, a 1-arg fn lowers as a raw Arrow
    binder and is ill-sorted at Term positions."""
    if isinstance(t, DBareLam):
        return True
    if isinstance(t, (DVar, DConst)):
        return False
    if isinstance(t, (DSucc, DFst, DSnd, DQuote, DUnquote, DRefl)):
        return d_has_bare(t.inner)
    if isinstance(t, DLam):
        return d_has_bare(t.ty) or d_has_bare(t.body)
    if isinstance(t, (DApp, DCodeApp)):
        return d_has_bare(t.fn) or d_has_bare(t.arg)
    if isinstance(t, DPair):
        return d_has_bare(t.fst) or d_has_bare(t.snd)
    if isinstance(t, DAnn):
        return d_has_bare(t.ty) or d_has_bare(t.term)
    if isinstance(t, DId):
        return d_has_bare(t.ty) or d_has_bare(t.x) or d_has_bare(t.y)
    if isinstance(t, (DJ, DWrittenJ)):
        return any(d_has_bare(x) for x in (t.ty, t.x, t.motive, t.d, t.y, t.p))
    if isinstance(t, DIndG):
        return any(d_has_bare(x) for x in (t.motive, t.zero_case, t.next_case, t.scrutinee))
    raise CheckFailure(f"unknown DTerm: {t!r}")


def d_contract_tree(t: DTerm, explicit_paths: bool) -> list[tuple[str, DTerm]]:
    """Full derivation-tree multiset across all 16 Dependent + 3 ExplicitPaths
    contract rules."""
    if (not explicit_paths) and d_has_bare(t):
        return []
    out: list[tuple[str, DTerm]] = []
    if isinstance(t, DApp):
        if isinstance(t.fn, DLam):
            out.append(("Beta", d_subst(t.fn.body, t.arg)))
        if explicit_paths and isinstance(t.fn, DBareLam):
            out.append(("OpenBare", d_subst(t.fn.body, t.arg)))
        for rule, g in d_contract_tree(t.fn, explicit_paths):
            out.append((f"ComputeOperator({rule})", DApp(g, t.arg)))
        if explicit_paths:
            for rule, u in d_contract_tree(t.arg, explicit_paths):
                out.append((f"ComputeOperand({rule})", DApp(t.fn, u)))
    elif isinstance(t, DFst):
        if isinstance(t.inner, DPair):
            out.append(("ProjectLeft", t.inner.fst))
        for rule, u in d_contract_tree(t.inner, explicit_paths):
            out.append((f"ComputeFirst({rule})", DFst(u)))
    elif isinstance(t, DSnd):
        if isinstance(t.inner, DPair):
            out.append(("ProjectRight", t.inner.snd))
        for rule, u in d_contract_tree(t.inner, explicit_paths):
            out.append((f"ComputeSecond({rule})", DSnd(u)))
    elif isinstance(t, DAnn):
        out.append(("ForgetAnnotation", t.term))
    elif isinstance(t, DUnquote):
        if isinstance(t.inner, DQuote):
            out.append(("Splice", t.inner.inner))
        if isinstance(t.inner, DCodeApp):
            out.append(("RunApp", DApp(DUnquote(t.inner.fn), DUnquote(t.inner.arg))))
    elif isinstance(t, DJ):
        if isinstance(t.p, DRefl):
            out.append(("Iota", t.d))
        for rule, q in d_contract_tree(t.p, explicit_paths):
            out.append((f"InspectPath({rule})", DJ(t.ty, t.x, t.motive, t.d, t.y, q)))
    elif isinstance(t, DWrittenJ):
        if isinstance(t.p, DRefl):
            out.append(("WrittenReflexive", t.d))
        for rule, q in d_contract_tree(t.p, explicit_paths):
            out.append((f"WrittenPath({rule})", DWrittenJ(t.ty, t.x, t.motive, t.d, t.y, q)))
    elif isinstance(t, DIndG):
        if t.scrutinee == DConst("zero"):
            out.append(("NatZero", t.zero_case))
        if isinstance(t.scrutinee, DSucc):
            pred = t.scrutinee.inner
            rec = DIndG(t.motive, t.zero_case, t.next_case, pred)
            out.append(("NatNext", d_subst2(t.next_case, pred, rec)))
        for rule, r in d_contract_tree(t.scrutinee, explicit_paths):
            out.append((f"InspectNumber({rule})", DIndG(t.motive, t.zero_case, t.next_case, r)))
    elif isinstance(t, DSucc):
        if explicit_paths:
            for rule, u in d_contract_tree(t.inner, explicit_paths):
                out.append((f"ComputeNumeral({rule})", DSucc(u)))
    return out


def d_contract_candidates(t: DTerm, explicit_paths: bool) -> list[tuple[str, DTerm]]:
    """Relay theory:candidates multiplicity for Dependent/ExplicitPaths contract:
    distinct top-level rules keep separate occurrences, while recursive premise
    sub-queries deduplicate by output conclusion."""
    if (not explicit_paths) and d_has_bare(t):
        return []
    out: list[tuple[str, DTerm]] = []
    if isinstance(t, DApp):
        if isinstance(t.fn, DLam):
            out.append(("Beta", d_subst(t.fn.body, t.arg)))
        if explicit_paths and isinstance(t.fn, DBareLam):
            out.append(("OpenBare", d_subst(t.fn.body, t.arg)))
        for g in dict.fromkeys(u for _r, u in d_contract_candidates(t.fn, explicit_paths)):
            out.append(("ComputeOperator", DApp(g, t.arg)))
        if explicit_paths:
            for u in dict.fromkeys(v for _r, v in d_contract_candidates(t.arg, explicit_paths)):
                out.append(("ComputeOperand", DApp(t.fn, u)))
    elif isinstance(t, DFst):
        if isinstance(t.inner, DPair):
            out.append(("ProjectLeft", t.inner.fst))
        for u in dict.fromkeys(v for _r, v in d_contract_candidates(t.inner, explicit_paths)):
            out.append(("ComputeFirst", DFst(u)))
    elif isinstance(t, DSnd):
        if isinstance(t.inner, DPair):
            out.append(("ProjectRight", t.inner.snd))
        for u in dict.fromkeys(v for _r, v in d_contract_candidates(t.inner, explicit_paths)):
            out.append(("ComputeSecond", DSnd(u)))
    elif isinstance(t, DAnn):
        out.append(("ForgetAnnotation", t.term))
    elif isinstance(t, DUnquote):
        if isinstance(t.inner, DQuote):
            out.append(("Splice", t.inner.inner))
        if isinstance(t.inner, DCodeApp):
            out.append(("RunApp", DApp(DUnquote(t.inner.fn), DUnquote(t.inner.arg))))
    elif isinstance(t, DJ):
        if isinstance(t.p, DRefl):
            out.append(("Iota", t.d))
        for q in dict.fromkeys(v for _r, v in d_contract_candidates(t.p, explicit_paths)):
            out.append(("InspectPath", DJ(t.ty, t.x, t.motive, t.d, t.y, q)))
    elif isinstance(t, DWrittenJ):
        if isinstance(t.p, DRefl):
            out.append(("WrittenReflexive", t.d))
        for q in dict.fromkeys(v for _r, v in d_contract_candidates(t.p, explicit_paths)):
            out.append(("WrittenPath", DWrittenJ(t.ty, t.x, t.motive, t.d, t.y, q)))
    elif isinstance(t, DIndG):
        if t.scrutinee == DConst("zero"):
            out.append(("NatZero", t.zero_case))
        if isinstance(t.scrutinee, DSucc):
            pred = t.scrutinee.inner
            rec = DIndG(t.motive, t.zero_case, t.next_case, pred)
            out.append(("NatNext", d_subst2(t.next_case, pred, rec)))
        for r in dict.fromkeys(v for _r, v in d_contract_candidates(t.scrutinee, explicit_paths)):
            out.append(("InspectNumber", DIndG(t.motive, t.zero_case, t.next_case, r)))
    elif isinstance(t, DSucc):
        if explicit_paths:
            for u in dict.fromkeys(v for _r, v in d_contract_candidates(t.inner, explicit_paths)):
                out.append(("ComputeNumeral", DSucc(u)))
    return out


def d_to_relay_sexp(t: DTerm) -> Any:
    if isinstance(t, DVar):
        return ("idx", t.idx)
    if isinstance(t, DConst):
        if t.name == "True":
            return True
        if t.name == "False":
            return False
        return t.name
    if isinstance(t, DSucc):
        return ("succ", d_to_relay_sexp(t.inner))
    if isinstance(t, DLam):
        return ("Lam", d_to_relay_sexp(t.ty), d_to_relay_sexp(t.body))
    if isinstance(t, DBareLam):
        return ("Lam", d_to_relay_sexp(t.body))
    if isinstance(t, DApp):
        return ("App", d_to_relay_sexp(t.fn), d_to_relay_sexp(t.arg))
    if isinstance(t, DPair):
        return ("Pair", d_to_relay_sexp(t.fst), d_to_relay_sexp(t.snd))
    if isinstance(t, DFst):
        return ("Fst", d_to_relay_sexp(t.inner))
    if isinstance(t, DSnd):
        return ("Snd", d_to_relay_sexp(t.inner))
    if isinstance(t, DAnn):
        return ("Ann", d_to_relay_sexp(t.ty), d_to_relay_sexp(t.term))
    if isinstance(t, DQuote):
        return ("quote", d_to_relay_sexp(t.inner))
    if isinstance(t, DUnquote):
        return ("Unquote", d_to_relay_sexp(t.inner))
    if isinstance(t, DCodeApp):
        return ("CodeApp", d_to_relay_sexp(t.fn), d_to_relay_sexp(t.arg))
    if isinstance(t, DId):
        return ("Id", d_to_relay_sexp(t.ty), d_to_relay_sexp(t.x), d_to_relay_sexp(t.y))
    if isinstance(t, DRefl):
        return ("Refl", d_to_relay_sexp(t.inner))
    if isinstance(t, DJ):
        return (
            "J",
            d_to_relay_sexp(t.ty),
            d_to_relay_sexp(t.x),
            ("Lam", ("Lam", d_to_relay_sexp(t.motive))),
            d_to_relay_sexp(t.d),
            d_to_relay_sexp(t.y),
            d_to_relay_sexp(t.p),
        )
    if isinstance(t, DWrittenJ):
        return (
            "J",
            d_to_relay_sexp(t.ty),
            d_to_relay_sexp(t.x),
            d_to_relay_sexp(t.motive),
            d_to_relay_sexp(t.d),
            d_to_relay_sexp(t.y),
            d_to_relay_sexp(t.p),
        )
    if isinstance(t, DIndG):
        return (
            "IndG",
            "Nat",
            ("Params",),
            ("Lam", d_to_relay_sexp(t.motive)),
            (
                "Cases",
                ("Case", "zero", d_to_relay_sexp(t.zero_case)),
                ("Case", "succ", ("Lam", ("Lam", d_to_relay_sexp(t.next_case)))),
            ),
            ("Indices",),
            d_to_relay_sexp(t.scrutinee),
        )
    raise CheckFailure(f"unknown DTerm: {t!r}")


def d_to_relay_surface(t: DTerm, depth: int = 0) -> str:
    if isinstance(t, DVar):
        lvl = depth - 1 - t.idx
        if lvl < 0:
            raise CheckFailure(f"open DVar({t.idx}) at depth {depth}")
        return f"x{lvl}"
    if isinstance(t, DConst):
        return t.name
    if isinstance(t, DSucc):
        return f"(succ {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DLam):
        v = f"x{depth}"
        return f"(fn {v} {d_to_relay_surface(t.ty, depth)} {d_to_relay_surface(t.body, depth + 1)})"
    if isinstance(t, DBareLam):
        v = f"x{depth}"
        return f"(fn {v} {d_to_relay_surface(t.body, depth + 1)})"
    if isinstance(t, DApp):
        return f"(App {d_to_relay_surface(t.fn, depth)} {d_to_relay_surface(t.arg, depth)})"
    if isinstance(t, DPair):
        return f"(Pair {d_to_relay_surface(t.fst, depth)} {d_to_relay_surface(t.snd, depth)})"
    if isinstance(t, DFst):
        return f"(Fst {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DSnd):
        return f"(Snd {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DAnn):
        return f"(Ann {d_to_relay_surface(t.ty, depth)} {d_to_relay_surface(t.term, depth)})"
    if isinstance(t, DQuote):
        return f"(quote {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DUnquote):
        return f"(Unquote {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DCodeApp):
        return f"(CodeApp {d_to_relay_surface(t.fn, depth)} {d_to_relay_surface(t.arg, depth)})"
    if isinstance(t, DId):
        return f"(Id {d_to_relay_surface(t.ty, depth)} {d_to_relay_surface(t.x, depth)} {d_to_relay_surface(t.y, depth)})"
    if isinstance(t, DRefl):
        return f"(Refl {d_to_relay_surface(t.inner, depth)})"
    if isinstance(t, DJ):
        u = f"x{depth}"
        v = f"x{depth + 1}"
        motive = f"(fn {u} (fn {v} {d_to_relay_surface(t.motive, depth + 2)}))"
        return (
            f"(J {d_to_relay_surface(t.ty, depth)} {d_to_relay_surface(t.x, depth)} "
            f"{motive} {d_to_relay_surface(t.d, depth)} "
            f"{d_to_relay_surface(t.y, depth)} {d_to_relay_surface(t.p, depth)})"
        )
    if isinstance(t, DWrittenJ):
        return (
            f"(J {d_to_relay_surface(t.ty, depth)} {d_to_relay_surface(t.x, depth)} "
            f"{d_to_relay_surface(t.motive, depth)} {d_to_relay_surface(t.d, depth)} "
            f"{d_to_relay_surface(t.y, depth)} {d_to_relay_surface(t.p, depth)})"
        )
    if isinstance(t, DIndG):
        mx = f"x{depth}"
        nk = f"x{depth}"
        nr = f"x{depth + 1}"
        return (
            f"(IndG Nat Params (fn {mx} {d_to_relay_surface(t.motive, depth + 1)}) "
            f"(Cases (Case zero {d_to_relay_surface(t.zero_case, depth)}) "
            f"(Case succ (fn {nk} (fn {nr} {d_to_relay_surface(t.next_case, depth + 2)})))) "
            f"Indices {d_to_relay_surface(t.scrutinee, depth)})"
        )
    raise CheckFailure(f"unknown DTerm: {t!r}")


# ---------------------------------------------------------------------------
# Independent OSLF Modality & Galois Adjunction Oracle
# ---------------------------------------------------------------------------

def oracle_dia(edges: Iterable[tuple[Any, Any]], phi: set[Any], p: Any) -> bool:
    return any(q in phi for s, q in edges if s == p)


def oracle_box_adj(edges: Iterable[tuple[Any, Any]], psi: set[Any], q: Any) -> bool:
    return all(p in psi for p, d in edges if d == q)


def oracle_box_fwd(edges: Iterable[tuple[Any, Any]], phi: set[Any], p: Any) -> bool:
    return all(q in phi for s, q in edges if s == p)


def oracle_dia_past(edges: Iterable[tuple[Any, Any]], phi: set[Any], q: Any) -> bool:
    return any(p in phi for p, d in edges if d == q)


def verify_exhaustive_adjunctions(
    label: str,
    univ: list[Any],
    edges: list[tuple[Any, Any]],
    expect_wrong_direction_failure: bool = True,
) -> tuple[int, int, int]:
    """Exhaustively test all 2^|U| x 2^|U| predicate pairs (phi, psi)."""
    n = len(univ)
    idx = {u: i for i, u in enumerate(univ)}
    for s, d in edges:
        check(s in idx and d in idx, f"{label}: edge {(s, d)!r} escapes universe")
    out_mask = [0] * n
    in_mask = [0] * n
    for s, d in edges:
        out_mask[idx[s]] |= 1 << idx[d]
        in_mask[idx[d]] |= 1 << idx[s]

    all_masks = 1 << n
    dia_m = [0] * all_masks
    box_adj_m = [0] * all_masks
    box_fwd_m = [0] * all_masks
    dia_past_m = [0] * all_masks
    for m in range(all_masks):
        dm = bam = bfm = dpm = 0
        for i in range(n):
            if out_mask[i] & m:
                dm |= 1 << i
            if (in_mask[i] & m) == in_mask[i]:
                bam |= 1 << i
            if (out_mask[i] & m) == out_mask[i]:
                bfm |= 1 << i
            if in_mask[i] & m:
                dpm |= 1 << i
        dia_m[m] = dm
        box_adj_m[m] = bam
        box_fwd_m[m] = bfm
        dia_past_m[m] = dpm

    galois_true = galois_false = wrong_dir_breaks = 0
    for phi in range(all_masks):
        d_phi = dia_m[phi]
        dp_phi = dia_past_m[phi]
        for psi in range(all_masks):
            lhs_oslf = (d_phi & ~psi) == 0
            rhs_oslf = (phi & ~box_adj_m[psi]) == 0
            check(lhs_oslf == rhs_oslf, f"{label}: OSLF Galois dia -| box_adj failed at phi={phi}, psi={psi}")
            if lhs_oslf:
                galois_true += 1
            else:
                galois_false += 1
            lhs_dual = (dp_phi & ~psi) == 0
            rhs_dual = (phi & ~box_fwd_m[psi]) == 0
            check(lhs_dual == rhs_dual, f"{label}: Forward dual dia_past -| box_fwd failed at phi={phi}, psi={psi}")
            rhs_wrong = (phi & ~box_fwd_m[psi]) == 0
            if lhs_oslf != rhs_wrong:
                wrong_dir_breaks += 1

    check(galois_true > 0 and galois_false > 0, f"{label}: degenerate adjunction check")
    if expect_wrong_direction_failure:
        check(wrong_dir_breaks > 0, f"{label}: expected dia -| box_fwd to fail on some pair")
    return galois_true, galois_false, wrong_dir_breaks


# ---------------------------------------------------------------------------
# Section 1: Verify standalone examples/relay/observations/modal_steps.metta
# ---------------------------------------------------------------------------

def verify_example_file() -> None:
    rows = run_relay_file(EXAMPLE, expected_unit_lines=2)
    check_eq(len(rows), 6, "modal_steps.metta should emit exactly 6 section summaries")

    s_sym = SSym(("Start",))
    s_lift = SLift(s_sym)
    s_seal = SSeal(s_sym)
    s_dseal = SDrop(s_seal)
    s_branch = SDrop(s_lift)
    s_call_lift = SCall(SAbs(SLift(SVar(0))), s_sym)
    s_sredex = SSeal(SCall(SAbs(SVar(0)), s_sym))
    s_cap = SCall(SAbs(SSeal(SVar(0))), s_sym)
    s_dup = SDrop(SLift(SDrop(SLift(s_sym))))

    # 1. SealedSection (every value computed from Python oracle)
    sec1 = tagged_dict(rows[0], "SealedSection")
    oracle_branch = s_step_set(s_branch)
    oracle_branch_sexps = [s_to_relay_sexp(u) for u in oracle_branch]
    check_eq(sec1["BranchCount"], (len(oracle_branch),), "Sealed branch count")
    check_eq(sorted(sec1["BranchTargets"][0], key=repr), sorted(oracle_branch_sexps, key=repr), "Sealed branch targets")
    check_eq(sec1["BranchDiaSym"], (("Decided", any(u == s_sym for u in oracle_branch)),), "Sealed branch dia(sym)")
    check_eq(sec1["BranchBoxFwdSym"], (("Decided", all(u == s_sym for u in oracle_branch)),), "Sealed branch box_fwd(sym)")
    check_eq(sec1["BranchDiaDropSeal"], (("Decided", any(u == s_dseal for u in oracle_branch)),), "Sealed branch dia(drop-seal)")
    check_eq(sec1["BranchBoxFwdBoth"], (("Decided", all(u in (s_sym, s_dseal) for u in oracle_branch)),), "Sealed branch box_fwd(both)")

    for key, term in (("EmptySym", s_sym), ("EmptySealedRedex", s_sredex), ("ScopeBlockedCapture", s_cap)):
        st = s_step_set(term)
        check_eq(st, [], f"oracle: {key} has empty step frontier")
        check_eq(
            sec1[key],
            (len(st), ("Decided", any(True for _ in st)), ("Decided", all(False for _ in st))),
            f"Sealed {key}",
        )

    red_dup_cands = [u for _r, u in s_reduce_candidates(s_dup)]
    red_dup_uniq = list(dict.fromkeys(red_dup_cands))
    step_dup_set = s_step_set(s_dup)
    check_eq(len(red_dup_cands), 3, "oracle: Sealed reduce candidates = 3 on s_dup")
    check_eq(len(red_dup_uniq), 2, "oracle: Sealed reduce unique = 2 on s_dup")
    check_eq(sum(1 for u in red_dup_cands if u == s_branch), 2, "oracle: 2 derivations to s_branch")
    check_eq(len(step_dup_set), 2, "oracle: Sealed step = 2 on s_dup")
    check_eq(sec1["ReduceDupRawCount"], (len(red_dup_cands),), "Sealed ReduceDupRawCount")
    check_eq(sec1["ReduceDupUniqueCount"], (len(red_dup_uniq),), "Sealed ReduceDupUniqueCount")
    check_eq(sec1["ReduceSameTargetCount"], (sum(1 for u in red_dup_cands if u == s_branch),), "Sealed ReduceSameTargetCount")
    check_eq(sec1["ReduceDupDistinctArticles"], (True,), "Sealed ReduceDupDistinctArticles")
    check_eq(sec1["StepDupCount"], (len(step_dup_set),), "Sealed StepDupCount")
    check_eq(sec1["DupModalInvariant"], (True, True, True, True, True, True), "Sealed DupModalInvariant")

    # 2. RevisionComparison (every value computed directly from Python oracle)
    d_zero = DConst("zero")
    d_one = DSucc(d_zero)
    d_nat = DConst("Nat")
    d_branch = DApp(DLam(d_nat, d_zero), DFst(DPair(d_one, d_zero)))
    d_app_one = DApp(DLam(d_nat, d_zero), d_one)
    d_succ = DSucc(DAnn(d_nat, d_zero))
    d_bare = DApp(DBareLam(DVar(0)), d_zero)
    d_dup = DApp(DLam(d_nat, DVar(0)), DApp(DLam(d_nat, DVar(0)), d_zero))
    d_dup_dst = DApp(DLam(d_nat, DVar(0)), d_zero)

    dep_b = [u for _r, u in d_contract_candidates(d_branch, False)]
    exp_b = [u for _r, u in d_contract_candidates(d_branch, True)]
    dep_s = [u for _r, u in d_contract_candidates(d_succ, False)]
    exp_s = [u for _r, u in d_contract_candidates(d_succ, True)]
    dep_r = [u for _r, u in d_contract_candidates(d_bare, False)]
    exp_r = [u for _r, u in d_contract_candidates(d_bare, True)]
    dep_d = [u for _r, u in d_contract_candidates(d_dup, False)]
    exp_d = [u for _r, u in d_contract_candidates(d_dup, True)]

    # Non-vacuity checks confirming genuine separation between Dependent and ExplicitPaths.
    check(all(u == d_zero for u in dep_b) and not all(u == d_zero for u in exp_b), "box_fwd(zero) flips Dep->Exp")
    check(not any(u == d_one for u in dep_s) and any(u == d_one for u in exp_s), "dia(one) flips Dep->Exp")
    check(not any(u == d_zero for u in dep_r) and any(u == d_zero for u in exp_r), "bare dia(zero) flips Dep->Exp")
    check(len(dep_d) == 1 and len(exp_d) == 2 and len(set(exp_d)) == 1, "dup count 1 vs 2 with 1 unique target")

    sec2 = tagged_dict(rows[1], "RevisionComparison")
    check_eq(
        sec2["BranchOnSameTerm"],
        (
            (
                "Dep",
                len(dep_b),
                ("Decided", any(u == d_zero for u in dep_b)),
                ("Decided", all(u == d_zero for u in dep_b)),
                ("Decided", any(isinstance(u, DApp) for u in dep_b)),
            ),
            (
                "Exp",
                len(exp_b),
                ("Decided", any(u == d_zero for u in exp_b)),
                ("Decided", all(u == d_zero for u in exp_b)),
                ("Decided", any(isinstance(u, DApp) for u in exp_b)),
            ),
        ),
        "RevisionComparison BranchOnSameTerm",
    )
    check_eq(
        sec2["SuccAnnotation"],
        (
            ("Dep", ("Decided", any(u == d_one for u in dep_s)), ("Decided", all(False for _ in dep_s))),
            ("Exp", ("Decided", any(u == d_one for u in exp_s)), ("Decided", all(False for _ in exp_s))),
        ),
        "RevisionComparison SuccAnnotation",
    )
    check_eq(
        sec2["BareLambda"],
        (
            ("Dep", ("Decided", any(u == d_zero for u in dep_r)), ("Decided", all(False for _ in dep_r))),
            (
                "Exp",
                ("Decided", any(u == d_zero for u in exp_r)),
                ("Decided", all(u == d_zero for u in exp_r)),
                ("Decided", all(False for _ in exp_r)),
            ),
        ),
        "RevisionComparison BareLambda",
    )
    dup_dict = tagged_dict(("DuplicateDerivations",) + sec2["DuplicateDerivations"], "DuplicateDerivations")
    exp_d_uniq = list(dict.fromkeys(exp_d))
    check_eq(dup_dict["DepCount"], (len(dep_d),), "Dep dup count")
    check_eq(dup_dict["ExpRawCount"], (len(exp_d),), "Exp dup raw count")
    check_eq(dup_dict["ExpSameTargetCount"], (sum(1 for u in exp_d if u == d_dup_dst),), "Exp dup same-target count")
    check_eq(dup_dict["ExpUniqueCount"], (len(exp_d_uniq),), "Exp dup unique count")
    check_eq(dup_dict["ExpDistinctArticles"], (True,), "Exp dup distinct articles")
    check_eq(
        dup_dict["ModalInvariance"],
        (
            ("Decided", any(u == d_dup_dst for u in dep_d)),
            ("Decided", all(u == d_dup_dst for u in dep_d)),
            ("Decided", any(u == d_dup_dst for u in exp_d)),
            ("Decided", all(u == d_dup_dst for u in exp_d)),
            any(u == d_dup_dst for u in exp_d) == any(u == d_dup_dst for u in exp_d_uniq),
            all(u == d_dup_dst for u in exp_d) == all(u == d_dup_dst for u in exp_d_uniq),
        ),
        "Exp dup modal invariance",
    )

    # 3. AdjunctionSection (every value computed from Python oracle)
    u_sealed_terms = [s_branch, s_dseal, s_sym, s_call_lift, s_lift, s_seal, s_sredex]
    e_sealed = [(p, q) for p in u_sealed_terms for q in s_step_set(p)]
    u_dep_terms = [d_branch, d_app_one, d_zero, d_succ, d_one]
    e_dep = [(p, q) for p in u_dep_terms for _r, q in d_contract_candidates(p, False)]
    e_exp = [(p, q) for p in u_dep_terms for _r, q in d_contract_candidates(p, True)]

    def oracle_adj(
        univ: list[Any],
        edges: list[tuple[Any, Any]],
        left_fn: Callable,
        right_fn: Callable,
        phi: set[Any],
        psi: set[Any],
    ) -> tuple[Any, ...]:
        lhs = all((not left_fn(edges, phi, p)) or (p in psi) for p in univ)
        rhs = all((q not in phi) or right_fn(edges, psi, q) for q in univ)
        return ("AdjCheck", lhs, rhs, lhs == rhs)

    sec3 = tagged_dict(rows[2], "AdjunctionSection")
    check_eq(
        sec3["SpansClosed"],
        (
            all(p in u_sealed_terms and q in u_sealed_terms for p, q in e_sealed),
            all(p in u_dep_terms and q in u_dep_terms for p, q in e_dep),
            all(p in u_dep_terms and q in u_dep_terms for p, q in e_exp),
        ),
        "All three finite spans closed",
    )
    check_eq(sec3["SealedOSLFGaloisTrue"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia, oracle_box_adj, {s_dseal}, {s_branch}),), "Sealed OSLF Galois True")
    check_eq(sec3["SealedOSLFGaloisTrue"][0], ("AdjCheck", True, True, True), "Sealed OSLF Galois True is True==True")
    check_eq(sec3["SealedOSLFGaloisFalse"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia, oracle_box_adj, {s_sym}, {s_branch}),), "Sealed OSLF Galois False")
    check_eq(sec3["SealedOSLFGaloisFalse"][0], ("AdjCheck", False, False, True), "Sealed OSLF Galois False is False==False")
    check_eq(sec3["SealedOSLFGaloisPre"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia, oracle_box_adj, {s_sym}, {s_branch, s_dseal}),), "Sealed OSLF Galois Pre")
    check_eq(sec3["SealedForwardDualTrue"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia_past, oracle_box_fwd, {s_branch}, {s_sym, s_dseal}),), "Sealed ForwardDual True")
    check_eq(sec3["SealedForwardDualFalse"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia_past, oracle_box_fwd, {s_dseal}, {s_branch}),), "Sealed ForwardDual False")
    check_eq(sec3["SealedWrongDirection"], (oracle_adj(u_sealed_terms, e_sealed, oracle_dia, oracle_box_fwd, {s_dseal}, {s_branch}),), "Sealed WrongDirection refuted")
    check_eq(sec3["SealedWrongDirection"][0], ("AdjCheck", True, False, False), "Sealed WrongDirection is True != False")
    check_eq(
        sec3["SealedBoxDisagreementAtSameState"],
        (
            ("BoxAdj", ("Decided", oracle_box_adj(e_sealed, {s_branch}, s_dseal))),
            ("BoxFwd", ("Decided", oracle_box_fwd(e_sealed, {s_branch}, s_dseal))),
        ),
        "Sealed BoxAdj != BoxFwd at same state",
    )
    check_eq(
        sec3["SealedRootVacuousBox"],
        (
            ("BoxAdjBot", ("Decided", oracle_box_adj(e_sealed, set(), s_branch))),
            ("DiaPastTop", ("Decided", oracle_dia_past(e_sealed, set(u_sealed_terms), s_branch))),
        ),
        "Sealed root vacuous box",
    )
    check_eq(
        sec3["RevisionAdjointBoxShiftAtOne"],
        (
            ("DepBoxAdjBot", ("Decided", oracle_box_adj(e_dep, set(), d_one))),
            ("ExpBoxAdjBot", ("Decided", oracle_box_adj(e_exp, set(), d_one))),
            ("DepDiaPastTop", ("Decided", oracle_dia_past(e_dep, set(u_dep_terms), d_app_one))),
            ("ExpDiaPastTop", ("Decided", oracle_dia_past(e_exp, set(u_dep_terms), d_app_one))),
        ),
        "Revision shift flips adjoint Box and DiaPast",
    )
    check_eq(sec3["DepOSLFGalois"], (oracle_adj(u_dep_terms, e_dep, oracle_dia, oracle_box_adj, {d_app_one}, {d_branch}),), "Dep OSLF Galois")
    check_eq(sec3["ExpOSLFGalois"], (oracle_adj(u_dep_terms, e_exp, oracle_dia, oracle_box_adj, {d_app_one}, {d_branch}),), "Exp OSLF Galois")
    check_eq(sec3["ExpForwardDualTrue"], (oracle_adj(u_dep_terms, e_exp, oracle_dia_past, oracle_box_fwd, {d_branch}, {d_zero, d_app_one}),), "Exp ForwardDual True")
    check_eq(sec3["ExpForwardDualFalse"], (oracle_adj(u_dep_terms, e_exp, oracle_dia_past, oracle_box_fwd, {d_app_one}, {d_branch}),), "Exp ForwardDual False")
    check_eq(sec3["ExpWrongDirection"], (oracle_adj(u_dep_terms, e_exp, oracle_dia, oracle_box_fwd, {d_app_one}, {d_branch}),), "Exp WrongDirection refuted")
    check_eq(sec3["ExpWrongDirection"][0], ("AdjCheck", True, False, False), "Exp WrongDirection is True != False")

    # 4. GrantsSection
    sec4 = tagged_dict(rows[3], "GrantsSection")
    check_eq(sec4["ForgedGrantRefused"], (("Rejected", "article"),), "Forged grant refused")
    check_eq(sec4["PendingGrantRefused"], (("Pending", "replay"),), "Pending-replay grant refused")
    check_eq(
        sec4["BeforeRevoke"],
        (("GrantedModal", 2, 2, True, False), ("GrantedModal", 2, 2, True, False)),
        "Grants before revoke",
    )
    check_eq(
        sec4["ForkIsolated"],
        (("Committed", (("At", ("Sym", "Start")),)), (("At", ("Drop", ("Lift", ("Sym", "Start")))),)),
        "Fork isolation",
    )
    check_eq(sec4["Revocation"], ("revoked", "revoked", "revoked", "unauthorized"), "Revocation checks")
    check_eq(
        sec4["AfterRevoke"],
        (("GrantedModal", 1, 1, True, True), ("GrantedModal", 1, 1, False, False)),
        "Grants after revoke flip box_fwd and dia",
    )
    check_eq(
        sec4["DuplicateGrants"],
        (("GrantedModal", 2, 1, True, True), ("GrantedModal", 1, 1, True, True)),
        "Duplicate grants: revoking one preserves surviving target",
    )
    check_eq(
        sec4["Reissue"],
        ("unauthorized", ("GrantedModal", 2, 2, True, False), ("GrantedModal", 2, 2, True, False)),
        "Reissue restores granted frontier without reviving old ticket",
    )
    check_eq(
        sec4["AllRevoked"],
        (("GrantedModal", 0, 0, False, True), ("StaticSealedDiaDropSeal", ("Decided", True))),
        "All revoked empties granted frontier while static Sealed remains unchanged",
    )
    check_eq(
        sec4["PostCommit"],
        (("Committed", (("At", ("Sym", "Start")),)), "no-match", ("GrantedModal", 0, 0, False, True)),
        "Post-commit no-match",
    )

    # 5. BoundedSection
    sec5 = tagged_dict(rows[4], "BoundedSection")
    check_eq(sec5["BudgetZero"], (("Pending", "budget"), ("Pending", "budget")), "BudgetZero")
    check_eq(sec5["TightSearch"], (("Pending", "search"), ("Pending", "search")), "TightSearch")
    check_eq(
        sec5["TightReplay"],
        (("Pending", "replay"), ("Pending", "replay"), ("Pending", "replay")),
        "TightReplay",
    )
    partial = tagged_dict(("PartialSpanMonotonicity",) + sec5["PartialSpanMonotonicity"], "PartialSpanMonotonicity")
    check_eq(partial["BoxAdjRefutedDespitePending"], (("Decided", False),), "Partial box_adj refuted")
    check_eq(partial["BoxAdjPendingWhenUnrefuted"], (("Pending", "search"),), "Partial box_adj pending")
    check_eq(partial["DiaPastWitnessedDespitePending"], (("Decided", True),), "Partial dia_past witnessed")
    check_eq(partial["DiaPastPendingWhenUnwitnessed"], (("Pending", "search"),), "Partial dia_past pending")
    check_eq(partial["FwdVerified"], (("Decided", True),), "Partial fwd verified")
    check_eq(partial["FwdPending"], (("Pending", "search"), ("Pending", "search")), "Partial fwd pending")
    check_eq(partial["AdjOnPartial"], (("Pending", "search"),), "modal:check on partial span propagates Pending")
    check_eq(
        sec5["PendingNotEmptyContrast"],
        (
            ("HonestDia", ("Pending", "search")),
            ("NaiveEmptyDia", ("Decided", False)),
            ("HonestBoxFwd", ("Pending", "search")),
            ("NaiveEmptyBoxFwd", ("Decided", True)),
        ),
        "Pending vs executed naive-empty contrast",
    )

    # 6. RefusalsSection
    sec6 = tagged_dict(rows[5], "RefusalsSection")
    check_eq(sec6["CrossTheoryReplay"], (("Rejected", "article"),), "Cross-theory replay refused")
    check_eq(sec6["SwappedTargetReplay"], (("Rejected", "article"),), "Swapped-target replay refused")
    check_eq(
        sec6["OutsideInputs"],
        (
            ("Outside", "theory"),
            ("Outside", "open"),
            ("Outside", "budget"),
            ("Outside", "judgment"),
            ("Outside", "arity"),
            ("Outside", "arity"),
            ("SpanError", ("Sym", "Start"), ("Outside", "theory")),
        ),
        "Outside inputs and derivable/non-derivable zero-output arity refused cleanly",
    )
    check_eq(
        sec6["SpanGuards"],
        (
            False,
            ("Outside", "universe"),
            ("Outside", "universe"),
            ("Outside", "unclosed-span"),
            ("SpanError", ("Sym", "Start"), ("Outside", "theory")),
            ("SpanError", ("Drop", ("Lift", ("Sym", "Start"))), ("Outside", "duplicate-entry")),
        ),
        "Span closedness, unscanned universe, unclosed/error adj, and duplicate-entry guards",
    )
    check_eq(
        sec6["BadGrantPreview"],
        (("Outside", "preview", (("Pong",),)),),
        "Unexpected grant preview shape propagated instead of dropped",
    )


# ---------------------------------------------------------------------------
# Section 2 & 4A: Differential Sealed Oracle + Exhaustive 16,384-pair Galois
# ---------------------------------------------------------------------------

def verify_sealed_differential_and_exhaustive_galois() -> None:
    s0 = SSym(("Start",))
    sL = SSym(("Left", "Start"))
    sR = SSym(("Right", "Start"))
    id_abs = SAbs(SVar(0))
    const_s0 = SAbs(s0)
    redex_id_s0 = SCall(id_abs, s0)
    dup_id_id = SCall(id_abs, redex_id_s0)

    corpus: list[tuple[str, STerm]] = [
        ("sym_start", s0),
        ("sym_left", sL),
        ("abs_id", id_abs),
        ("abs_const_lift", SAbs(SLift(SVar(0)))),
        ("abs_closed_lift", SAbs(SLift(s0))),
        ("abs_under_beta", SAbs(SCall(id_abs, SVar(0)))),
        ("call_id_s0", redex_id_s0),
        ("call_const_branch", SCall(const_s0, SDrop(SLift(s0)))),
        ("call_id_id_s0_dup", dup_id_id),
        ("call_shadow_outer", SCall(SAbs(SAbs(SVar(1))), sL)),
        ("call_shadow_inner", SCall(SAbs(SAbs(SVar(0))), sL)),
        ("call_capture_avoid", SCall(SAbs(SCall(SAbs(SVar(1)), SVar(0))), sR)),
        ("seal_s0", SSeal(s0)),
        ("seal_redex_inert", SSeal(redex_id_s0)),
        ("seal_capture_illegal", SCall(SAbs(SSeal(SVar(0))), s0)),
        ("seal_legal_closed_under_abs", SAbs(SSeal(id_abs))),
        ("lift_s0", SLift(s0)),
        ("lift_redex", SLift(redex_id_s0)),
        ("drop_seal_s0", SDrop(SSeal(s0))),
        ("drop_lift_s0_branch", SDrop(SLift(s0))),
        ("drop_drop_lift_seal", SDrop(SDrop(SLift(SSeal(s0))))),
        ("drop_lift_drop_lift_dup", SDrop(SLift(SDrop(SLift(s0))))),
        ("drop_lift_redex_branch", SDrop(SLift(redex_id_s0))),
        ("call_abs_drop_lift_var", SCall(SAbs(SDrop(SLift(SVar(0)))), s0)),
        ("call_lift_var_s0", SCall(SAbs(SLift(SVar(0))), s0)),
        ("drop_seal_redex", SDrop(SSeal(redex_id_s0))),
        ("nested_seal_capture", SAbs(SCall(id_abs, SSeal(SVar(0))))),
        # Positive exercise of mentions=True, InBody, OpenLift, mayApply(Quoted|OpenLift), mayDrop(Function):
        ("lift_abs_open_lift_ready", SLift(SAbs(SLift(SVar(0))))),
        ("lift_abs_inbody_outer_mentions", SLift(SAbs(SLift(SAbs(SLift(SVar(1))))))),
        ("lift_abs_inbody_inner_closed", SLift(SAbs(SLift(SAbs(SLift(SVar(0))))))),
        ("lift_drop_function_ready", SLift(SDrop(id_abs))),
        ("lift_call_quoted_ready", SLift(SCall(SSeal(s0), s0))),
        ("lift_abs_call_open_lift_ready", SLift(SAbs(SCall(SLift(SVar(0)), SVar(0))))),
        # Congruence-wrapped duplicate redexes (premise dedup vs full tree):
        ("congr_drop_dup_id", SDrop(dup_id_id)),
        ("congr_drop_drop_lift_dup", SDrop(SDrop(SLift(SDrop(SLift(s0)))))),
        ("congr_lift_dup_id", SLift(dup_id_id)),
        ("congr_abs_dup_id", SAbs(SCall(id_abs, SCall(id_abs, SVar(0))))),
        ("congr_arg_dup_id", SCall(s0, dup_id_id)),
    ]

    lines = [
        "!(import! &self theory)",
        "(= (targets $th $inputs)",
        "   (case (theory:candidates $th $inputs 60000)",
        "     (((Candidates $ps)",
        "       (map-atom $ps $p",
        "         (let $full (theory:conclusion $inputs $p)",
        "           (case (theory:replay $th $full $p 60000)",
        "             (((Checked $ok) (index-atom $full (- (size-atom $full) 1)))",
        "              ($bad (ReplayFail $bad)))))))",
        "      ((NotDerived $x) ())",
        "      ($other (QueryFail $other)))))",
    ]
    for name, term in corpus:
        surf = s_to_relay_surface(term)
        lines.append(f"!(Probe {name} (targets Sealed (quote (step {surf}))) (targets Sealed (quote (reduce Home {surf}))))")

    rows = run_relay_snippet("\n".join(lines) + "\n", expected_unit_lines=1)
    check_eq(len(rows), len(corpus), "Sealed differential probe count")

    # Confirm the new mentions/OpenLift/mayDrop/mayApply terms genuinely trigger Name!
    check(s_ready(SAbs(SLift(SVar(0)))), "oracle: Abs(x. Lift(x)) is ready via OpenLift")
    check(s_ready(SAbs(SLift(SAbs(SLift(SVar(1)))))), "oracle: InBody outer mention makes outer Lift OpenLift")
    check(not s_ready(SAbs(SLift(SAbs(SLift(SVar(0)))))), "oracle: InBody inner-only var does NOT mention outer stage")
    check(s_ready(SDrop(id_abs)), "oracle: Drop(Abs(x.x)) is ready via mayDrop(Function)")
    check(s_ready(SCall(SSeal(s0), s0)), "oracle: Call(Seal(s0), s0) is ready via mayApply(Quoted)")
    check(s_ready(SAbs(SCall(SLift(SVar(0)), SVar(0)))), "oracle: Call(OpenLift, x) is ready via mayApply(OpenLift)")
    # Confirm premise-dedup strictly differs from full derivation tree on congruence-wrapped dups!
    check(
        len(s_reduce_candidates(SDrop(dup_id_id))) == 1
        and len(s_reduce_tree(SDrop(dup_id_id))) == 2,
        "congr_drop_dup_id separates candidate count (1) from full tree count (2)",
    )

    u_sealed_names = [
        "drop_lift_s0_branch",
        "drop_seal_s0",
        "sym_start",
        "call_lift_var_s0",
        "lift_s0",
        "seal_s0",
        "seal_redex_inert",
    ]
    relay_step_map: dict[Any, list[Any]] = {}

    for row, (name, term) in zip(rows, corpus):
        check(isinstance(row, tuple) and len(row) == 4 and row[0] == "Probe" and row[1] == name, f"malformed Sealed probe {row!r}")
        relay_steps = list(row[2])
        relay_reds = list(row[3])
        exp_steps = [s_to_relay_sexp(u) for u in s_step_set(term)]
        exp_reds = [s_to_relay_sexp(u) for _r, u in s_reduce_candidates(term)]
        exp_tree_set = {s_to_relay_sexp(u) for _r, u in s_reduce_tree(term)}
        check_eq(sorted(relay_steps, key=repr), sorted(exp_steps, key=repr), f"Sealed step mismatch on {name}")
        check_eq(sorted(relay_reds, key=repr), sorted(exp_reds, key=repr), f"Sealed reduce candidate mismatch on {name}")
        check_eq(set(relay_reds), exp_tree_set, f"Sealed reduce target set equals full tree set on {name}")

        uniq_reds = list(dict.fromkeys(relay_reds))
        for target_test in set(relay_reds) | {s_to_relay_sexp(s0), s_to_relay_sexp(SDrop(SLift(s0)))}:
            check_eq(any(x == target_test for x in relay_reds), any(x == target_test for x in uniq_reds), f"Sealed dia dup invariance on {name}")
            check_eq(all(x == target_test for x in relay_reds), all(x == target_test for x in uniq_reds), f"Sealed box_fwd dup invariance on {name}")
        if name in u_sealed_names:
            relay_step_map[s_to_relay_sexp(term)] = relay_steps

    # Exhaustive 2^7 x 2^7 = 16,384 predicate pairs on the live Relay-derived Sealed span!
    u_sealed_sexps = [s_to_relay_sexp(dict(corpus)[nm]) for nm in u_sealed_names]
    sealed_edges = [(src, dst) for src in u_sealed_sexps for dst in relay_step_map[src]]
    gt, gf, wbreaks = verify_exhaustive_adjunctions("Sealed(7)", u_sealed_sexps, sealed_edges)
    check_eq(gt + gf, 16384, "Sealed exhaustive pair count = 16,384")
    check(wbreaks >= 1000, f"expected abundant wrong-direction breaks on Sealed, got {wbreaks}")

    # Confirm raw multiset vs deduplicated set produce identical answers across all 4 modalities on s_dup!
    s_dup_sexp = s_to_relay_sexp(SDrop(SLift(SDrop(SLift(s0)))))
    s_dup_alt_sexp = s_to_relay_sexp(SDrop(SLift(SDrop(SSeal(s0)))))
    dup_reds = [s_to_relay_sexp(u) for _r, u in s_reduce_candidates(SDrop(SLift(SDrop(SLift(s0)))))]
    u_dup_edges_raw = [(s_dup_sexp, dst) for dst in dup_reds]
    u_dup_edges_uniq = [(s_dup_sexp, dst) for dst in dict.fromkeys(dup_reds)]
    check_eq(len(u_dup_edges_raw), 3, "raw reduce edges from s_dup = 3")
    check_eq(len(u_dup_edges_uniq), 2, "dedup reduce edges from s_dup = 2")
    dup_u = [s_dup_sexp, s_to_relay_sexp(SDrop(SLift(s0))), s_dup_alt_sexp]
    for mask in range(1 << len(dup_u)):
        phi = {dup_u[i] for i in range(len(dup_u)) if mask & (1 << i)}
        for st in dup_u:
            check_eq(oracle_dia(u_dup_edges_raw, phi, st), oracle_dia(u_dup_edges_uniq, phi, st), "dup dia")
            check_eq(oracle_box_fwd(u_dup_edges_raw, phi, st), oracle_box_fwd(u_dup_edges_uniq, phi, st), "dup box_fwd")
            check_eq(oracle_box_adj(u_dup_edges_raw, phi, st), oracle_box_adj(u_dup_edges_uniq, phi, st), "dup box_adj")
            check_eq(oracle_dia_past(u_dup_edges_raw, phi, st), oracle_dia_past(u_dup_edges_uniq, phi, st), "dup dia_past")


# ---------------------------------------------------------------------------
# Section 3 & 4B: Differential Dependent vs ExplicitPaths + Revision Monotonicity
# ---------------------------------------------------------------------------

def verify_dependent_vs_explicit_paths() -> None:
    z = DConst("zero")
    one = DSucc(z)
    two = DSucc(one)
    nat = DConst("Nat")
    yes = DConst("True")
    no = DConst("False")

    id_nat = DLam(nat, DVar(0))
    const_z = DLam(nat, z)
    bare_id = DBareLam(DVar(0))
    bare_const_one = DBareLam(one)
    dup_id_id = DApp(id_nat, DApp(id_nat, z))
    written_motive = DLam(nat, DLam(DId(nat, z, DVar(0)), nat))
    ind_step_pair = DPair(DVar(1), DVar(0))  # exercises BOTH k (idx 1) and r (idx 0)

    corpus: list[tuple[str, DTerm]] = [
        ("zero", z),
        ("one", one),
        ("beta_id", DApp(id_nat, one)),
        ("branch_app_fst", DApp(const_z, DFst(DPair(one, z)))),
        ("app_const_one", DApp(const_z, one)),
        ("succ_ann", DSucc(DAnn(nat, z))),
        ("succ_fst", DSucc(DFst(DPair(one, z)))),
        ("bare_id_zero", DApp(bare_id, z)),
        ("bare_const_branch", DApp(bare_const_one, DAnn(nat, z))),
        ("dup_id_id", dup_id_id),
        ("dup_nested_beta_ann", DApp(DLam(nat, DApp(id_nat, DVar(0))), DAnn(nat, z))),
        ("compute_op_and_arg", DApp(DFst(DPair(id_nat, const_z)), DSnd(DPair(z, one)))),
        ("fst_pair", DFst(DPair(one, two))),
        ("snd_pair", DSnd(DPair(yes, no))),
        ("fst_ann_pair", DFst(DAnn(nat, DPair(z, one)))),
        ("snd_fst_pair", DSnd(DFst(DPair(DPair(z, one), two)))),
        ("ann_zero", DAnn(nat, z)),
        ("splice_quote", DUnquote(DQuote(one))),
        ("run_codeapp", DUnquote(DCodeApp(DQuote(id_nat), DQuote(z)))),
        ("j_iota", DJ(nat, z, nat, one, z, DRefl(z))),
        ("j_inspect_path", DJ(nat, z, nat, one, z, DFst(DPair(DRefl(z), z)))),
        # All 5 WrittenJ and IndG contract rules:
        ("written_j_refl", DWrittenJ(nat, z, written_motive, one, z, DRefl(z))),
        ("written_j_path", DWrittenJ(nat, z, written_motive, one, z, DAnn(nat, DRefl(z)))),
        ("ind_nat_zero", DIndG(nat, z, ind_step_pair, z)),
        ("ind_nat_next", DIndG(nat, z, ind_step_pair, one)),
        ("ind_inspect_num", DIndG(nat, z, ind_step_pair, DAnn(nat, z))),
        ("ind_succ_ann_revision_split", DIndG(nat, z, ind_step_pair, DSucc(DAnn(nat, z)))),
        # Binder shadowing & capture avoidance:
        ("shadow_capture_avoid", DApp(DLam(nat, DLam(nat, DVar(1))), one)),
        ("typed_under_head", DApp(DApp(DLam(nat, DLam(nat, DVar(1))), one), z)),
        ("bare_under_head", DApp(DApp(DLam(nat, DBareLam(DVar(1))), one), z)),
        # Congruence-wrapped duplicate redexes (premise dedup vs full tree):
        ("congr_succ_dup_id", DSucc(dup_id_id)),
        ("congr_fst_dup_id", DFst(dup_id_id)),
        ("congr_op_dup_id", DApp(dup_id_id, z)),
        ("congr_arg_dup_id", DApp(z, dup_id_id)),
    ]

    # Confirm premise-dedup separates candidate count (1) from full tree count (2) under ComputeNumeral!
    check(
        len(d_contract_candidates(DSucc(dup_id_id), True)) == 1
        and len(d_contract_tree(DSucc(dup_id_id), True)) == 2,
        "congr_succ_dup_id separates candidate count (1) from full tree count (2)",
    )
    # Confirm IndG(Succ(Ann)) branches in ExplicitPaths (2) vs deterministic in Dependent (1)!
    check(
        len(d_contract_candidates(DIndG(nat, z, ind_step_pair, DSucc(DAnn(nat, z))), False)) == 1
        and len(d_contract_candidates(DIndG(nat, z, ind_step_pair, DSucc(DAnn(nat, z))), True)) == 2,
        "ind_succ_ann_revision_split branches in ExplicitPaths (2) vs Dependent (1)",
    )

    lines = [
        "!(import! &self theory)",
        "(= (targets $th $inputs)",
        "   (case (theory:candidates $th $inputs 60000)",
        "     (((Candidates $ps)",
        "       (map-atom $ps $p",
        "         (let $full (theory:conclusion $inputs $p)",
        "           (case (theory:replay $th $full $p 60000)",
        "             (((Checked $ok) (index-atom $full (- (size-atom $full) 1)))",
        "              ($bad (ReplayFail $bad)))))))",
        "      ((NotDerived $x) ())",
        "      ($other (QueryFail $other)))))",
    ]
    for name, term in corpus:
        surf = d_to_relay_surface(term)
        lines.append(
            f"!(RevProbe {name} (targets Dependent (quote (contract {surf}))) "
            f"(targets ExplicitPaths (quote (contract {surf}))))"
        )

    # Cross-theory replay refusals + 2-output arity refusal test via modal_steps library!
    lines.extend([
        "(= (cross-refuse $t)",
        "   (case (theory:candidates ExplicitPaths (quote (contract $t)) 60000)",
        "     (((Candidates $ps)",
        "       (map-atom $ps $p",
        "         (let $full (theory:conclusion (quote (contract $t)) $p)",
        "           (theory:replay Dependent $full $p 60000))))",
        "      ($other $other))))",
        f"!(CrossNumeral (cross-refuse (quote {d_to_relay_surface(DSucc(DAnn(nat, z)))})))",
        f"!(CrossBare (cross-refuse (quote {d_to_relay_surface(DApp(bare_id, z))})))",
        f"!(CrossBranch (cross-refuse (quote {d_to_relay_surface(DApp(const_z, DFst(DPair(one, z))))})))",
    ])

    rows = run_relay_snippet("\n".join(lines) + "\n", expected_unit_lines=1)
    check_eq(len(rows), len(corpus) + 3, "Dependent/ExplicitPaths probe count")

    u_dep_names = ["branch_app_fst", "app_const_one", "zero", "succ_ann", "one"]
    dep_map: dict[Any, list[Any]] = {}
    exp_map: dict[Any, list[Any]] = {}

    for row, (name, term) in zip(rows[: len(corpus)], corpus):
        check(isinstance(row, tuple) and len(row) == 4 and row[0] == "RevProbe" and row[1] == name, f"malformed RevProbe {row!r}")
        r_dep = list(row[2])
        r_exp = list(row[3])
        o_dep = [d_to_relay_sexp(u) for _r, u in d_contract_candidates(term, False)]
        o_exp = [d_to_relay_sexp(u) for _r, u in d_contract_candidates(term, True)]
        check_eq(sorted(r_dep, key=repr), sorted(o_dep, key=repr), f"Dependent contract mismatch on {name}")
        check_eq(sorted(r_exp, key=repr), sorted(o_exp, key=repr), f"ExplicitPaths contract mismatch on {name}")
        check_eq(set(r_dep), {d_to_relay_sexp(u) for _r, u in d_contract_tree(term, False)}, f"Dep target set equals tree set on {name}")
        check_eq(set(r_exp), {d_to_relay_sexp(u) for _r, u in d_contract_tree(term, True)}, f"Exp target set equals tree set on {name}")
        for x in r_dep:
            check(x in r_exp, f"ExplicitPaths missing Dependent step {x!r} on {name}")
        if name in u_dep_names:
            dep_map[d_to_relay_sexp(term)] = r_dep
            exp_map[d_to_relay_sexp(term)] = r_exp

    cross_num = rows[len(corpus)]
    cross_bare = rows[len(corpus) + 1]
    cross_branch = rows[len(corpus) + 2]
    check_eq(cross_num, ("CrossNumeral", (("Rejected", "article"),)), "ComputeNumeral article rejected in Dependent")
    check_eq(cross_bare, ("CrossBare", (("Rejected", "article"),)), "OpenBare article rejected in Dependent")
    check_eq(cross_branch[0], "CrossBranch", "CrossBranch tag")
    branch_verdicts = list(cross_branch[1])
    check_eq(len(branch_verdicts), 2, "CrossBranch has 2 verdicts")
    check(("Checked", "Dependent") in branch_verdicts, "Beta article accepted in Dependent")
    check(("Rejected", "article") in branch_verdicts, "ComputeOperand article rejected in Dependent")

    # Exhaustive 2^5 x 2^5 = 1,024 predicate pairs on BOTH live Relay spans!
    u_dep_sexps = [d_to_relay_sexp(dict(corpus)[nm]) for nm in u_dep_names]
    dep_edges = [(s, d) for s in u_dep_sexps for d in dep_map[s]]
    exp_edges = [(s, d) for s in u_dep_sexps for d in exp_map[s]]
    check(set(dep_edges) < set(exp_edges), "E_Dep must be a strict subset of E_Exp")

    dt, df, dw = verify_exhaustive_adjunctions("Dependent(5)", u_dep_sexps, dep_edges)
    et, ef, ew = verify_exhaustive_adjunctions("ExplicitPaths(5)", u_dep_sexps, exp_edges)
    check_eq(dt + df, 1024, "Dependent exhaustive pair count = 1,024")
    check_eq(et + ef, 1024, "ExplicitPaths exhaustive pair count = 1,024")
    check(dw > 0 and ew > 0, "wrong direction fails on both Dependent and ExplicitPaths")

    # Verify all 4 revision-monotonicity laws and their strict separation witnesses!
    strict_dia = strict_box_fwd = strict_box_adj = strict_dia_past = 0
    for mask in range(1 << len(u_dep_sexps)):
        phi = {u_dep_sexps[i] for i in range(len(u_dep_sexps)) if mask & (1 << i)}
        for st in u_dep_sexps:
            d_dep = oracle_dia(dep_edges, phi, st)
            d_exp = oracle_dia(exp_edges, phi, st)
            check((not d_dep) or d_exp, "dia must be monotone under rule addition")
            if (not d_dep) and d_exp:
                strict_dia += 1

            bf_dep = oracle_box_fwd(dep_edges, phi, st)
            bf_exp = oracle_box_fwd(exp_edges, phi, st)
            check((not bf_exp) or bf_dep, "box_fwd must be anti-monotone under rule addition")
            if bf_dep and (not bf_exp):
                strict_box_fwd += 1

            ba_dep = oracle_box_adj(dep_edges, phi, st)
            ba_exp = oracle_box_adj(exp_edges, phi, st)
            check((not ba_exp) or ba_dep, "box_adj must be anti-monotone under rule addition")
            if ba_dep and (not ba_exp):
                strict_box_adj += 1

            dp_dep = oracle_dia_past(dep_edges, phi, st)
            dp_exp = oracle_dia_past(exp_edges, phi, st)
            check((not dp_dep) or dp_exp, "dia_past must be monotone under rule addition")
            if (not dp_dep) and dp_exp:
                strict_dia_past += 1

    check(strict_dia > 0, "expected strict dia separation between Dep and Exp")
    check(strict_box_fwd > 0, "expected strict box_fwd separation between Dep and Exp")
    check(strict_box_adj > 0, "expected strict box_adj separation between Dep and Exp")
    check(strict_dia_past > 0, "expected strict dia_past separation between Dep and Exp")


# ---------------------------------------------------------------------------
# Section 6: Dynamic Hosting Parity & Scope-Reset Boundary (Sealed.module)
# ---------------------------------------------------------------------------

def verify_sealed_dynamic_hosting_and_scope_boundary() -> None:
    snippet = """
!(import! &self guest)
!(import! &self theory)
!(import! &self modal)
!(bind! &book (guest:book (document:text &source)))
!(bind! &plain (let (Book $pick) &book ($pick (quote (Open "Syntax")))))
!(bind! &scoped (let (Book $pick) &book ($pick (quote (Scoped "Syntax" (("Seal" 0)))))))

(= (guest-targets $g $t)
   (let (Guest $id $v $ask) $g
     (let $ans (answers:values (reify ($ask (quote (Query Infer (step $t) 60000)))))
       (case $ans
         ((((NotDerived $k)) ())
          (((Rejected $why)) (Rejected $why))
          ($items (map-atom $items (Inferred $k (step $s $d) $art) $d)))))))

(= (installed-targets $t)
   (case (theory:candidates Sealed (quote (step $t)) 60000)
     (((Candidates $ps)
       (map-atom $ps $p (index-atom (theory:conclusion (quote (step $t)) $p) 2)))
      ((NotDerived $k) ())
      ($other $other))))

!(HostCheck branch (installed-targets (quote (Drop (Lift (Sym Start)))))
                   (guest-targets &plain (quote (Drop (Lift (Sym Start)))))
                   (guest-targets &scoped (quote (Drop (Lift (Sym Start))))))
!(HostCheck dseal (installed-targets (quote (Drop (Seal (Sym Start)))))
                  (guest-targets &plain (quote (Drop (Seal (Sym Start)))))
                  (guest-targets &scoped (quote (Drop (Seal (Sym Start))))))
!(HostCheck sym (installed-targets (quote (Sym Start)))
                (guest-targets &plain (quote (Sym Start)))
                (guest-targets &scoped (quote (Sym Start))))
!(HostCheck sealed-redex (installed-targets (quote (Seal (Call (Abs (fn x x)) (Sym Start)))))
                         (guest-targets &plain (quote (Seal (Call (Abs (fn x x)) (Sym Start)))))
                         (guest-targets &scoped (quote (Seal (Call (Abs (fn x x)) (Sym Start))))))
!(HostCheck call-lift (installed-targets (quote (Call (Abs (fn x (Lift x))) (Sym Start))))
                      (guest-targets &plain (quote (Call (Abs (fn x (Lift x))) (Sym Start))))
                      (guest-targets &scoped (quote (Call (Abs (fn x (Lift x))) (Sym Start)))))
!(HostCheck capture (installed-targets (quote (Call (Abs (fn x (Seal x))) (Sym Start))))
                    (guest-targets &plain (quote (Call (Abs (fn x (Seal x))) (Sym Start))))
                    (guest-targets &scoped (quote (Call (Abs (fn x (Seal x))) (Sym Start)))))
!(modal:diamond &plain (quote (step)) (fn u (== u (Sym Start))) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(modal:forward-box &plain (quote (step)) (fn u (== u (Sym Start))) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(modal:frontier &scoped (quote (step)) (quote (Call (Abs (fn x (Seal x))) (Sym Start))) 60000 60000)
!(modal:frontier &plain (quote (ready)) (quote (Sym Start)) 60000 60000)
!(modal:frontier &plain (quote (step)) (quote (Sym Start)) 60000 60000)
!(modal:frontier &plain (quote (step)) (quote (Drop (Lift (Sym Start)))) 60000 2)
!(modal:diamond &plain (quote (step)) (fn x (Pending trial)) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(modal:diamond &plain (quote (step)) (fn x (amb True False)) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(modal:diamond &plain (quote (step)) (fn x (empty)) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(modal:diamond &plain (quote (step)) (fn x (if (== x (Sym Start)) True (Pending trial))) (quote (Drop (Lift (Sym Start)))) 60000 60000)
!(let $span (modal:build &scoped (quote (step))
    (modal:uniform (quote ((Drop (Lift (Sym Start))) (Drop (Seal (Sym Start))) (Sym Start))) 60000 60000))
   (let $p (fn u (== u (Sym Start)))
     (Answers (modal:diamond $span (fn u (modal:diamond $span $p u)) (quote (Drop (Lift (Sym Start)))))
       (modal:box $span $p (quote (Sym Start))) (modal:forward-box $span $p (quote (Sym Start))))))
"""
    rows = run_relay_snippet(
        snippet,
        extra_args=["--relay-text", "source", str(SEALED_MODULE)],
        expected_unit_lines=6,
    )
    expected = [
        ("Decided", True), ("Decided", False),
        ("Rejected", ("Scope", "step", 0, "Term")),
        ("Outside", "arity"), ("Steps", ()), ("Pending", "replay"),
        ("Pending", "trial"), ("Outside", "predicate"), ("Outside", "predicate"),
        ("Decided", True),
        ("Answers", ("Decided", True), ("Decided", False), ("Decided", True)),
    ]
    check_eq(len(rows), 6 + len(expected), "Dynamic Sealed.module hosting check count")
    for pos, result in enumerate(expected, 6):
        check_eq(rows[pos], result, f"modal query through the scoped guest at {pos}")
    for row in rows[:6]:
        check(isinstance(row, tuple) and len(row) == 5 and row[0] == "HostCheck", f"malformed HostCheck {row!r}")
        tag, inst, plain, scoped = row[1], row[2], row[3], row[4]
        if tag == "capture":
            check_eq(inst, (), "installed Sealed gives empty on ill-scoped capture")
            check_eq(plain, (), "guest:open Sealed gives empty on ill-scoped capture")
            check_eq(
                scoped,
                ("Rejected", ("Scope", "step", 0, "Term")),
                "guest:scoped (('Seal' 0)) rejects ill-scoped capture at boundary",
            )
        else:
            check_eq(sorted(plain, key=repr), sorted(inst, key=repr), f"Plain vs installed parity on {tag}")
            check_eq(sorted(scoped, key=repr), sorted(inst, key=repr), f"Scoped vs installed parity on {tag}")


# ---------------------------------------------------------------------------
# Section 8: Kleene Three-Valued Monotonicity, Exhaustive Relay modal:check,
#            and 2-output Arity Guard exercising modal_steps.metta directly
# ---------------------------------------------------------------------------

def extract_modal_library_prefix() -> str:
    """Keep the imports and the example predicates for the extra span tests."""
    lines = EXAMPLE.read_text(encoding="utf-8").splitlines(keepends=True)
    cut = None
    for idx, line in enumerate(lines):
        if line.startswith("!(let*"):
            cut = idx
            break
    check(cut is not None and cut > 0, "expected top-level !(let* block in modal_steps.metta")
    prefix = "".join(lines[:cut])
    check("!(import! &self theory)" in prefix, "library prefix must include theory import")
    check("!(import! &self modal)" in prefix, "tests must use the installed modal library")
    return prefix


def verify_kleene_budget_monotonicity_and_relay_adj() -> None:
    """Exercise modal_steps.metta's own definitions directly:
    1. All 8 subsets x 3 states x 4 modalities under partial -> full budget
       growth (Kleene information monotonicity).
    2. All 64 predicate pairs (2^3 x 2^3) through Relay's own modal:check for
       dia -| box_adj, dia_past -| box_fwd, and opposite-direction dia -| box_fwd.
    3. 2-output judgment arity refusal (`computes` in Dependent) and parser
       unterminated-string guard.
    """
    # Verify our own S-expression tokenizer rejects unterminated string literals.
    caught_unterm = False
    try:
        tokenize_sexp('("unterminated')
    except CheckFailure:
        caught_unterm = True
    check(caught_unterm, "tokenize_sexp must reject unterminated string literals")

    lib_prefix = extract_modal_library_prefix()
    harness = """
(= (eval-all $span $u $pred)
   (map-atom $u $st
     (At $st (modal:diamond $span $pred $st) (modal:box $span $pred $st)
             (modal:forward-box $span $pred $st) (modal:image $span $pred $st))))

!(let* (($b (s-branch))
        ($d (s-drop-seal))
        ($s (s-sym))
        ($u (quote ($b $d $s)))
        ($sp-partial (modal:build Sealed (quote (step))
                       (quote ((At $b 5 60000) (At $d 60000 60000) (At $s 60000 60000)))))
        ($sp-full (modal:build Sealed (quote (step)) (modal:uniform $u 60000 60000)))
        ($preds (quote (() ($b) ($d) ($s) ($b $d) ($b $s) ($d $s) ($b $d $s))))
        ($two-out (modal:frontier Dependent (quote (computes)) (d-branch) 60000 60000))
        ($extra-span (modal:build Sealed (quote (step)) (quote ((At $b 60000 60000) (At $d 60000 60000) (At $s 60000 60000)))))
        ($subset-closed (modal:closed? (quote ($d $s)) $extra-span)))
   (HarnessOut
     (map-atom $preds $set
       (let $pred (p-in $set)
         (Mono $set (eval-all $sp-partial $u $pred) (eval-all $sp-full $u $pred))))
     (map-atom $preds $s1
       (map-atom $preds $s2
         (let* (($p1 (p-in $s1)) ($p2 (p-in $s2)))
           (Adj64 $s1 $s2
             (modal:check $u modal:diamond modal:box $sp-full $p1 $p2)
             (modal:check $u modal:image modal:forward-box $sp-full $p1 $p2)
             (modal:check $u modal:diamond modal:forward-box $sp-full $p1 $p2)))))
     $two-out
     $subset-closed))
"""
    rows = run_relay_snippet(lib_prefix + "\n" + harness, expected_unit_lines=2)
    check_eq(len(rows), 1, "Harness emits 1 HarnessOut tuple")
    out = rows[0]
    check(isinstance(out, tuple) and len(out) == 5 and out[0] == "HarnessOut", f"malformed HarnessOut {out!r}")
    mono_entries, adj_grid, two_out, subset_closed = out[1], out[2], out[3], out[4]
    check_eq(two_out, ("Outside", "arity"), "2-output judgment computes refused by modal:frontier")
    check_eq(subset_closed, False, "modal:closed? rejects span with extra scanned state outside universe")
    check_eq(len(mono_entries), 8, "All 8 subsets of 3-state Sealed diamond checked")
    check_eq(len(adj_grid), 8, "8x8 modal:check grid outer length")

    b = ("Drop", ("Lift", ("Sym", "Start")))
    d = ("Drop", ("Seal", ("Sym", "Start")))
    s = ("Sym", "Start")
    u_list = [b, d, s]
    edges = [(b, s), (b, d), (d, s)]

    pending_seen = 0
    decided_preserved = 0
    for item in mono_entries:
        check(isinstance(item, tuple) and len(item) == 4 and item[0] == "Mono", f"malformed Mono {item!r}")
        phi_set = set(item[1])
        part_rows = item[2]
        full_rows = item[3]
        check_eq(len(part_rows), 3, "3 states in partial")
        check_eq(len(full_rows), 3, "3 states in full")
        for pr, fr in zip(part_rows, full_rows):
            check(pr[0] == "At" and fr[0] == "At" and pr[1] == fr[1], "state alignment")
            st = pr[1]
            expected_full = (
                ("Decided", oracle_dia(edges, phi_set, st)),
                ("Decided", oracle_box_adj(edges, phi_set, st)),
                ("Decided", oracle_box_fwd(edges, phi_set, st)),
                ("Decided", oracle_dia_past(edges, phi_set, st)),
            )
            check_eq(fr[2:], expected_full, f"full span oracle mismatch at {st!r} for {phi_set!r}")
            for p_val, f_val in zip(pr[2:], fr[2:]):
                if isinstance(p_val, tuple) and p_val[0] == "Pending":
                    pending_seen += 1
                else:
                    check_eq(p_val, f_val, f"Kleene monotonicity violation at {st!r}: {p_val!r} -> {f_val!r}")
                    decided_preserved += 1
    check(pending_seen > 0 and decided_preserved > 0, "both Pending and preserved Decided cases observed")

    wrong_breaks_in_relay = 0
    for row_grp in adj_grid:
        check_eq(len(row_grp), 8, "8x8 modal:check grid inner length")
        for cell in row_grp:
            check(isinstance(cell, tuple) and len(cell) == 6 and cell[0] == "Adj64", f"malformed Adj64 {cell!r}")
            phi = set(cell[1])
            psi = set(cell[2])
            r_oslf, r_dual, r_wrong = cell[3], cell[4], cell[5]

            o_lhs = all((not oracle_dia(edges, phi, p)) or (p in psi) for p in u_list)
            o_rhs_adj = all((q not in phi) or oracle_box_adj(edges, psi, q) for q in u_list)
            o_lhs_dp = all((not oracle_dia_past(edges, phi, q)) or (q in psi) for q in u_list)
            o_rhs_fwd = all((p not in phi) or oracle_box_fwd(edges, psi, p) for p in u_list)
            o_rhs_wrong = all((q not in phi) or oracle_box_fwd(edges, psi, q) for q in u_list)

            check_eq(r_oslf, ("AdjCheck", o_lhs, o_rhs_adj, True), f"Relay modal:check dia -| box_adj mismatch on {phi!r}, {psi!r}")
            check_eq(r_dual, ("AdjCheck", o_lhs_dp, o_rhs_fwd, True), f"Relay modal:check dia_past -| box_fwd mismatch on {phi!r}, {psi!r}")
            check_eq(r_wrong, ("AdjCheck", o_lhs, o_rhs_wrong, o_lhs == o_rhs_wrong), f"Relay modal:check wrong-dir mismatch on {phi!r}, {psi!r}")
            if o_lhs != o_rhs_wrong:
                wrong_breaks_in_relay += 1
    check(wrong_breaks_in_relay > 0, "expected wrong-direction adjunction breaks in Relay 64-pair grid")


def main() -> int:
    global CETTA
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=CETTA)
    CETTA = parser.parse_args().binary.resolve()
    t0 = time.monotonic()
    check(CETTA.is_file(), f"missing cetta binary at {CETTA}")
    check(EXAMPLE.is_file(), f"missing example file at {EXAMPLE}")
    check(SEALED_MODULE.is_file(), f"missing Sealed.module at {SEALED_MODULE}")

    verify_example_file()
    verify_sealed_differential_and_exhaustive_galois()
    verify_dependent_vs_explicit_paths()
    verify_sealed_dynamic_hosting_and_scope_boundary()
    verify_kleene_budget_monotonicity_and_relay_adj()

    elapsed = time.monotonic() - t0
    print(f"OK: check_modal_steps passed {CHECKS} checks in {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
