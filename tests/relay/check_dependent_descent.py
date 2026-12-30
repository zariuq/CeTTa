#!/usr/bin/env python3
"""Independent verification suite for dependent quotient descent in lib/relay_set_laws.metta.

Verifies:
1. Standalone examples/relay/observations/dependent_descent.metta across all six
   sections (genuinely varying Vec Nat n + non-convertible branching observer +
   (Levels 0 0 0) checks + nondependent bridge, non-Refl unpack-pack section on
   Vec Bool (vec-sum m v), dependent membership witnesses via El/elem/member/the
   and non-constant DependentSquash, dependent observer unable to descend / factor,
   wrong endpoint/direction/section/region/no-global-UIP/no-K neighbours, and
   DependentQuotient derived from ordinary Quotient + local UIP Q alone)
2. Independent Python bidirectional intensional MLTT kernel checking all
   pure-J definitions parsed directly from lib/relay_set_laws.metta (with strict
   J elimination and no global UIP, Axiom K, function extensionality, choice, or
   unrestricted squash elimination), verifying split-quotient-dependent has zero
   transitive dependency on UIP, plus eta, Refl, ill-typed Lam annotation,
   axiom-absence, and programmatic AST mutation controls
3. Live parametric matrix across n = 0..5, concrete non-Refl vectors of lengths
   0..3, El/elem/member/the boundaries for n = 1..4 and out-of-region refusals,
   ordinary-Quotient + local-UIP descent across n = 0..3 and non-Refl add-zero,
   live no-UIP/no-K/no-funext/no-choice/no-unrestricted-squash/wrong-projection/
   wrong-local-UIP controls, and preservation of the existing nondependent API
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
SET_LAWS = ROOT / "lib" / "relay_set_laws.metta"
IDENTITY_LIB = ROOT / "lib" / "relay_identity.metta"
SET_READING = ROOT / "lib" / "relay_set_reading.metta"
EMPTY_LIB = ROOT / "lib" / "relay_empty.metta"
HEDBERG_LIB = ROOT / "lib" / "relay_hedberg.metta"
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "dependent_descent.metta"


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
# Total S-expression parser for Relay source and outputs
# ---------------------------------------------------------------------------

def strip_comments(text: str) -> str:
    out_lines: list[str] = []
    for line in text.splitlines():
        in_str = False
        esc = False
        cut = len(line)
        for i, ch in enumerate(line):
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == ";":
                    cut = i
                    break
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def tokenize_sexp(text: str) -> list[str]:
    text = strip_comments(text)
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
                raise CheckFailure(f"unterminated string literal at index {i}")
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
            raise CheckFailure("unexpected EOF in S-expression")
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
            return ("STR", tok[1:-1])
        try:
            return int(tok)
        except ValueError:
            return tok

    out: list[Any] = []
    while pos < len(tokens):
        out.append(parse_one())
    return out


def run_relay_file(
    binary: Path,
    path: Path,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    proc = subprocess.run(
        [str(binary), "--lang", "relay", str(path)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=90,
    )
    if proc.returncode != 0 or proc.stderr:
        raise CheckFailure(
            f"cetta failed (rc={proc.returncode}) on {path.name}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    rows: list[Any] = []
    unit_lines = 0
    for line in proc.stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        parsed = parse_sexps(s)
        check_eq(len(parsed), 1, f"expected single bracketed result on line: {s}")
        bracket = parsed[0]
        check(isinstance(bracket, tuple), f"expected bracketed tuple, got {bracket!r}")
        if bracket == ((),):
            unit_lines += 1
            continue
        check_eq(len(bracket), 1, f"expected single result inside brackets: {s}")
        rows.append(bracket[0])
    if expected_unit_lines is not None:
        check_eq(unit_lines, expected_unit_lines, f"expected {expected_unit_lines} unit lines from {path.name}")
    return rows


def run_relay_snippet(
    binary: Path,
    snippet: str,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    with tempfile.NamedTemporaryFile("w", suffix=".metta", delete=False) as tf:
        tf.write(snippet)
        tmp_path = Path(tf.name)
    try:
        return run_relay_file(binary, tmp_path, expected_unit_lines=expected_unit_lines)
    finally:
        tmp_path.unlink(missing_ok=True)


def nat_sexp(n: int) -> Any:
    t: Any = "zero"
    for _ in range(n):
        t = ("succ", t)
    return t


def vec_nat_countdown_sexp(n: int) -> Any:
    t: Any = ("vectors::Nil", "Nat")
    for k in range(n):
        t = ("vectors::Cons", "Nat", nat_sexp(k), nat_sexp(k), t)
    return t


def vec_bool_true_sexp(n: int) -> Any:
    t: Any = ("vectors::Nil", "Bool")
    for k in range(n):
        t = ("vectors::Cons", "Bool", nat_sexp(k), "True", t)
    return t


def nat_source(n: int) -> str:
    return "(succ " * n + "zero" + ")" * n


def vec_nat_source(vals: list[int]) -> str:
    s = "(Nil Nat)"
    for idx, v in enumerate(reversed(vals)):
        s = f"(Cons Nat {nat_source(idx)} {nat_source(v)} {s})"
    return s


def tuple_nat_source(vals: list[int]) -> str:
    s = "end"
    for v in reversed(vals):
        s = f"(Pair {nat_source(v)} {s})"
    return s


# ---------------------------------------------------------------------------
# Independent Python Intensional MLTT Bidirectional Type Checker
# (Pure Sort/Pi/Sigma/Id/Refl/J/Lam/App/Pair/Fst/Snd — NO UIP, NO K, NO FunExt)
# ---------------------------------------------------------------------------

class MLTTError(Exception):
    pass


def var_index(ctx: tuple[str, ...], name: str) -> int:
    for i, b in enumerate(reversed(ctx)):
        if b == name:
            return i
    raise MLTTError(f"unbound {name!r}")


def to_mltt(expr: Any, ctx: tuple[str, ...], known_defs: set[str]) -> Any:
    if isinstance(expr, str):
        if expr in ctx:
            return ("Var", var_index(ctx, expr))
        raise MLTTError(f"unbound identifier {expr!r} (definitions must use Ref)")
    return to_mltt_core_clean(expr, ctx, known_defs)


def to_mltt_core_clean(expr: Any, ctx: tuple[str, ...], known_defs: set[str]) -> Any:
    if not isinstance(expr, tuple) or not expr:
        raise MLTTError(f"unexpected AST node {expr!r}")
    head = expr[0]
    if head == "Sort":
        check(len(expr) == 2 and isinstance(expr[1], int) and expr[1] >= 0, f"bad Sort {expr!r}")
        return ("Sort", expr[1])
    if head in ("Pi", "Sigma"):
        if len(expr) == 4 and isinstance(expr[1], str):
            return (head, to_mltt(expr[2], ctx, known_defs), to_mltt(expr[3], ctx + (expr[1],), known_defs))
        if len(expr) == 3:
            return (head, to_mltt(expr[1], ctx, known_defs), to_mltt(expr[2], ctx + ("_",), known_defs))
        raise MLTTError(f"bad {head}: {expr!r}")
    if head == "fn":
        if len(expr) == 3 and isinstance(expr[1], str):
            return ("BareLam", to_mltt(expr[2], ctx + (expr[1],), known_defs))
        if len(expr) == 4 and isinstance(expr[1], str):
            return ("Lam", to_mltt(expr[2], ctx, known_defs), to_mltt(expr[3], ctx + (expr[1],), known_defs))
        raise MLTTError(f"bad fn: {expr!r}")
    if head in ("App", "Pair"):
        check_eq(len(expr), 3, f"bad {head} {expr!r}")
        return (head, to_mltt(expr[1], ctx, known_defs), to_mltt(expr[2], ctx, known_defs))
    if head in ("Fst", "Snd", "Refl"):
        check_eq(len(expr), 2, f"bad {head} {expr!r}")
        return (head, to_mltt(expr[1], ctx, known_defs))
    if head == "Id":
        check_eq(len(expr), 4, f"bad Id {expr!r}")
        return ("Id", to_mltt(expr[1], ctx, known_defs), to_mltt(expr[2], ctx, known_defs), to_mltt(expr[3], ctx, known_defs))
    if head == "J":
        check_eq(len(expr), 7, f"bad J {expr!r}")
        return (
            "J",
            to_mltt(expr[1], ctx, known_defs),
            to_mltt(expr[2], ctx, known_defs),
            to_mltt(expr[3], ctx, known_defs),
            to_mltt(expr[4], ctx, known_defs),
            to_mltt(expr[5], ctx, known_defs),
            to_mltt(expr[6], ctx, known_defs),
        )
    if head == "Ref":
        check(len(expr) >= 2 and isinstance(expr[1], str), f"bad Ref {expr!r}")
        name = expr[1]
        if name not in known_defs:
            raise MLTTError(f"unknown Ref target {name!r}")
        term: Any = ("Const", name)
        for arg in expr[2:]:
            term = ("App", term, to_mltt(arg, ctx, known_defs))
        return term
    raise MLTTError(f"unsupported MLTT head {head!r} in {expr!r}")


def mltt_shift(term: Any, delta: int, cutoff: int = 0) -> Any:
    tag = term[0]
    if tag == "Var":
        return ("Var", term[1] + delta) if term[1] >= cutoff else term
    if tag in ("Const", "Sort"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (tag, mltt_shift(term[1], delta, cutoff), mltt_shift(term[2], delta, cutoff + 1))
    if tag == "BareLam":
        return ("BareLam", mltt_shift(term[1], delta, cutoff + 1))
    return (tag,) + tuple(mltt_shift(x, delta, cutoff) for x in term[1:])


def mltt_subst(term: Any, target: int, repl: Any) -> Any:
    tag = term[0]
    if tag == "Var":
        if term[1] == target:
            return repl
        if term[1] > target:
            return ("Var", term[1] - 1)
        return term
    if tag in ("Const", "Sort"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (
            tag,
            mltt_subst(term[1], target, repl),
            mltt_subst(term[2], target + 1, mltt_shift(repl, 1)),
        )
    if tag == "BareLam":
        return ("BareLam", mltt_subst(term[1], target + 1, mltt_shift(repl, 1)))
    return (tag,) + tuple(mltt_subst(x, target, repl) for x in term[1:])


class IntensionalMLTT:
    """Minimal strict intensional MLTT checker with J only (no UIP/K/FunExt/Choice)."""

    def __init__(self) -> None:
        self.defs: dict[str, tuple[Any, Any | None]] = {}

    def add_def(self, name: str, ty: Any, body: Any | None) -> None:
        self.check_sort((), ty)
        if body is not None:
            self.check_term((), body, ty)
        self.defs[name] = (ty, body)

    def whnf(self, term: Any, unfold: bool = True) -> Any:
        while True:
            tag = term[0]
            if tag == "Const" and unfold:
                entry = self.defs.get(term[1])
                if entry is not None and entry[1] is not None:
                    term = entry[1]
                    continue
                return term
            if tag == "App":
                f = self.whnf(term[1], unfold=unfold)
                if f[0] == "BareLam":
                    term = mltt_subst(f[1], 0, term[2])
                    continue
                if f[0] == "Lam":
                    term = mltt_subst(f[2], 0, term[2])
                    continue
                return ("App", f, term[2])
            if tag == "Fst":
                p = self.whnf(term[1], unfold=unfold)
                if p[0] == "Pair":
                    term = p[1]
                    continue
                return ("Fst", p)
            if tag == "Snd":
                p = self.whnf(term[1], unfold=unfold)
                if p[0] == "Pair":
                    term = p[2]
                    continue
                return ("Snd", p)
            if tag == "J":
                # Strict intensional J-iota: reduces ONLY on Refl!
                path = self.whnf(term[6], unfold=unfold)
                if path[0] == "Refl":
                    term = term[4]
                    continue
                return ("J", term[1], term[2], term[3], term[4], term[5], path)
            return term

    NEUTRAL_HEADS = frozenset({"Var", "Const", "App", "Fst", "Snd", "J"})

    def conv(self, a: Any, b: Any, subtype: bool = False) -> bool:
        if a == b:
            return True
        wa = self.whnf(a, unfold=False)
        wb = self.whnf(b, unfold=False)
        if wa == wb:
            return True
        if wa[0] == "Const" and wb[0] == "Const" and wa[1] == wb[1]:
            return True
        if wa[0] == "App" and wb[0] == "App":
            if self.conv(wa[1], wb[1], False) and self.conv(wa[2], wb[2], False):
                return True
        wa = self.whnf(a, unfold=True)
        wb = self.whnf(b, unfold=True)
        if wa == wb:
            return True
        ta, tb = wa[0], wb[0]
        if ta in ("Lam", "BareLam") and tb in ("Lam", "BareLam"):
            ba = wa[2] if ta == "Lam" else wa[1]
            bb = wb[2] if tb == "Lam" else wb[1]
            return self.conv(ba, bb, False)
        if ta in ("Lam", "BareLam") and tb in self.NEUTRAL_HEADS:
            ba = wa[2] if ta == "Lam" else wa[1]
            return self.conv(ba, ("App", mltt_shift(wb, 1), ("Var", 0)), False)
        if tb in ("Lam", "BareLam") and ta in self.NEUTRAL_HEADS:
            bb = wb[2] if tb == "Lam" else wb[1]
            return self.conv(("App", mltt_shift(wa, 1), ("Var", 0)), bb, False)
        if ta in ("Var", "Const") or tb in ("Var", "Const"):
            return wa == wb
        if ta == "Sort" and tb == "Sort":
            return wa[1] <= wb[1] if subtype else wa[1] == wb[1]
        if ta == "Pi" and tb == "Pi":
            return self.conv(wa[1], wb[1], False) and self.conv(wa[2], wb[2], subtype)
        if ta == "Sigma" and tb == "Sigma":
            return self.conv(wa[1], wb[1], subtype) and self.conv(wa[2], wb[2], subtype)
        if ta != tb or len(wa) != len(wb):
            return False
        return all(self.conv(x, y, False) for x, y in zip(wa[1:], wb[1:]))

    def check_j_motive(self, ctx: tuple[Any, ...], A: Any, x: Any, motive: Any) -> None:
        id_xz = ("Id", mltt_shift(A, 1), mltt_shift(x, 1), ("Var", 0))
        if motive[0] in ("Lam", "BareLam"):
            if motive[0] == "Lam":
                self.check_sort(ctx, motive[1])
                if not self.conv(motive[1], A, False):
                    raise MLTTError(f"J motive first domain mismatch: {motive[1]!r} vs {A!r}")
                body1 = motive[2]
            else:
                body1 = motive[1]
            ctx1 = ctx + (A,)
            if body1[0] in ("Lam", "BareLam"):
                if body1[0] == "Lam":
                    self.check_sort(ctx1, body1[1])
                    if not self.conv(body1[1], id_xz, False):
                        raise MLTTError(f"J motive path domain mismatch: {body1[1]!r} vs {id_xz!r}")
                    body2 = body1[2]
                else:
                    body2 = body1[1]
                self.check_sort(ctx1 + (id_xz,), body2)
                return
            m2 = self.whnf(self.infer(ctx1, body1))
            if m2[0] != "Pi" or not self.conv(m2[1], id_xz, False) or self.whnf(m2[2])[0] != "Sort":
                raise MLTTError(f"J motive inner type mismatch: {m2!r}")
            return
        m_ty = self.whnf(self.infer(ctx, motive))
        if m_ty[0] != "Pi" or not self.conv(m_ty[1], A, False):
            raise MLTTError(f"J motive domain mismatch: {m_ty!r} vs {A!r}")
        m2 = self.whnf(m_ty[2])
        if m2[0] != "Pi" or not self.conv(m2[1], id_xz, False):
            raise MLTTError(f"J motive path domain mismatch: {m2!r} vs {id_xz!r}")
        if self.whnf(m2[2])[0] != "Sort":
            raise MLTTError(f"J motive codomain must be a Sort, got {m2[2]!r}")

    def check_sort(self, ctx: tuple[Any, ...], ty: Any) -> int:
        u = self.whnf(self.infer(ctx, ty))
        if u[0] != "Sort":
            raise MLTTError(f"expected a Sort for type {ty!r}, inferred {u!r}")
        return u[1]

    def ctx_lookup(self, ctx: tuple[Any, ...], idx: int) -> Any:
        if idx < 0 or idx >= len(ctx):
            raise MLTTError(f"variable index {idx} out of range for ctx len {len(ctx)}")
        return mltt_shift(ctx[len(ctx) - 1 - idx], idx + 1)

    def infer(self, ctx: tuple[Any, ...], term: Any) -> Any:
        tag = term[0]
        if tag == "Sort":
            return ("Sort", term[1] + 1)
        if tag == "Var":
            return self.ctx_lookup(ctx, term[1])
        if tag == "Const":
            if term[1] not in self.defs:
                raise MLTTError(f"unknown constant {term[1]!r}")
            return self.defs[term[1]][0]
        if tag in ("Pi", "Sigma"):
            i = self.check_sort(ctx, term[1])
            j = self.check_sort(ctx + (term[1],), term[2])
            return ("Sort", max(i, j))
        if tag == "Id":
            i = self.check_sort(ctx, term[1])
            self.check_term(ctx, term[2], term[1])
            self.check_term(ctx, term[3], term[1])
            return ("Sort", i)
        if tag == "Refl":
            a = self.infer(ctx, term[1])
            return ("Id", a, term[1], term[1])
        if tag == "Lam":
            self.check_sort(ctx, term[1])
            cod = self.infer(ctx + (term[1],), term[2])
            return ("Pi", term[1], cod)
        if tag == "BareLam":
            raise MLTTError("cannot infer type of unannotated lambda")
        if tag == "App":
            ft = self.whnf(self.infer(ctx, term[1]))
            if ft[0] != "Pi":
                raise MLTTError(f"applying non-function of type {ft!r}")
            self.check_term(ctx, term[2], ft[1])
            return mltt_subst(ft[2], 0, term[2])
        if tag == "Fst":
            pt = self.whnf(self.infer(ctx, term[1]))
            if pt[0] != "Sigma":
                raise MLTTError(f"Fst of non-Sigma {pt!r}")
            return pt[1]
        if tag == "Snd":
            pt = self.whnf(self.infer(ctx, term[1]))
            if pt[0] != "Sigma":
                raise MLTTError(f"Snd of non-Sigma {pt!r}")
            return mltt_subst(pt[2], 0, ("Fst", term[1]))
        if tag == "J":
            _, A, x, motive, d, y, p = term
            self.check_sort(ctx, A)
            self.check_term(ctx, x, A)
            self.check_j_motive(ctx, A, x, motive)
            base_ty = ("App", ("App", motive, x), ("Refl", x))
            self.check_term(ctx, d, base_ty)
            self.check_term(ctx, y, A)
            self.check_term(ctx, p, ("Id", A, x, y))
            return ("App", ("App", motive, y), p)
        raise MLTTError(f"cannot infer {term!r}")

    def check_term(self, ctx: tuple[Any, ...], term: Any, expected: Any) -> None:
        exp = self.whnf(expected)
        if term[0] == "BareLam":
            if exp[0] != "Pi":
                raise MLTTError(f"lambda checked against non-Pi {exp!r}")
            self.check_term(ctx + (exp[1],), term[1], exp[2])
            return
        if term[0] == "Lam":
            if exp[0] != "Pi":
                raise MLTTError(f"annotated lambda checked against non-Pi {exp!r}")
            self.check_sort(ctx, term[1])
            if not self.conv(term[1], exp[1], False):
                raise MLTTError(f"lambda annotation mismatch: {term[1]!r} vs {exp[1]!r}")
            self.check_term(ctx + (exp[1],), term[2], exp[2])
            return
        if term[0] == "Pair":
            if exp[0] != "Sigma":
                raise MLTTError(f"Pair checked against non-Sigma {exp!r}")
            self.check_term(ctx, term[1], exp[1])
            self.check_term(ctx, term[2], mltt_subst(exp[2], 0, term[1]))
            return
        if term[0] == "Refl":
            if exp[0] != "Id":
                raise MLTTError(f"Refl checked against non-Id {exp!r}")
            self.check_term(ctx, term[1], exp[1])
            if not (self.conv(term[1], exp[2], False) and self.conv(term[1], exp[3], False)):
                raise MLTTError(f"Refl endpoints mismatch: {term[1]!r} vs ({exp[2]!r}, {exp[3]!r})")
            return
        inferred = self.infer(ctx, term)
        if not self.conv(inferred, expected, subtype=True):
            raise MLTTError(f"type mismatch:\n  inferred: {inferred!r}\n  expected: {expected!r}")


def load_definition_map(path: Path) -> list[tuple[str, Any, Any]]:
    forms = parse_sexps(path.read_text())
    defs: list[tuple[str, Any, Any]] = []
    for form in forms:
        if isinstance(form, tuple) and len(form) == 3 and form[0] == ":":
            name, decl = form[1], form[2]
            if isinstance(name, str) and isinstance(decl, tuple) and len(decl) == 3 and decl[0] == "Definition":
                defs.append((name, decl[1], decl[2]))
    return defs


def verify_set_laws_independently() -> None:
    mltt = IntensionalMLTT()
    known: set[str] = set()

    # Load prerequisite pure-MLTT definitions directly from library files on disk.
    for lib_path, wanted in (
        (IDENTITY_LIB, {"cong", "sym", "trans"}),
        (SET_READING, {"Subsingleton"}),
        (HEDBERG_LIB, {"UIP"}),
    ):
        for name, ty_s, body_s in load_definition_map(lib_path):
            if name in wanted:
                ty = to_mltt(ty_s, (), known)
                body = to_mltt(body_s, (), known)
                mltt.add_def(name, ty, body)
                known.add(name)

    set_laws_defs = load_definition_map(SET_LAWS)
    expected_pure_defs = [
        "Section",
        "Respects",
        "Factors",
        "Descent",
        "Quotient",
        "split-quotient",
        "Squash",
        "squash-by-quotient",
        "transport",
        "apd",
        "transport-const",
        "DependentRespects",
        "DependentFactors",
        "DependentDescent",
        "DependentQuotient",
        "split-quotient-dependent",
        "dependent-descent-unique",
        "dependent-factors-respects",
        "factors-respects",
        "quotient-from-dependent",
        "DependentSquash",
        "dependent-squash-by-quotient",
        "sigma-eq",
        "sigma-snd-eq",
        "transport-trans",
        "transport-align",
        "sigma-transport-eq",
        "quotient-factors-id-from",
        "quotient-factors-id",
        "section-of-descent",
        "section-by-representatives",
        "quotient-dependent-by-uip-at",
        "quotient-dependent-by-uip-graph",
        "quotient-dependent-by-uip",
    ]
    found_names = [n for n, _, _ in set_laws_defs]
    for nm in expected_pure_defs:
        check(nm in found_names, f"lib/relay_set_laws.metta defines {nm}")

    checked_count = 0
    for name, ty_s, body_s in set_laws_defs:
        if name in ("Decides", "classical-at"):
            continue  # Uses Inductive Decision/Void outside pure J-fragment
        ty = to_mltt(ty_s, (), known)
        body = to_mltt(body_s, (), known)
        mltt.add_def(name, ty, body)
        known.add(name)
        checked_count += 1
        check(name in mltt.defs, f"independent intensional MLTT checked {name}")
    check_eq(checked_count, len(expected_pure_defs), "all pure-J set-laws definitions independently verified")

    # Verify split-quotient-dependent (and all its transitive dependencies) never references UIP,
    # whereas quotient-dependent-by-uip genuinely uses local UIP.
    def collect_consts(term: Any, acc: set[str]) -> None:
        if not isinstance(term, tuple) or not term:
            return
        if term[0] == "Const":
            acc.add(term[1])
            return
        for child in term[1:]:
            collect_consts(child, acc)

    def transitive_consts(root_name: str) -> set[str]:
        seen: set[str] = set()
        stack = [root_name]
        while stack:
            nm = stack.pop()
            if nm in seen or nm not in mltt.defs:
                continue
            seen.add(nm)
            ty, body = mltt.defs[nm]
            refs: set[str] = set()
            collect_consts(ty, refs)
            if body is not None:
                collect_consts(body, refs)
            for r in refs:
                if r not in seen:
                    stack.append(r)
        return seen

    split_deps = transitive_consts("split-quotient-dependent")
    check("UIP" not in split_deps, f"split-quotient-dependent must remain UIP-free, found {split_deps!r}")
    uip_deps = transitive_consts("quotient-dependent-by-uip")
    check("UIP" in uip_deps, "quotient-dependent-by-uip references local UIP")
    check("Section" not in uip_deps, f"quotient-dependent-by-uip must not depend on Section, found {uip_deps!r}")

    # Positive kernel self-checks (eta substitutivity on Var and App, Refl checking on Pair, BareLam J motive).
    positive_kernel_cases: list[tuple[str, str, str]] = [
        (
            "eta-on-var",
            "(Pi A (Sort 0) (Pi f (Pi x A A) (Id (Pi x A A) f (fn x A (App f x)))))",
            "(fn A (Sort 0) (fn f (Pi x A A) (Refl f)))",
        ),
        (
            "eta-on-app",
            "(Pi A (Sort 0) (Pi g (Pi x A (Pi y A A)) (Pi a A (Id (Pi y A A) (App g a) (fn y A (App (App g a) y))))))",
            "(fn A (Sort 0) (fn g (Pi x A (Pi y A A)) (fn a A (Refl (App g a)))))",
        ),
        (
            "refl-checks-pair",
            "(Pi A (Sort 0) (Pi a A (Id (Sigma x A A) (Pair a a) (Pair a a))))",
            "(fn A (fn a (Refl (Pair a a))))",
        ),
        (
            "bare-lam-j-motive",
            "(Pi A (Sort 0) (Pi B (Pi a A (Sort 0)) (Pi x A (Pi y A (Pi p (Id A x y) (Pi u (App B x) (App B y)))))))",
            "(fn A (fn B (fn x (fn y (fn p (fn u (J A x (fn z (fn h (App B z))) u y p)))))))",
        ),
    ]
    for tag, ty_src, body_src in positive_kernel_cases:
        ty_ast = to_mltt(parse_sexps(ty_src)[0], (), known)
        body_ast = to_mltt(parse_sexps(body_src)[0], (), known)
        mltt.check_sort((), ty_ast)
        mltt.check_term((), body_ast, ty_ast)
        check(True, f"independent MLTT oracle accepts {tag}")

    # Negative controls on the independent MLTT kernel (proving no UIP, K, FunExt, ill-typed Lam annotations, or sloppy descent).
    negative_cases: list[tuple[str, str, str]] = [
        (
            "no-global-UIP",
            "(Pi A (Sort 0) (Pi x A (Pi y A (Pi p (Id A x y) (Pi q (Id A x y) (Id (Id A x y) p q))))))",
            "(fn A (fn x (fn y (fn p (fn q (Refl p))))))",
        ),
        (
            "no-axiom-K",
            "(Pi A (Sort 0) (Pi x A (Pi P (Pi l (Id A x x) (Sort 0)) (Pi d (App P (Refl x)) (Pi p (Id A x x) (App P p))))))",
            "(fn A (fn x (fn P (fn d (fn p d)))))",
        ),
        (
            "no-funext",
            "(Pi A (Sort 0) (Pi B (Pi x A (Sort 0)) (Pi f (Pi x A (App B x)) (Pi g (Pi x A (App B x)) (Pi h (Pi x A (Id (App B x) (App f x) (App g x))) (Id (Pi x A (App B x)) f g))))))",
            "(fn A (fn B (fn f (fn g (fn h (Refl f))))))",
        ),
        (
            "no-ill-typed-lam-ann-fst",
            "(Pi A (Sort 0) (Pi x A A))",
            "(fn A (Sort 0) (fn x (Fst (Pair A (App (Sort 0) (Sort 0)))) x))",
        ),
        (
            "no-ill-typed-lam-ann-j",
            "(Pi A (Sort 0) (Pi B (Sort 0) (Pi x A A)))",
            "(fn A (Sort 0) (fn B (Sort 0) (fn x (J (Sort 99) (Sort 0) (Sort 0) A (Sort 1) (Refl (App (Sort 0) (Sort 0)))) x)))",
        ),
        (
            "no-ill-typed-lam-ann-selfapp",
            "(Pi A (Sort 0) (Pi a A (Pi x A A)))",
            "(fn A (Sort 0) (fn a A (fn x (Fst (Pair A (App a a))) x)))",
        ),
        (
            "no-untransported-dependent-g",
            "(Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Pi s (Ref Section X Q project) (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x))) (Pi y Q (App B y))))))))",
            "(fn X (fn Q (fn project (fn s (fn B (fn f (fn y (App f (App (Fst s) y)))))))))",
        ),
        (
            "no-wrong-direction-transport",
            "(Pi A (Sort 0) (Pi B (Pi a A (Sort 0)) (Pi x A (Pi y A (Pi p (Id A x y) (Pi u (App B y) (App B x)))))))",
            "(fn A (fn B (fn x (fn y (fn p (fn u (Ref transport A B y x p u)))))))",
        ),
        (
            "no-unrestricted-squash-elim",
            "(Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S) (Pi mere (Ref Subsingleton S) (Pi B (Pi y S (Sort 0)) (Pi f (Pi x X (App B (App hide x))) (Ref DependentRespects X S hide B f)))))))",
            "(fn X (fn S (fn hide (fn mere (fn B (fn f (fn x (fn y (fn same (Refl (App f y)))))))))))",
        ),
        (
            "no-global-choice-section",
            "(Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Ref Section X Q project))))",
            "(fn X (fn Q (fn project (Pair (fn y y) (fn y (Refl y))))))",
        ),
    ]
    for tag, ty_src, body_src in negative_cases:
        ty_ast = to_mltt(parse_sexps(ty_src)[0], (), known)
        body_ast = to_mltt(parse_sexps(body_src)[0], (), known)
        mltt.check_sort((), ty_ast)
        rejected = False
        try:
            mltt.check_term((), body_ast, ty_ast)
        except MLTTError:
            rejected = True
        check(rejected, f"independent MLTT oracle must reject {tag}")

    # Programmatic AST mutations of parsed definitions from lib/relay_set_laws.metta.
    def unwrap_lams(term: Any, count: int) -> tuple[list[tuple[str, Any | None]], Any]:
        binders: list[tuple[str, Any | None]] = []
        cur = term
        for _ in range(count):
            if cur[0] == "BareLam":
                binders.append(("BareLam", None))
                cur = cur[1]
            elif cur[0] == "Lam":
                binders.append(("Lam", cur[1]))
                cur = cur[2]
            else:
                raise CheckFailure(f"expected lambda wrapper, got {cur!r}")
        return binders, cur

    def rewrap_lams(binders: list[tuple[str, Any | None]], body: Any) -> Any:
        cur = body
        for kind, dom in reversed(binders):
            cur = ("BareLam", cur) if kind == "BareLam" else ("Lam", dom, cur)
        return cur

    # Mutation 1: drop transport in split-quotient-dependent's constructed g.
    sq_ty, sq_body = mltt.defs["split-quotient-dependent"]
    check(sq_body is not None, "split-quotient-dependent has body")
    sq_b, sq_pair = unwrap_lams(sq_body, 7)
    check_eq(sq_pair[0], "Pair", "split-quotient-dependent body is Pair(g, Pair(law, unique))")
    mut_g = ("BareLam", ("App", ("Var", 2), ("App", ("Fst", ("Var", 4)), ("Var", 0))))
    mut_sq_drop_transport = rewrap_lams(sq_b, ("Pair", mut_g, sq_pair[2]))
    rejected_mut1 = False
    try:
        mltt.check_term((), mut_sq_drop_transport, sq_ty)
    except MLTTError:
        rejected_mut1 = True
    check(rejected_mut1, "mutated split-quotient-dependent (dropped transport in g) must be rejected")

    # Mutation 2: swap endpoints x and y in apd's J elimination.
    apd_ty, apd_body = mltt.defs["apd"]
    check(apd_body is not None, "apd has body")
    apd_b, apd_j = unwrap_lams(apd_body, 6)
    check_eq(apd_j[0], "J", "apd body is J")
    mut_apd_swap = rewrap_lams(apd_b, ("J", apd_j[1], apd_j[5], apd_j[3], apd_j[4], apd_j[2], apd_j[6]))
    rejected_mut2 = False
    try:
        mltt.check_term((), mut_apd_swap, apd_ty)
    except MLTTError:
        rejected_mut2 = True
    check(rejected_mut2, "mutated apd (swapped endpoints in J) must be rejected")

    # Mutation 3: replace uniqueness proof in split-quotient-dependent with Refl.
    sq_inner = sq_pair[2]
    check_eq(sq_inner[0], "Pair", "split-quotient-dependent inner Pair(law, unique)")
    mut_uniq = ("BareLam", ("BareLam", ("BareLam", ("Refl", ("App", ("Var", 2), ("Var", 0))))))
    mut_sq_bad_uniq = rewrap_lams(sq_b, ("Pair", sq_pair[1], ("Pair", sq_inner[1], mut_uniq)))
    rejected_mut3 = False
    try:
        mltt.check_term((), mut_sq_bad_uniq, sq_ty)
    except MLTTError:
        rejected_mut3 = True
    check(rejected_mut3, "mutated split-quotient-dependent (Refl uniqueness) must be rejected")

    # Mutation 4: drop transport in quotient-dependent-by-uip-at's constructed g.
    uq_ty, uq_body = mltt.defs["quotient-dependent-by-uip-at"]
    check(uq_body is not None, "quotient-dependent-by-uip-at has body")
    uq_b, uq_pair = unwrap_lams(uq_body, 8)
    check_eq(uq_pair[0], "Pair", "quotient-dependent-by-uip-at body is Pair(g, Pair(law, unique))")
    mut_uq_g = ("BareLam", ("Snd", ("App", ("Fst", ("Var", 2)), ("Var", 0))))
    mut_uq_drop_transport = rewrap_lams(uq_b, ("Pair", mut_uq_g, uq_pair[2]))
    rejected_mut4 = False
    try:
        mltt.check_term((), mut_uq_drop_transport, uq_ty)
    except MLTTError:
        rejected_mut4 = True
    check(rejected_mut4, "mutated quotient-dependent-by-uip-at (dropped transport in g) must be rejected")

    # Mutation 5: replace transport-align inside sigma-transport-eq with Refl(lhs) (same fiber B y, drops local UIP).
    st_ty, st_body = mltt.defs["sigma-transport-eq"]
    check(st_body is not None, "sigma-transport-eq has body")
    st_b, st_app = unwrap_lams(st_body, 9)
    # st_app is (((((((Const trans) (B y)) lhs) mid) rhs) align_step) rest_step)
    check_eq(st_app[0], "App", "sigma-transport-eq body is outer trans App")
    st_prefix = st_app[1]
    check_eq(st_prefix[0], "App", "sigma-transport-eq prefix applies align step")
    st_lhs = st_prefix[1][1][1][2]  # transport A B (Fst u) y alpha (Snd u) : B y
    mut_st_no_uip = rewrap_lams(st_b, ("App", ("App", st_prefix[1], ("Refl", st_lhs)), st_app[2]))
    mut5_err = ""
    try:
        mltt.check_term((), mut_st_no_uip, st_ty)
    except MLTTError as exc:
        mut5_err = str(exc)
    check("Refl endpoints mismatch" in mut5_err, f"mutated sigma-transport-eq must fail on path endpoints, got: {mut5_err!r}")


# ---------------------------------------------------------------------------
# Section 1: Verify Standalone examples/relay/observations/dependent_descent.metta
# ---------------------------------------------------------------------------

def section_dict(row: Any, expected_head: str) -> dict[str, tuple[Any, ...]]:
    check(isinstance(row, tuple) and len(row) >= 2 and row[0] == expected_head, f"expected {expected_head}, got {row!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in row[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 2 and isinstance(entry[0], str), f"bad entry {entry!r}")
        key = entry[0]
        check(key not in out, f"duplicate key {key} in {expected_head}")
        out[key] = entry[1:]
    return out


def verify_example_file(binary: Path) -> None:
    rows = run_relay_file(binary, EXAMPLE, expected_unit_lines=8)
    check_eq(len(rows), 6, "dependent_descent.metta emits 6 observation sections")

    # Section 1: VaryingFamilySection
    s1 = section_dict(rows[0], "VaryingFamilySection")
    check_eq(
        set(s1.keys()),
        {
            "LevelsSplit", "LevelsSpec", "LevelsNondep", "LevelsConverse",
            "LevelsUnique", "LevelsSquash",
            "AtZero", "AtTwoLeft", "AtTwoRight", "AtThree",
            "FactorsTyped", "FactorAtRight", "UniqueTyped", "UniqueAtTwo",
            "BranchNonConvertible", "BranchUniqueTyped",
            "BranchAtTwoLeft", "BranchAtTwoRight", "BranchUniqueAtTwo",
            "NondepBridge",
        },
        "VaryingFamilySection exact key set",
    )
    check_eq(s1["LevelsSplit"], ("Requires",), "split-quotient-dependent level check succeeds")
    check_eq(s1["LevelsSpec"], (("Levels", 0, 0, 0),), "split-quotient-dependent stays strictly at Levels 0 0 0")
    check_eq(s1["LevelsNondep"], (("Levels", 0, 0, 0),), "quotient-from-dependent stays at Levels 0 0 0")
    check_eq(s1["LevelsConverse"], (("Levels", 0, 0, 0),), "dependent-factors-respects stays at Levels 0 0 0")
    check_eq(s1["LevelsUnique"], (("Levels", 0, 0, 0),), "dependent-descent-unique stays at Levels 0 0 0")
    check_eq(s1["LevelsSquash"], (("Levels", 0, 0, 0),), "dependent-squash-by-quotient stays at Levels 0 0 0")
    check_eq(s1["AtZero"], (("Normal", ("vectors::Vec", "Nat", "zero"), ("vectors::Nil", "Nat")),), "g(0) : Vec Nat 0")
    v2_norm = ("Normal", ("vectors::Vec", "Nat", nat_sexp(2)), vec_nat_countdown_sexp(2))
    v3_norm = ("Normal", ("vectors::Vec", "Nat", nat_sexp(3)), vec_nat_countdown_sexp(3))
    check_eq(s1["AtTwoLeft"], (v2_norm,), "g-left(2) : Vec Nat 2")
    check_eq(s1["AtTwoRight"], (v2_norm,), "g-right(2) : Vec Nat 2")
    check_eq(s1["AtThree"], (v3_norm,), "g-left(3) : Vec Nat 3")
    check_eq(s1["FactorsTyped"], ("Typed",), "DependentFactors universally typed")
    check_eq(s1["FactorAtRight"], (("Refl", vec_nat_countdown_sexp(2)),), "FactorAtRight reduces to Refl")
    check_eq(s1["UniqueTyped"], ("Typed",), "dependent-descent-unique universally typed")
    check_eq(s1["UniqueAtTwo"], (("Refl", vec_nat_countdown_sexp(2)),), "UniqueAtTwo reduces to Refl")
    check_eq(len(s1["BranchNonConvertible"]), 1, "BranchNonConvertible has 1 result")
    check(
        isinstance(s1["BranchNonConvertible"][0], tuple)
        and s1["BranchNonConvertible"][0][:2] == ("Rejected", "not-convertible"),
        f"two sections on branching observer are genuinely not convertible: {s1['BranchNonConvertible']!r}",
    )
    check_eq(s1["BranchUniqueTyped"], ("Typed",), "pointwise uniqueness of non-convertible branches is Typed")
    check_eq(s1["BranchAtTwoLeft"], (v2_norm,), "branching left(2)")
    check_eq(s1["BranchAtTwoRight"], (v2_norm,), "branching right(2)")
    check_eq(s1["BranchUniqueAtTwo"], (("Refl", vec_nat_countdown_sexp(2)),), "branching unique(2)")
    check_eq(
        s1["NondepBridge"],
        (("Normal", "Nat", nat_sexp(2)), ("Normal", "Nat", nat_sexp(2))),
        "nondependent Quotient recovered via quotient-from-dependent",
    )

    # Section 2: NonReflSection
    s2 = section_dict(rows[1], "NonReflSection")
    check_eq(
        set(s2.keys()),
        {"DescentTyped", "UniqueTyped", "SumThree", "SumOne", "FactorConcrete", "UniqueConcrete"},
        "NonReflSection exact key set",
    )
    check_eq(s2["DescentTyped"], ("Typed",), "non-Refl unpack-pack descent universally typed")
    check_eq(s2["UniqueTyped"], ("Typed",), "non-Refl unpack-pack uniqueness universally typed")
    check_eq(
        s2["SumThree"],
        (("Normal", ("vectors::Vec", "Bool", nat_sexp(3)), vec_bool_true_sexp(3)),),
        "non-Refl descent on [2, 1] produces Vec Bool 3",
    )
    check_eq(
        s2["SumOne"],
        (("Normal", ("vectors::Vec", "Bool", nat_sexp(1)), vec_bool_true_sexp(1)),),
        "non-Refl descent on [1, 0] produces Vec Bool 1",
    )
    check_eq(s2["FactorConcrete"], (("Refl", vec_bool_true_sexp(2)),), "non-Refl concrete factorization reduces to Refl")
    check_eq(s2["UniqueConcrete"], (("Refl", vec_bool_true_sexp(2)),), "non-Refl concrete uniqueness reduces to Refl")

    # Section 3: MembershipSection
    s3 = section_dict(rows[2], "MembershipSection")
    check_eq(
        set(s3.keys()),
        {
            "RecordedIsEl", "FinIsEl", "MemWitnessVal", "MemReconstruct",
            "TopElZero", "TopElTwo", "TopElElem", "TopElUnique",
            "DepSquashNonConstant", "DepSquashTyped", "DepSquashVal",
        },
        "MembershipSection exact key set",
    )
    check_eq(s3["RecordedIsEl"], (("Equal", ("Pi", "Nat", ("Sort", 1))),), "RecordedFin == El Nat Recorded")
    check_eq(s3["FinIsEl"], (("Equal", ("Pi", "Nat", ("Sort", 1))),), "Fin == El Nat InOrd")
    check_eq(s3["MemWitnessVal"], (("Normal", "vectors::End", "vectors::end"),), "descended membership witness at 2 < 3")
    check_eq(s3["MemReconstruct"], (("Refl", ("Pair", nat_sexp(2), "vectors::end")),), "the (elem i) (g i) == i")
    check_eq(len(s3["TopElZero"]), 1, "TopElZero has 1 result")
    check(
        isinstance(s3["TopElZero"][0], tuple)
        and len(s3["TopElZero"][0]) == 3
        and s3["TopElZero"][0][0] == "Normal"
        and isinstance(s3["TopElZero"][0][1], tuple)
        and s3["TopElZero"][0][1][:2] == ("Sigma", "Nat")
        and s3["TopElZero"][0][2] == ("Pair", "zero", "vectors::end"),
        f"TopElZero shape/value mismatch: {s3['TopElZero']!r}",
    )
    check_eq(len(s3["TopElTwo"]), 1, "TopElTwo has 1 result")
    check(
        isinstance(s3["TopElTwo"][0], tuple)
        and len(s3["TopElTwo"][0]) == 3
        and s3["TopElTwo"][0][0] == "Normal"
        and isinstance(s3["TopElTwo"][0][1], tuple)
        and s3["TopElTwo"][0][1][:2] == ("Sigma", "Nat")
        and s3["TopElTwo"][0][1] != s3["TopElZero"][0][1]
        and s3["TopElTwo"][0][2] == ("Pair", nat_sexp(2), "vectors::end"),
        f"TopElTwo shape/value mismatch: {s3['TopElTwo']!r}",
    )
    check_eq(s3["TopElElem"], (("Refl", nat_sexp(2)),), "elem (top-el 2) == 2")
    check_eq(s3["TopElUnique"], (("Refl", ("Pair", nat_sexp(2), "vectors::end")),), "top-el section independence")
    check_eq(len(s3["DepSquashNonConstant"]), 1, "DepSquashNonConstant has 1 result")
    check(
        isinstance(s3["DepSquashNonConstant"][0], tuple)
        and s3["DepSquashNonConstant"][0][:2] == ("Rejected", "not-convertible"),
        f"EndSubFamily must not be convertible to a constant family: {s3['DepSquashNonConstant']!r}",
    )
    check_eq(s3["DepSquashTyped"], ("Typed",), "DependentSquash elimination into non-constant subsingleton family is Typed")
    check_eq(s3["DepSquashVal"], (("Normal", "vectors::End", "vectors::end"),), "DependentSquash normal value")

    # Section 4: RefusalObserverSection
    s4 = section_dict(rows[3], "RefusalObserverSection")
    check_eq(
        set(s4.keys()),
        {
            "BreaksRespectsTyped", "NoFactorTyped", "SquashUnrestrictedBlocked",
            "SameFiberControlOk", "SameFiberTagRejected",
        },
        "RefusalObserverSection exact key set",
    )
    check_eq(s4["BreaksRespectsTyped"], ("Typed",), "tagged-vec breaks DependentRespects -> Void")
    check_eq(s4["NoFactorTyped"], ("Typed",), "tagged-vec cannot factor through any g -> Void")
    check_eq(s4["SquashUnrestrictedBlocked"], ("Typed",), "unrestricted squash elim into Vec Label 1 -> Void")
    check_eq(s4["SameFiberControlOk"], ("Checked",), "same-fiber concrete Refl succeeds for tag-independent marked-countdown")
    check_eq(len(s4["SameFiberTagRejected"]), 1, "SameFiberTagRejected has 1 result")
    check(
        isinstance(s4["SameFiberTagRejected"][0], tuple)
        and s4["SameFiberTagRejected"][0][:2] == ("Rejected", "endpoints"),
        f"SameFiberTagRejected must reject endpoints (left != right): {s4['SameFiberTagRejected']!r}",
    )

    # Section 5: NeighboursSection
    s5 = section_dict(rows[4], "NeighboursSection")
    expected_rejections = {
        "WrongTransportEndpoint": "endpoints",
        "WrongTransportFiber": "type-mismatch",
        "WrongApdEndpoint": "endpoints",
        "WrongRespectsNoTransport": "type-mismatch",
        "WrongRespectsReflRight": "endpoints",
        "WrongTransportDirection": "type-mismatch",
        "NonReflSectionNotRefl": "endpoints",
        "WrongSection": "endpoints",
        "WrongFamilyRegion": "type-mismatch",
        "WrongBelowRegion": "type-mismatch",
        "WrongSquashSubsingleton": "endpoints",
        "NoGlobalUIP": "endpoints",
        "NoAxiomK": "type-mismatch",
    }
    check_eq(
        set(s5.keys()),
        set(expected_rejections.keys()) | {"WrongMembershipBoundary", "ProofRelevantRecords"},
        "NeighboursSection exact key set",
    )
    for key, reason in expected_rejections.items():
        check_eq(len(s5[key]), 1, f"NeighboursSection.{key} has 1 result")
        val = s5[key][0]
        check(
            isinstance(val, tuple) and len(val) >= 2 and val[0] == "Rejected" and val[1] == reason,
            f"NeighboursSection.{key} expected Rejected {reason}, got {val!r}",
        )
    check_eq(len(s5["WrongMembershipBoundary"]), 2, "two WrongMembershipBoundary cases")
    for idx, val in enumerate(s5["WrongMembershipBoundary"]):
        check(
            isinstance(val, tuple) and val[:2] == ("Rejected", "type-mismatch"),
            f"WrongMembershipBoundary[{idx}] expected Rejected type-mismatch, got {val!r}",
        )
    rec_res = s5["ProofRelevantRecords"]
    check_eq(len(rec_res), 3, "ProofRelevantRecords has 3 entries")
    check_eq(rec_res[0], "Typed", "rec-distinguish : Id RecordAtOne rec-first rec-second -> Void is Typed")
    check(
        isinstance(rec_res[1], tuple) and rec_res[1][:2] == ("Rejected", "not-convertible"),
        f"rec-first != rec-second must be Rejected not-convertible, got {rec_res[1]!r}",
    )
    check(
        isinstance(rec_res[2], tuple) and rec_res[2][:2] == ("Rejected", "endpoints"),
        f"Refl rec-first at Id rec-first rec-second must be Rejected endpoints, got {rec_res[2]!r}",
    )

    # Section 6: UipQuotientSection (DependentQuotient from Quotient + local UIP Q)
    s6 = section_dict(rows[5], "UipQuotientSection")
    expected_s6_rejections = {
        "AddZeroNotRefl": "endpoints",
        "WrongProjection": "type-mismatch",
        "WrongProjectionConst": "type-mismatch",
        "WrongLocalUipType": "type-mismatch",
        "WrongLocalUipForged": "endpoints",
        "WrongMissingUip": "type-mismatch",
        "LostCoordSameFiber": "endpoints",
    }
    check_eq(
        set(s6.keys()),
        set(expected_s6_rejections.keys())
        | {
            "UipNatTyped", "UipEndTyped",
            "LevelsUipMain", "LevelsSigmaTransport", "LevelsOpenAgrees",
            "OpenFnTyped", "OpenFactorsTyped", "OpenUniqueTyped", "OpenAgreesTyped",
            "CountdownZero", "CountdownTwo", "CountdownFactor", "CountdownAgrees",
            "BranchNonConvertible", "BranchUniqueTyped", "BranchUniqueAtOne",
            "TopElTwo", "AddZeroTwo", "AddZeroFactor", "AddZeroUnique",
            "LostCoordNoDescent", "LostCoordSameFiberOk",
        },
        "UipQuotientSection exact key set",
    )
    check_eq(s6["UipNatTyped"], ("Typed",), "nat-uip : UIP Nat is Typed")
    check_eq(s6["UipEndTyped"], ("Typed",), "uip-end : UIP End is Typed")
    check_eq(s6["LevelsUipMain"], (("Levels", 0, 0, 0),), "quotient-dependent-by-uip stays at Levels 0 0 0")
    check_eq(s6["LevelsSigmaTransport"], (("Levels", 0, 0, 0),), "sigma-transport-eq stays at Levels 0 0 0")
    check_eq(s6["LevelsOpenAgrees"], (("Levels", 0, 0, 0),), "open-uip-agrees-with-split stays at Levels 0 0 0")
    check_eq(s6["OpenFnTyped"], ("Typed",), "open-uip-descend-fn is Typed")
    check_eq(s6["OpenFactorsTyped"], ("Typed",), "open-uip-factors is Typed")
    check_eq(s6["OpenUniqueTyped"], ("Typed",), "open-uip-unique is Typed")
    check_eq(s6["OpenAgreesTyped"], ("Typed",), "open-uip-agrees-with-split is Typed")
    check_eq(s6["CountdownZero"], (("Normal", ("vectors::Vec", "Nat", "zero"), ("vectors::Nil", "Nat")),), "UIP g(0)")
    check_eq(s6["CountdownTwo"], (v2_norm,), "UIP g(2) : Vec Nat 2")
    v1_sexp = vec_nat_countdown_sexp(1)
    check_eq(s6["CountdownFactor"], (("Refl", v1_sexp),), "UIP CountdownFactor reduces to Refl")
    check_eq(s6["CountdownAgrees"], (("Refl", v1_sexp),), "UIP agrees with split at 1")
    check_eq(len(s6["BranchNonConvertible"]), 1, "UIP BranchNonConvertible has 1 result")
    check(
        isinstance(s6["BranchNonConvertible"][0], tuple)
        and s6["BranchNonConvertible"][0][:2] == ("Rejected", "not-convertible"),
        f"UIP branching descents from two ordinary quotients are not convertible: {s6['BranchNonConvertible']!r}",
    )
    check_eq(s6["BranchUniqueTyped"], ("Typed",), "UIP branching uniqueness is Typed")
    check_eq(s6["BranchUniqueAtOne"], (("Refl", v1_sexp),), "UIP branching uniqueness reduces to Refl at 1")
    check_eq(s6["TopElTwo"], (("Pair", nat_sexp(2), "vectors::end"),), "UIP TopElTwo value")
    check_eq(s6["AddZeroTwo"], (v2_norm,), "UIP non-Refl add-zero descent at 2")
    check_eq(s6["AddZeroFactor"], (("Refl", v1_sexp),), "UIP non-Refl add-zero factor at 1")
    check_eq(s6["AddZeroUnique"], (("Refl", v1_sexp),), "UIP non-Refl add-zero unique at 1")
    check_eq(s6["LostCoordNoDescent"], ("Typed",), "lost-coordinate observer has no DependentDescent -> Void")
    check_eq(s6["LostCoordSameFiberOk"], ("Checked",), "positive same-fiber control at 1")
    for key, reason in expected_s6_rejections.items():
        check_eq(len(s6[key]), 1, f"UipQuotientSection.{key} has 1 result")
        val = s6[key][0]
        check(
            isinstance(val, tuple) and len(val) >= 2 and val[0] == "Rejected" and val[1] == reason,
            f"UipQuotientSection.{key} expected Rejected {reason}, got {val!r}",
        )


# ---------------------------------------------------------------------------
# Section 3: Live Parametric Matrix, Axiom-Absence & Legacy-API Controls
# ---------------------------------------------------------------------------

def verify_parametric_matrix_and_controls(binary: Path) -> None:
    prelude = EXAMPLE.read_text().split("!(VaryingFamilySection", 1)[0]
    lines: list[str] = [prelude]

    # 1. Varying family Vec Nat n and branching observer for n = 0..5.
    for n in range(6):
        ns = nat_source(n)
        lines.append(
            f"!(MatVec {n} (type:normal (Ref countdown-on-q left {ns})) "
            f"(type:normal (Ref countdown-on-q right {ns})) "
            f"(let (Normal $T $v) (type:normal (App (Ref countdown-factors left) (Pair {ns} right))) $v) "
            f"(let (Normal $T $v) (type:normal (Ref countdown-independent {ns})) $v))"
        )
    for n in range(5):
        ns = nat_source(n)
        lines.append(
            f"!(MatBranch {n} (type:normal (App (Fst (Ref descend-branching left)) {ns})) "
            f"(type:normal (App (Fst (Ref descend-branching right)) {ns})) "
            f"(let (Normal $T $v) (type:normal (Ref branching-unique {ns})) $v))"
        )

    # 2. Non-Refl unpack-pack section over concrete vectors of lengths 0, 1, 2, 3.
    # Need Sections 2, 3, 4, and 6 definitions as well.
    full_ex = EXAMPLE.read_text()
    sec2_src = full_ex.split("; 2. Non-definitional", 1)[1].split("!(NonReflSection", 1)[0]
    sec3_src = full_ex.split("; 3. Dependent membership", 1)[1].split("!(MembershipSection", 1)[0]
    sec4_src = full_ex.split("; 4. Observer unable", 1)[1].split("!(RefusalObserverSection", 1)[0]
    sec6_src = full_ex.split("; 6. DependentQuotient", 1)[1].split("!(UipQuotientSection", 1)[0]
    lines.append("; 2. Non-definitional" + sec2_src)
    lines.append("; 3. Dependent membership" + sec3_src)
    lines.append("; 4. Observer unable" + sec4_src)
    lines.append("; 6. DependentQuotient" + sec6_src)

    vec_cases = [[], [2], [2, 1], [1, 2, 1]]
    for idx, vals in enumerate(vec_cases):
        m = len(vals)
        ms = nat_source(m)
        vs = vec_nat_source(vals)
        ts = tuple_nat_source(vals)
        lines.append(
            f"!(MatNonRefl {idx} "
            f"(type:normal (App (Fst (Ref descend-nonrefl {ms} left)) {vs})) "
            f"(type:normal (App (Fst (Ref descend-nonrefl {ms} right)) {vs})) "
            f"(let (Normal $T $v) (type:normal (App (Fst (Snd (Ref descend-nonrefl {ms} left))) (Pair {ts} right))) $v) "
            f"(let (Normal $T $v) (type:normal (Ref nonrefl-unique {ms} {vs})) $v))"
        )

    # 3. Dependent membership witness via El/elem/member/the for n = 1..4, 0 <= i < n,
    #    plus out-of-region boundaries i = n and i = n + 1 for n = 0..3.
    valid_mem_pairs: list[tuple[int, int]] = []
    for n in range(1, 5):
        ns = nat_source(n)
        for i in range(n):
            valid_mem_pairs.append((n, i))
            is_ = nat_source(i)
            lines.append(
                f"!(MatMem {n} {i} "
                f"(type:normal (App (Fst (Ref descend-membership {ns} left)) (Ref the Nat (Ref InOrd) {ns} {is_} end))) "
                f"(let (Normal $T $v) (type:normal (Ref membership-reconstruct {ns} right (Ref the Nat (Ref InOrd) {ns} {is_} end))) $v))"
            )
    bad_mem_pairs: list[tuple[int, int]] = []
    for n in range(4):
        ns = nat_source(n)
        for i in (n, n + 1):
            bad_mem_pairs.append((n, i))
            is_ = nat_source(i)
            lines.append(f"!(MatBadMem {n} {i} (type:infer (Ref the Nat (Ref InOrd) {ns} {is_} end)))")

    # 4. Non-subsingleton El family Fin (succ n) for n = 0..4.
    for n in range(5):
        ns = nat_source(n)
        lines.append(
            f"!(MatTopEl {n} "
            f"(let (Normal $T $v) (type:normal (App (Fst (Ref descend-top-el left)) {ns})) $v) "
            f"(let (Normal $T $v) (type:normal (App (Fst (Ref descend-top-el right)) {ns})) $v) "
            f"(let (Normal $T $v) (type:normal (Ref top-el-elem left {ns})) $v) "
            f"(let (Normal $T $v) (type:normal (Ref top-el-unique {ns})) $v))"
        )

    # 4b. Ordinary Quotient + local UIP Nat descent matrix across n = 0..3
    #     (countdown, branching observer, non-Refl add-zero, and top-el).
    for n in range(4):
        ns = nat_source(n)
        lines.append(
            f"!(MatUip {n} "
            f"(type:normal (App (Fst (Ref uip-descend-countdown left)) {ns})) "
            f"(type:normal (App (Fst (Ref uip-descend-branching right)) {ns})) "
            f"(type:normal (App (Fst (Ref uip-descend-add-zero right)) {ns})) "
            f"(let (Normal $T $v) (type:normal (App (Fst (Ref uip-descend-top-el left)) {ns})) $v))"
        )

    # 5. Live axiom-absence controls in Relay (no global UIP, no K, no funext, no choice, no unrestricted squash).
    #    For squash into Label, pair a positive constant-observer same-fiber check (where transport reduces)
    #    with a negative tag-reading same-fiber check and a direct DependentSquash eliminator rejection.
    lines.append("""
!(AxiomPos same-fiber-squash-const-ok
   (car-atom (type:check (Refl left)
      (Id Label
          (Ref transport End (fn e Label) end end (Refl end) left)
          left))))
!(AxiomNeg global-uip
   (type:check (fn A (fn x (fn y (fn p (fn q (Refl p))))))
      (Pi A (Sort 0) (Pi x A (Pi y A (Pi p (Id A x y) (Pi q (Id A x y) (Id (Id A x y) p q))))))))
!(AxiomNeg axiom-k
   (type:check (fn A (fn x (fn P (fn d (fn p d)))))
      (Pi A (Sort 0) (Pi x A (Pi P (Pi l (Id A x x) (Sort 0)) (Pi d (App P (Refl x)) (Pi p (Id A x x) (App P p))))))))
!(AxiomNeg funext
   (type:check (fn A (fn B (fn f (fn g (fn h (Refl f))))))
      (Pi A (Sort 0) (Pi B (Pi x A (Sort 0)) (Pi f (Pi x A (App B x)) (Pi g (Pi x A (App B x))
         (Pi h (Pi x A (Id (App B x) (App f x) (App g x))) (Id (Pi x A (App B x)) f g))))))))
!(AxiomNeg global-choice-section
   (type:check (fn X (fn Q (fn project (Pair (fn y y) (fn y (Refl y))))))
      (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Ref Section X Q project))))))
!(AxiomNeg unrestricted-squash-label-samefiber
   (type:check (Refl left)
      (Id Label
          (Ref transport End (fn e Label) end end (Refl end) (Snd (Pair end left)))
          (Snd (Pair end right)))))
!(AxiomNeg unrestricted-squash-elim-call
   (type:infer (App (App (App (Snd (Ref hidden-dep-end left)) (fn e Label))
                         (fn e (fn p (fn q (Refl p)))))
                    (fn x (Snd x)))))
!(AxiomNeg wrong-region-descend
   (type:check (Ref descend-membership (succ (succ zero)) left)
      (Ref DependentDescent (Ref RecordedFin (succ (succ (succ zero)))) (Ref Fin (succ (succ (succ zero))))
           (Ref forget-record (succ (succ (succ zero)))) (Ref MemAt (succ (succ (succ zero))))
           (Ref record-membership (succ (succ (succ zero)))))))
""")

    # 6. Existing nondependent API preservation and agreement with quotient-from-dependent.
    lines.append("""
(: legacy-q (Definition (Pi t Label (Ref Quotient (Ref Marked Nat) Nat (Ref erase-tag Nat)))
   (fn t (Ref split-quotient (Ref Marked Nat) Nat (Ref erase-tag Nat) (Ref pick Nat t)))))
(: legacy-descend (Definition (Pi t Label (Pi n Nat Nat))
   (fn t (Fst (App (App (App (Ref legacy-q t) Nat) (fn x (Fst x))) (fn x (fn y (fn same same))))))))
(: legacy-squash (Definition (Pi t Label (Ref Squash (Ref Marked End) End (Ref erase-tag End)))
   (fn t (Ref squash-by-quotient (Ref Marked End) End (Ref erase-tag End) (Ref unique-end)
              (Ref split-quotient (Ref Marked End) End (Ref erase-tag End) (Ref pick End t))))))
!(LegacyCheck
   (type:normal (Ref legacy-descend left (succ (succ (succ zero)))))
   (type:normal (Ref nondep-id left (succ (succ (succ zero)))))
   (type:normal (App (Fst (App (App (App (Snd (Ref legacy-squash right)) End) (Ref unique-end)) (fn x (Fst x)))) end))
   (type:equal (Pi n Nat Nat) (Ref legacy-descend left) (Ref nondep-id left)))
""")

    rows = run_relay_snippet(binary, "\n".join(lines), expected_unit_lines=8)
    expected_total = 6 + 5 + len(vec_cases) + len(valid_mem_pairs) + len(bad_mem_pairs) + 5 + 4 + 1 + 7 + 1
    check_eq(len(rows), expected_total, f"parametric matrix emits {expected_total} rows")

    cursor = 0
    for n in range(6):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatVec", f"MatVec[{n}] tag")
        check_eq(row[1], n, f"MatVec[{n}] index")
        exp_norm = ("Normal", ("vectors::Vec", "Nat", nat_sexp(n)), vec_nat_countdown_sexp(n))
        exp_refl = ("Refl", vec_nat_countdown_sexp(n))
        check_eq(row[2], exp_norm, f"MatVec[{n}] left")
        check_eq(row[3], exp_norm, f"MatVec[{n}] right")
        check_eq(row[4], exp_refl, f"MatVec[{n}] factor")
        check_eq(row[5], exp_refl, f"MatVec[{n}] unique")

    for n in range(5):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatBranch", f"MatBranch[{n}] tag")
        check_eq(row[1], n, f"MatBranch[{n}] index")
        exp_norm = ("Normal", ("vectors::Vec", "Nat", nat_sexp(n)), vec_nat_countdown_sexp(n))
        exp_refl = ("Refl", vec_nat_countdown_sexp(n))
        check_eq(row[2], exp_norm, f"MatBranch[{n}] left")
        check_eq(row[3], exp_norm, f"MatBranch[{n}] right")
        check_eq(row[4], exp_refl, f"MatBranch[{n}] unique")

    for idx, vals in enumerate(vec_cases):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatNonRefl", f"MatNonRefl[{idx}] tag")
        check_eq(row[1], idx, f"MatNonRefl[{idx}] index")
        total = sum(vals)
        exp_norm = ("Normal", ("vectors::Vec", "Bool", nat_sexp(total)), vec_bool_true_sexp(total))
        exp_refl = ("Refl", vec_bool_true_sexp(total))
        check_eq(row[2], exp_norm, f"MatNonRefl[{idx}] left sum={total}")
        check_eq(row[3], exp_norm, f"MatNonRefl[{idx}] right sum={total}")
        check_eq(row[4], exp_refl, f"MatNonRefl[{idx}] factor sum={total}")
        check_eq(row[5], exp_refl, f"MatNonRefl[{idx}] unique sum={total}")

    for n, i in valid_mem_pairs:
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatMem", f"MatMem({n},{i}) tag")
        check_eq((row[1], row[2]), (n, i), f"MatMem({n},{i}) indices")
        check_eq(row[3], ("Normal", "vectors::End", "vectors::end"), f"MatMem({n},{i}) witness")
        check_eq(row[4], ("Refl", ("Pair", nat_sexp(i), "vectors::end")), f"MatMem({n},{i}) reconstruct")

    for n, i in bad_mem_pairs:
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatBadMem", f"MatBadMem({n},{i}) tag")
        check_eq((row[1], row[2]), (n, i), f"MatBadMem({n},{i}) indices")
        check(
            isinstance(row[3], tuple) and row[3][:2] == ("Rejected", "type-mismatch"),
            f"MatBadMem({n},{i}) must reject out-of-region index: {row[3]!r}",
        )

    for n in range(5):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatTopEl", f"MatTopEl[{n}] tag")
        check_eq(row[1], n, f"MatTopEl[{n}] index")
        exp_pair = ("Pair", nat_sexp(n), "vectors::end")
        check_eq(row[2], exp_pair, f"MatTopEl[{n}] left")
        check_eq(row[3], exp_pair, f"MatTopEl[{n}] right")
        check_eq(row[4], ("Refl", nat_sexp(n)), f"MatTopEl[{n}] elem-the")
        check_eq(row[5], ("Refl", exp_pair), f"MatTopEl[{n}] unique")

    for n in range(4):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "MatUip", f"MatUip[{n}] tag")
        check_eq(row[1], n, f"MatUip[{n}] index")
        exp_vec = ("Normal", ("vectors::Vec", "Nat", nat_sexp(n)), vec_nat_countdown_sexp(n))
        exp_pair = ("Pair", nat_sexp(n), "vectors::end")
        check_eq(row[2], exp_vec, f"MatUip[{n}] countdown")
        check_eq(row[3], exp_vec, f"MatUip[{n}] branching")
        check_eq(row[4], exp_vec, f"MatUip[{n}] add-zero non-Refl")
        check_eq(row[5], exp_pair, f"MatUip[{n}] top-el")

    pos_row = rows[cursor]
    cursor += 1
    check_eq(pos_row, ("AxiomPos", "same-fiber-squash-const-ok", "Checked"), "positive constant same-fiber squash control")

    expected_axiom_negs = {
        "global-uip": "endpoints",
        "axiom-k": "type-mismatch",
        "funext": "endpoints",
        "global-choice-section": "type-mismatch",
        "unrestricted-squash-label-samefiber": "endpoints",
        "unrestricted-squash-elim-call": "endpoints",
        "wrong-region-descend": "type-mismatch",
    }
    seen_axiom_tags: set[str] = set()
    for _ in range(len(expected_axiom_negs)):
        row = rows[cursor]
        cursor += 1
        check_eq(row[0], "AxiomNeg", f"AxiomNeg tag {row!r}")
        tag, res = row[1], row[2]
        check(tag in expected_axiom_negs and tag not in seen_axiom_tags, f"unexpected/duplicate AxiomNeg tag {tag!r}")
        seen_axiom_tags.add(tag)
        check(
            isinstance(res, tuple) and res[:2] == ("Rejected", expected_axiom_negs[tag]),
            f"AxiomNeg {tag} expected Rejected {expected_axiom_negs[tag]}, got {res!r}",
        )
    check_eq(seen_axiom_tags, set(expected_axiom_negs.keys()), "all expected AxiomNeg tags covered")

    legacy = rows[cursor]
    check_eq(legacy[0], "LegacyCheck", "LegacyCheck tag")
    check_eq(legacy[1], ("Normal", "Nat", nat_sexp(3)), "legacy split-quotient at 3")
    check_eq(legacy[2], ("Normal", "Nat", nat_sexp(3)), "quotient-from-dependent at 3")
    check_eq(legacy[3], ("Normal", "vectors::End", "vectors::end"), "legacy squash-by-quotient")
    check_eq(legacy[4], ("Equal", ("Pi", "Nat", "Nat")), "legacy split-quotient == quotient-from-dependent")


def verify_choice(binary: Path) -> None:
    example = EXAMPLE.with_name("choice_and_decision.metta")
    rows = run_relay_file(binary, example)
    d, l, r = "direction::Direction", "direction::Left", "direction::Right"
    expected = [("Normal", d, l), ("Normal", d, r), ("Normal", d, l),
                "hedberg::Found", "hedberg::Excluded", ("Normal", ("Id", d, l, l), ("Refl", l)),
                "Rejected", "Rejected", "Rejected", "Rejected"]
    check_eq(rows, expected, "section, local decision, wrong projection and wrong proposition")

    # Identity or exchange, each with a section and an inverse check
    # at both points. Compare all four equality decisions independently.
    base = example.read_text().split("!(type:normal", 1)[0]
    probes, answers = [], []
    for name in ("apart", "same-order"):
        q = "(Ref flip-side)" if name == "apart" else "(fn x x)"
        for i, x in enumerate(("Left", "Right")):
            probes.append(f"!(type:normal (App (Fst (Ref {name})) {x}))")
            probes.append(f"!(type:normal (App (Snd (Ref {name})) {x}))")
            original = (l, r)[i]
            answers.append(("Normal", d, (r, l)[i] if name == "apart" else original))
            answers.append(("Normal", ("Id", d, original, original), ("Refl", original)))
            for y in ("Left", "Right"):
                probes.append(f"""!(let (Normal $T $value)
                    (type:normal (Ref retract-decides Direction Direction {q}
                      (Fst (Ref {name})) (Snd (Ref {name})) (Ref compare-side) {x} {y}))
                    (car-atom $value))""")
                answers.append("hedberg::Found" if x == y else "hedberg::Excluded")
    base += """
(: same-order (Definition (Ref Section Direction Direction (fn x x))
   (Ref decide-choice Void Direction (fn x x)
       (fn p (Ref absurd (Id Direction Left Right) p)) (Ref opposite)
       (Ref split-quotient Direction Direction (fn x x)
            (Pair (fn x x) (fn x (Refl x)))) (Excluded Void (fn p p)))))
"""
    actual = run_relay_snippet(binary, base + "\n".join(probes))
    check_eq(actual, answers, "all representatives, inverse paths and equality decisions")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    for p in (SET_LAWS, IDENTITY_LIB, SET_READING, EMPTY_LIB, HEDBERG_LIB, EXAMPLE):
        check(p.is_file(), f"missing required file {p}")

    caught = False
    try:
        tokenize_sexp('("unterminated')
    except CheckFailure:
        caught = True
    check(caught, "tokenize_sexp rejects unterminated string literals")

    verify_set_laws_independently()
    verify_example_file(binary)
    verify_choice(binary)
    verify_parametric_matrix_and_controls(binary)

    elapsed = time.monotonic() - t0
    print(f"OK: check_dependent_descent passed {CHECKS} checks in {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
