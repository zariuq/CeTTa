#!/usr/bin/env python3
"""Independent evaluator, differential fuzz, replay, and control suite for
examples/relay/observations/Lambda.module and lambda_guest.metta.

Independently implements pure untyped lambda calculus (de Bruijn AST with
capture-avoiding shift/subst) under deterministic call-by-name weak-head
reduction, and cross-checks Relay's hosted GSLT guest across:
  1. Exact end-to-end verification of lambda_guest.metta (in-root & out-of-root).
  2. Closed and arbitrary-arity open lambda terms (0..3 free variables),
     capture-avoiding substitution under colliding binder names, Church
     encodings, combinators (I, K, S, B, C, W, Y), neutral WHNFs, and cyclic
     vs growing divergence observations.
  3. Randomized differential testing (40 random closed/open terms, fuels 0..4)
     verifying exact determinism (multiplicity 1), WHNF/step/observe/eval
     agreement, proof replay acceptance, and altered-conclusion refusal.
  4. Session equivalence (cold guest:open vs guest:book+Open vs Prepare+Open
     vs Prepare+Scoped), four-surface syntax round-tripping, and document /
     strategy / sort-boundary negative controls.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OBS_DIR = ROOT / "examples/relay/observations"
MODULE_FILE = OBS_DIR / "Lambda.module"
EXAMPLE_FILE = OBS_DIR / "lambda_guest.metta"

EXPECTED_TAGS = [
    "Step1A", "Step1B",
    "Step2A", "Step2B", "Step2C",
    "Step3A", "Step3B",
    "Step4A", "Step4B",
    "Step5A", "Step5B",
]


class VerificationError(RuntimeError):
    """Raised when an independent evaluator or control check fails."""


class CounterContext:
    def __init__(self) -> None:
        self.passed = 0

    def check(self, cond: bool, msg: str) -> None:
        if not cond:
            raise VerificationError(msg)
        self.passed += 1

    def equal(self, got, expected, label: str) -> None:
        if got != expected:
            raise VerificationError(f"{label}: expected {expected!r}, got {got!r}")
        self.passed += 1


# ---------------------------------------------------------------------------
# Independent Pure Untyped Lambda Calculus Evaluator (de Bruijn, CBN WHNF)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Var:
    idx: int


@dataclass(frozen=True)
class Abs:
    body: Term


@dataclass(frozen=True)
class Call:
    fn: Term
    arg: Term


Term = Var | Abs | Call


def shift(term: Term, delta: int, cutoff: int = 0) -> Term:
    if isinstance(term, Var):
        return Var(term.idx + delta) if term.idx >= cutoff else term
    if isinstance(term, Abs):
        return Abs(shift(term.body, delta, cutoff + 1))
    return Call(shift(term.fn, delta, cutoff), shift(term.arg, delta, cutoff))


def subst(term: Term, target: int, repl: Term) -> Term:
    if isinstance(term, Var):
        if term.idx == target:
            return repl
        if term.idx > target:
            return Var(term.idx - 1)
        return term
    if isinstance(term, Abs):
        return Abs(subst(term.body, target + 1, shift(repl, 1)))
    return Call(subst(term.fn, target, repl), subst(term.arg, target, repl))


def is_neutral(term: Term) -> bool:
    cur = term
    while isinstance(cur, Call):
        cur = cur.fn
    return isinstance(cur, Var)


def is_whnf(term: Term) -> bool:
    return isinstance(term, Abs) or is_neutral(term)


def step_cbn(term: Term) -> Term | None:
    """Deterministic 1-step call-by-name weak-head reduction."""
    if isinstance(term, Call):
        if isinstance(term.fn, Abs):
            return subst(term.fn.body, 0, term.arg)
        nxt = step_cbn(term.fn)
        if nxt is not None:
            return Call(nxt, term.arg)
    return None


def steps_cbn(term: Term, n: int) -> Term | None:
    cur = term
    for _ in range(n):
        nxt = step_cbn(cur)
        if nxt is None:
            return None
        cur = nxt
    return cur


def eval_cbn(term: Term, limit: int = 64) -> tuple[str, Term, int]:
    cur = term
    seen: set[Term] = set()
    for i in range(limit + 1):
        if is_whnf(cur):
            return ("whnf", cur, i)
        if cur in seen:
            return ("cycle", cur, i)
        seen.add(cur)
        nxt = step_cbn(cur)
        if nxt is None:
            raise VerificationError(f"Internal oracle error: non-WHNF with no step: {cur!r}")
        cur = nxt
    return ("diverged", cur, limit)


def observe_cbn(term: Term, fuel: int) -> tuple[str, Term]:
    cur = term
    for _ in range(fuel):
        if is_whnf(cur):
            return ("Value", cur)
        nxt = step_cbn(cur)
        if nxt is None:
            raise VerificationError(f"Internal oracle error: non-WHNF with no step: {cur!r}")
        cur = nxt
    if is_whnf(cur):
        return ("Value", cur)
    return ("Pending", cur)


def max_free_var(term: Term, depth: int = 0) -> int:
    if isinstance(term, Var):
        return (term.idx - depth) if term.idx >= depth else -1
    if isinstance(term, Abs):
        return max_free_var(term.body, depth + 1)
    return max(max_free_var(term.fn, depth), max_free_var(term.arg, depth))


# ---------------------------------------------------------------------------
# S-expression parser & Relay <-> de Bruijn AST bridge
# ---------------------------------------------------------------------------

TOKEN_RE = re.compile(r'\s*(;[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^\s()";]+)')
TOP_TOKEN_RE = re.compile(r'\s*(;[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^\s()";,]+)')


def parse_sexps(text: str) -> list:
    tokens: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        while pos < n and text[pos].isspace():
            pos += 1
        if pos >= n:
            break
        m = TOKEN_RE.match(text, pos)
        if not m:
            raise VerificationError(f"Unexpected token near {text[pos:pos + 40]!r}")
        pos = m.end()
        tok = m.group(1)
        if tok.startswith(";"):
            continue
        tokens.append(tok)

    idx = 0

    def read_one():
        nonlocal idx
        if idx >= len(tokens):
            raise VerificationError("Unexpected EOF while parsing S-expression")
        tok = tokens[idx]
        idx += 1
        if tok == "(":
            items = []
            while True:
                if idx >= len(tokens):
                    raise VerificationError("Unclosed '(' in S-expression")
                if tokens[idx] == ")":
                    idx += 1
                    return tuple(items)
                items.append(read_one())
        if tok == ")":
            raise VerificationError("Unexpected ')' in S-expression")
        return tok

    out = []
    while idx < len(tokens):
        out.append(read_one())
    return out


def parse_result_line(line: str) -> list:
    stripped = line.strip()
    if not (stripped.startswith("[") and stripped.endswith("]")):
        raise VerificationError(f"Expected bracketed Relay answer line, got: {line!r}")
    inner = stripped[1:-1].strip()
    if not inner:
        return []
    # Multiple answers in Relay are comma-separated inside [...]
    # Parse token-by-token, skipping top-level commas.
    tokens: list[str] = []
    pos = 0
    n = len(inner)
    depth = 0
    while pos < n:
        while pos < n and inner[pos].isspace():
            pos += 1
        if pos >= n:
            break
        if depth == 0 and inner[pos] == ",":
            pos += 1
            continue
        pat = TOP_TOKEN_RE if depth == 0 else TOKEN_RE
        m = pat.match(inner, pos)
        if not m:
            raise VerificationError(f"Unexpected token in answer line near {inner[pos:pos + 40]!r}")
        pos = m.end()
        tok = m.group(1)
        if tok == "(":
            depth += 1
        elif tok == ")":
            depth -= 1
        tokens.append(tok)
    if depth != 0:
        raise VerificationError(f"Unbalanced parentheses in answer line: {line!r}")
    return parse_sexps(" ".join(tokens))


def parse_tags(lines: list[str], *, expected_tags: list[str] | None = None) -> dict[str, tuple]:
    out: dict[str, tuple] = {}
    for line in lines:
        parsed = parse_result_line(line)
        if len(parsed) != 1:
            raise VerificationError(f"Expected single answer on tagged line, got {len(parsed)}: {line!r}")
        item = parsed[0]
        if not (isinstance(item, tuple) and len(item) >= 2 and isinstance(item[0], str)):
            raise VerificationError(f"Expected tagged tuple, got {item!r}")
        tag = item[0]
        if tag in out:
            raise VerificationError(f"Duplicate tag {tag!r}")
        out[tag] = item[1:]
    if expected_tags is not None and list(out.keys()) != expected_tags:
        raise VerificationError(f"Tag sequence mismatch: expected {expected_tags!r}, got {list(out.keys())!r}")
    return out


def relay_sexp_to_term(node) -> Term:
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "idx":
        return Var(int(node[1]))
    if (isinstance(node, tuple) and len(node) == 2 and node[0] == "Abs"
            and isinstance(node[1], tuple) and len(node[1]) == 2 and node[1][0] == "Lam"):
        return Abs(relay_sexp_to_term(node[1][1]))
    if isinstance(node, tuple) and len(node) == 3 and node[0] == "Call":
        return Call(relay_sexp_to_term(node[1]), relay_sexp_to_term(node[2]))
    raise VerificationError(f"Unrecognized Relay Term representation: {node!r}")


def relay_sexp_to_fuel(node) -> int:
    if node == "Zero":
        return 0
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "Succ":
        return 1 + relay_sexp_to_fuel(node[1])
    raise VerificationError(f"Unrecognized Relay Fuel representation: {node!r}")


def relay_sexp_to_obs(node) -> tuple[str, Term]:
    if isinstance(node, tuple) and len(node) == 2 and node[0] in ("Value", "Pending"):
        return (node[0], relay_sexp_to_term(node[1]))
    raise VerificationError(f"Unrecognized Relay Obs representation: {node!r}")


def relay_sexp_to_open_term(node) -> tuple[int, Term]:
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "Close":
        return (0, relay_sexp_to_term(node[1]))
    if (isinstance(node, tuple) and len(node) == 2 and node[0] == "WithVar"
            and isinstance(node[1], tuple) and len(node[1]) == 2 and node[1][0] == "Lam"):
        k, body = relay_sexp_to_open_term(node[1][1])
        return (k + 1, body)
    raise VerificationError(f"Unrecognized Relay OpenTerm representation: {node!r}")


def relay_sexp_to_open_obs(node) -> tuple[int, tuple[str, Term]]:
    if isinstance(node, tuple) and len(node) == 2 and node[0] == "CloseObs":
        return (0, relay_sexp_to_obs(node[1]))
    if (isinstance(node, tuple) and len(node) == 2 and node[0] == "WithVarObs"
            and isinstance(node[1], tuple) and len(node[1]) == 2 and node[1][0] == "Lam"):
        k, obs = relay_sexp_to_open_obs(node[1][1])
        return (k + 1, obs)
    raise VerificationError(f"Unrecognized Relay OpenObs representation: {node!r}")


def fuel_to_relay(n: int) -> str:
    s = "Zero"
    for _ in range(n):
        s = f"(Succ {s})"
    return s


def has_free_var(term: Term, target: int) -> bool:
    if isinstance(term, Var):
        return term.idx == target
    if isinstance(term, Abs):
        return has_free_var(term.body, target + 1)
    return has_free_var(term.fn, target) or has_free_var(term.arg, target)


def term_to_relay(term: Term, env: list[str], *, collide_name: str | None = None) -> str:
    """Encode a de Bruijn Term into Relay surface syntax with native fn binders.
    When collide_name is set, innermost Abs binders reuse that surface name
    whenever doing so does not shadow a referenced outer variable, stressing
    capture-avoiding substitution without altering alpha-equivalence."""
    if isinstance(term, Var):
        if term.idx < 0 or term.idx >= len(env):
            raise VerificationError(f"Out-of-range de Bruijn index {term.idx} for env {env!r}")
        return env[term.idx]
    if isinstance(term, Abs):
        shadows_used = any(
            env[i] == collide_name and has_free_var(term.body, i + 1)
            for i in range(len(env))
        )
        can_collide = (
            collide_name is not None
            and not isinstance(term.body, Abs)
            and not shadows_used
        )
        name = collide_name if can_collide else f"v{len(env)}"
        return f"(Abs (fn {name} {term_to_relay(term.body, [name] + env, collide_name=collide_name)}))"
    return (
        f"(Call {term_to_relay(term.fn, env, collide_name=collide_name)} "
        f"{term_to_relay(term.arg, env, collide_name=collide_name)})"
    )


def open_term_to_relay(k: int, term: Term, *, collide: bool = False) -> str:
    free_names = [f"f{i}" for i in range(k)]
    # In de Bruijn order under k nested WithVars, innermost WithVar is idx 0.
    env = list(reversed(free_names))
    collide_name = free_names[0] if (collide and k > 0) else None
    inner = f"(Close {term_to_relay(term, env, collide_name=collide_name)})"
    for name in reversed(free_names):
        inner = f"(WithVar (fn {name} {inner}))"
    return inner


def open_obs_to_relay(k: int, kind: str, term: Term) -> str:
    free_names = [f"f{i}" for i in range(k)]
    env = list(reversed(free_names))
    inner = f"(CloseObs ({kind} {term_to_relay(term, env)}))"
    for name in reversed(free_names):
        inner = f"(WithVarObs (fn {name} {inner}))"
    return inner


# ---------------------------------------------------------------------------
# Subprocess runners
# ---------------------------------------------------------------------------

def run_relay_with_source(
    binary: Path,
    module_path: Path,
    program_path: Path,
    *,
    cwd: Path,
    syntax: str | None = None,
    timeout: int = 90,
) -> list[str]:
    cmd = [
        str(binary), "--quiet", "--lang", "relay",
        "--relay-text", "source", str(module_path),
    ]
    if syntax is not None:
        cmd.extend(["--syntax", syntax])
    cmd.append(str(program_path))
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    if proc.returncode != 0 or proc.stderr:
        raise VerificationError(
            f"Relay execution failed ({program_path.name}, rc={proc.returncode}): "
            f"stderr={proc.stderr[:400]!r} stdout={proc.stdout[-400:]!r}"
        )
    return proc.stdout.splitlines()


def run_relay_code_with_source(
    binary: Path,
    module_path: Path,
    code: str,
    *,
    cwd: Path,
    timeout: int = 90,
) -> list[str]:
    with tempfile.TemporaryDirectory() as work:
        prog = Path(work) / "prog.metta"
        prog.write_text(code, encoding="utf-8")
        return run_relay_with_source(binary, module_path, prog, cwd=cwd, timeout=timeout)


def print_relay_syntax(binary: Path, source_path: Path, syntax: str, *, cwd: Path) -> str:
    cmd = [str(binary), "--lang", "relay", "--print-syntax", syntax, str(source_path)]
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, timeout=60)
    if proc.returncode != 0 or proc.stderr:
        raise VerificationError(f"--print-syntax {syntax} failed (rc={proc.returncode}): {proc.stderr[:400]!r}")
    return proc.stdout


# ---------------------------------------------------------------------------
# Verification helper for (Outcome claim replay_ok altered_res)
# ---------------------------------------------------------------------------

def verify_claim_against_oracle(
    claim: tuple,
    label: str,
    ctx: CounterContext,
    *,
    expected_head: str | None = None,
    expected_k: int | None = None,
    expected_term: Term | None = None,
    expected_fuel: int | None = None,
    expected_obs_kind: str | None = None,
) -> None:
    ctx.check(isinstance(claim, tuple) and len(claim) >= 3, f"{label}: malformed claim {claim!r}")
    head = claim[0]
    if expected_head is not None:
        ctx.equal(head, expected_head, f"{label} judgment head")
    if head == "eval":
        ctx.equal(len(claim), 3, f"{label} eval arity")
        src = relay_sexp_to_term(claim[1])
        got = relay_sexp_to_term(claim[2])
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        status, exp, _ = eval_cbn(src)
        ctx.equal(status, "whnf", f"{label} oracle terminates")
        ctx.equal(got, exp, f"{label} eval WHNF")
        ctx.check(is_whnf(got), f"{label} result is WHNF")
        return
    if head == "step":
        ctx.equal(len(claim), 3, f"{label} step arity")
        src = relay_sexp_to_term(claim[1])
        got = relay_sexp_to_term(claim[2])
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        exp = step_cbn(src)
        ctx.check(exp is not None, f"{label} oracle has step")
        ctx.equal(got, exp, f"{label} step result")
        return
    if head == "steps":
        ctx.equal(len(claim), 4, f"{label} steps arity")
        n = relay_sexp_to_fuel(claim[1])
        src = relay_sexp_to_term(claim[2])
        got = relay_sexp_to_term(claim[3])
        if expected_fuel is not None:
            ctx.equal(n, expected_fuel, f"{label} echoed fuel")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        exp = steps_cbn(src, n)
        ctx.check(exp is not None, f"{label} oracle has {n} steps")
        ctx.equal(got, exp, f"{label} {n}-step result")
        return
    if head == "observe":
        ctx.equal(len(claim), 4, f"{label} observe arity")
        n = relay_sexp_to_fuel(claim[1])
        src = relay_sexp_to_term(claim[2])
        got = relay_sexp_to_obs(claim[3])
        if expected_fuel is not None:
            ctx.equal(n, expected_fuel, f"{label} echoed fuel")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        if expected_obs_kind is not None:
            ctx.equal(got[0], expected_obs_kind, f"{label} obs kind")
        exp = observe_cbn(src, n)
        ctx.equal(got, exp, f"{label} observe({n})")
        return
    if head == "openStep":
        ctx.equal(len(claim), 3, f"{label} openStep arity")
        k1, src = relay_sexp_to_open_term(claim[1])
        k2, got = relay_sexp_to_open_term(claim[2])
        if expected_k is not None:
            ctx.equal(k1, expected_k, f"{label} echoed free-var arity")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        ctx.equal(k2, k1, f"{label} free-var arity preserved")
        exp = step_cbn(src)
        ctx.check(exp is not None, f"{label} oracle openStep exists")
        ctx.equal(got, exp, f"{label} openStep result")
        return
    if head == "openEval":
        ctx.equal(len(claim), 3, f"{label} openEval arity")
        k1, src = relay_sexp_to_open_term(claim[1])
        k2, got = relay_sexp_to_open_term(claim[2])
        if expected_k is not None:
            ctx.equal(k1, expected_k, f"{label} echoed free-var arity")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        ctx.equal(k2, k1, f"{label} free-var arity preserved")
        status, exp, _ = eval_cbn(src)
        ctx.equal(status, "whnf", f"{label} oracle openEval terminates")
        ctx.equal(got, exp, f"{label} openEval result")
        ctx.check(is_whnf(got), f"{label} openEval result is WHNF")
        return
    if head == "openSteps":
        ctx.equal(len(claim), 4, f"{label} openSteps arity")
        n = relay_sexp_to_fuel(claim[1])
        k1, src = relay_sexp_to_open_term(claim[2])
        k2, got = relay_sexp_to_open_term(claim[3])
        if expected_fuel is not None:
            ctx.equal(n, expected_fuel, f"{label} echoed fuel")
        if expected_k is not None:
            ctx.equal(k1, expected_k, f"{label} echoed free-var arity")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        ctx.equal(k2, k1, f"{label} free-var arity preserved")
        exp = steps_cbn(src, n)
        ctx.check(exp is not None, f"{label} oracle openSteps({n}) exists")
        ctx.equal(got, exp, f"{label} openSteps({n}) result")
        return
    if head == "openObserve":
        ctx.equal(len(claim), 4, f"{label} openObserve arity")
        n = relay_sexp_to_fuel(claim[1])
        k1, src = relay_sexp_to_open_term(claim[2])
        k2, got = relay_sexp_to_open_obs(claim[3])
        if expected_fuel is not None:
            ctx.equal(n, expected_fuel, f"{label} echoed fuel")
        if expected_k is not None:
            ctx.equal(k1, expected_k, f"{label} echoed free-var arity")
        if expected_term is not None:
            ctx.equal(src, expected_term, f"{label} echoed input term")
        if expected_obs_kind is not None:
            ctx.equal(got[0], expected_obs_kind, f"{label} openObserve kind")
        ctx.equal(k2, k1, f"{label} free-var arity preserved")
        exp = observe_cbn(src, n)
        ctx.equal(got, exp, f"{label} openObserve({n}) result")
        return
    raise VerificationError(f"Unknown judgment head in {label}: {claim!r}")


def verify_outcome(
    node: tuple,
    label: str,
    ctx: CounterContext,
    *,
    expected_head: str | None = None,
    expected_k: int | None = None,
    expected_term: Term | None = None,
    expected_fuel: int | None = None,
    expected_obs_kind: str | None = None,
) -> None:
    ctx.check(isinstance(node, tuple) and len(node) == 4 and node[0] == "Outcome",
              f"{label}: expected (Outcome ...), got {node!r}")
    claim, replay_ok, altered = node[1], node[2], node[3]
    verify_claim_against_oracle(
        claim, label, ctx,
        expected_head=expected_head,
        expected_k=expected_k,
        expected_term=expected_term,
        expected_fuel=expected_fuel,
        expected_obs_kind=expected_obs_kind,
    )
    ctx.equal(replay_ok, "True", f"{label} replay accepted")
    ctx.equal(altered, ("Rejected", "article"), f"{label} altered replay rejected")


def verify_path_outcome(node: tuple, label: str, ctx: CounterContext) -> None:
    ctx.equal(
        node,
        ("PathOutcome", "True", ("Rejected", "witness"), ("Rejected", "witness")),
        f"{label} path replay & altered rejections",
    )


# ---------------------------------------------------------------------------
# Pillar 1: Verify lambda_guest.metta end-to-end (in-root & out-of-root)
# ---------------------------------------------------------------------------

def verify_example(binary: Path, ctx: CounterContext) -> list[str]:
    lines = run_relay_with_source(binary, MODULE_FILE, EXAMPLE_FILE, cwd=ROOT)
    with tempfile.TemporaryDirectory() as other_cwd:
        other = run_relay_with_source(
            binary, MODULE_FILE.resolve(), EXAMPLE_FILE.resolve(), cwd=Path(other_cwd)
        )
    ctx.equal(other, lines, "lambda_guest.metta out-of-root parity")

    by_tag = parse_tags(lines, expected_tags=EXPECTED_TAGS)

    # Step1A: Zero steps
    comb = build_standard_combinators()
    I, K, Omega, Y = comb["I"], comb["K"], comb["Omega"], comb["Y"]
    w3 = Abs(Call(Call(Var(0), Var(0)), Var(0)))
    Omega3 = Call(w3, w3)

    z = by_tag["Step1A"][0]
    ctx.equal((z[0], len(z)), ("ZeroStep", 7), "Step1A head & arity")
    verify_outcome(z[1], "Step1A eval I", ctx, expected_head="eval", expected_term=I)
    verify_outcome(z[2], "Step1A steps 0 I", ctx, expected_head="steps", expected_fuel=0, expected_term=I)
    verify_outcome(z[3], "Step1A observe 0 I", ctx, expected_head="observe", expected_fuel=0,
                   expected_term=I, expected_obs_kind="Value")
    ctx.equal(z[4], "True", "Step1A whnf I")
    ctx.equal(z[5], "NotDerived", "Step1A step I")
    verify_path_outcome(z[6], "Step1A I ~>* I", ctx)

    # Step1B: Weak-head / strict CBN strategy boundaries
    st = by_tag["Step1B"][0]
    ctx.equal((st[0], len(st)), ("Strategy", 7), "Step1B head & arity")
    verify_outcome(st[1], "Step1B eval Abs(I I)", ctx, expected_head="eval", expected_term=Abs(Call(I, I)))
    ctx.equal(st[2], "NotDerived", "Step1B no step under Abs")
    ctx.equal(st[3], "NotDerived", "Step1B no rewrite under Abs")
    ctx.equal(st[4], "NotDerived", "Step1B no rewrite in argument position")
    verify_path_outcome(st[5], "Step1B head beta on K (I I)", ctx)
    verify_outcome(st[6], "Step1B eval K (I I)", ctx, expected_head="eval", expected_term=Call(K, Call(I, I)))

    # Step2A: K I Omega
    ki_omega = Call(Call(K, I), Omega)
    kio = by_tag["Step2A"][0]
    ctx.equal((kio[0], len(kio)), ("KIOmega", 4), "Step2A head & arity")
    verify_outcome(kio[1], "Step2A eval K I Omega", ctx, expected_head="eval", expected_term=ki_omega)
    verify_outcome(kio[2], "Step2A steps 2 K I Omega", ctx, expected_head="steps",
                   expected_fuel=2, expected_term=ki_omega)
    verify_path_outcome(kio[3], "Step2A K I Omega ~>* I", ctx)

    # Step2B: Combinators & Church encodings
    cb = by_tag["Step2B"][0]
    ctx.equal((cb[0], len(cb)), ("Combinators", 6), "Step2B head & arity")
    for idx_c, name in enumerate(("SKK I", "not true", "fst(pair I Omega)", "iszero c0", "iszero c1"), start=1):
        verify_outcome(cb[idx_c], f"Step2B {name}", ctx, expected_head="eval")

    # Step2C: CBN fixed point Y (fn r (fn x x))
    y_const = Call(Y, Abs(Abs(Var(0))))
    fp = by_tag["Step2C"][0]
    ctx.equal((fp[0], len(fp)), ("CBNFixpoint", 4), "Step2C head & arity")
    verify_outcome(fp[1], "Step2C observe 2 Y_const (Pending)", ctx, expected_head="observe",
                   expected_fuel=2, expected_term=y_const, expected_obs_kind="Pending")
    verify_outcome(fp[2], "Step2C observe 3 Y_const (Value)", ctx, expected_head="observe",
                   expected_fuel=3, expected_term=y_const, expected_obs_kind="Value")
    verify_outcome(fp[3], "Step2C eval Y_const", ctx, expected_head="eval", expected_term=y_const)

    # Step3A: Capture-avoiding substitution
    cap1_term = Call(Abs(Abs(Var(1))), Var(0))
    cap2_term = Call(Call(Abs(Abs(Call(Var(1), Var(0)))), Abs(Call(Var(2), Var(0)))), Var(0))
    ca = by_tag["Step3A"][0]
    ctx.equal((ca[0], len(ca)), ("CaptureAvoiding", 4), "Step3A head & arity")
    verify_outcome(ca[1], "Step3A openStep cap1", ctx, expected_head="openStep", expected_k=1, expected_term=cap1_term)
    verify_outcome(ca[2], "Step3A openEval cap1", ctx, expected_head="openEval", expected_k=1, expected_term=cap1_term)
    verify_outcome(ca[3], "Step3A openEval cap2", ctx, expected_head="openEval", expected_k=2, expected_term=cap2_term)
    k_cap1, res_cap1 = relay_sexp_to_open_term(ca[2][1][2])
    ctx.equal((k_cap1, res_cap1), (1, Abs(Var(1))), "Step3A cap1 outer var uncaptured (idx 1)")
    k_cap2, res_cap2 = relay_sexp_to_open_term(ca[3][1][2])
    ctx.equal((k_cap2, res_cap2), (2, Call(Var(1), Var(0))), "Step3A cap2 2-var order (Call x y)")

    # Step3B: Open neutral WHNF & Church plus on free vars
    ow = by_tag["Step3B"][0]
    ctx.equal((ow[0], len(ow)), ("OpenWHNF", 5), "Step3B head & arity")
    ctx.equal(ow[1], "True", "Step3B openWhnf (x Omega)")
    ctx.equal(ow[2], "NotDerived", "Step3B openStep (x Omega)")
    verify_outcome(ow[3], "Step3B openObserve 0 (x Omega)", ctx, expected_head="openObserve",
                   expected_fuel=0, expected_k=1, expected_term=Call(Var(0), Omega), expected_obs_kind="Value")
    verify_outcome(ow[4], "Step3B openEval (plus c2 c1 f x)", ctx, expected_head="openEval", expected_k=2)

    # Step4A: Cyclic divergence (Omega)
    cd = by_tag["Step4A"][0]
    ctx.equal((cd[0], len(cd)), ("CyclicDivergence", 7), "Step4A head & arity")
    verify_outcome(cd[1], "Step4A observe 0 Omega", ctx, expected_head="observe",
                   expected_fuel=0, expected_term=Omega, expected_obs_kind="Pending")
    verify_outcome(cd[2], "Step4A observe 3 Omega", ctx, expected_head="observe",
                   expected_fuel=3, expected_term=Omega, expected_obs_kind="Pending")
    verify_outcome(cd[3], "Step4A steps 1 Omega", ctx, expected_head="steps",
                   expected_fuel=1, expected_term=Omega)
    verify_path_outcome(cd[4], "Step4A Omega ~> Omega", ctx)
    ctx.equal(cd[5], "NotDerived", "Step4A eval Omega cycle detected")
    ctx.equal(cd[6], "NotDerived", "Step4A Omega ~>* I cycle detected")

    # Step4B: Growing divergence (Omega3) + Y I
    gd = by_tag["Step4B"][0]
    ctx.equal((gd[0], len(gd)), ("GrowingDivergence", 8), "Step4B head & arity")
    verify_outcome(gd[1], "Step4B steps 1 Omega3", ctx, expected_head="steps", expected_fuel=1, expected_term=Omega3)
    verify_outcome(gd[2], "Step4B steps 2 Omega3", ctx, expected_head="steps", expected_fuel=2, expected_term=Omega3)
    verify_outcome(gd[3], "Step4B observe 2 Omega3", ctx, expected_head="observe",
                   expected_fuel=2, expected_term=Omega3, expected_obs_kind="Pending")
    verify_path_outcome(gd[4], "Step4B Omega3 ~>* step2", ctx)
    ctx.equal(gd[5], ("Pending", "search"), "Step4B eval Omega3 bounded search pause")
    ctx.equal(gd[6], ("Pending", "search"), "Step4B Omega3 ~>* I bounded search pause")
    verify_outcome(gd[7], "Step4B observe 3 (Y I)", ctx, expected_head="observe",
                   expected_fuel=3, expected_term=Call(Y, I), expected_obs_kind="Pending")

    # Step5A: Exact result checks & altered input/fuel replay refusals
    ex = by_tag["Step5A"][0]
    ctx.equal(
        ex,
        ("ExactChecks", "True", "NotDerived", ("Rejected", "article"), ("Rejected", "article")),
        "Step5A exact checks & altered input/fuel replay",
    )

    # Step5B: Scoped receiver & boundary controls
    sb = by_tag["Step5B"][0]
    ctx.equal((sb[0], len(sb)), ("ScopedAndBoundaries", 11), "Step5B head & arity")
    verify_outcome(sb[1], "Step5B scoped eval K I Omega", ctx, expected_head="eval", expected_term=ki_omega)
    verify_outcome(sb[2], "Step5B scoped openEval cap1", ctx, expected_head="openEval",
                   expected_k=1, expected_term=cap1_term)
    ctx.equal(
        sb[3:],
        (
            ("Rejected", ("Scope", "eval", "0", '"Term"')),
            ("Rejected", ("Scope", "observe", "0", '"Fuel"')),
            ("Outside", "open"),
            ("Pending", "budget"),
            ("Pending", "search"),
            ("Outside", "judgment"),
            ("Outside", "relation"),
            ("Outside", "witness"),
        ),
        "Step5B scoped & boundary refusals",
    )
    return lines


# ---------------------------------------------------------------------------
# Pillar 2: Targeted Differential Corpus (combinators, 3-var capture, replay)
# ---------------------------------------------------------------------------

def build_standard_combinators() -> dict[str, Term]:
    i = Abs(Var(0))
    k = Abs(Abs(Var(1)))
    ki = Abs(Abs(Var(0)))
    s = Abs(Abs(Abs(Call(Call(Var(2), Var(0)), Call(Var(1), Var(0))))))
    b = Abs(Abs(Abs(Call(Var(2), Call(Var(1), Var(0))))))
    c = Abs(Abs(Abs(Call(Call(Var(2), Var(0)), Var(1)))))
    w = Abs(Abs(Call(Call(Var(1), Var(0)), Var(0))))
    w2 = Abs(Call(Var(0), Var(0)))
    omega = Call(w2, w2)
    y = Abs(Call(Abs(Call(Var(1), Call(Var(0), Var(0)))),
                 Abs(Call(Var(1), Call(Var(0), Var(0))))))
    return {"I": i, "K": k, "KI": ki, "S": s, "B": b, "C": c, "W": w, "Omega": omega, "Y": y}


def verify_targeted_corpus(binary: Path, ctx: CounterContext) -> None:
    comb = build_standard_combinators()
    I, K, KI, S, B, C, W, Omega, Y = (
        comb["I"], comb["K"], comb["KI"], comb["S"], comb["B"], comb["C"], comb["W"], comb["Omega"], comb["Y"]
    )
    # (k_free_vars, term, collide_names, label)
    cases: list[tuple[int, Term, bool, str]] = [
        # Closed combinator identities
        (0, Call(Call(Call(B, I), K), I), False, "B I K I"),
        (0, Call(Call(Call(C, K), Omega), I), False, "C K Omega I -> I (CBN skips Omega)"),
        (0, Call(Call(W, K), I), False, "W K I -> I"),
        (0, Call(Call(Call(S, K), Omega), I), False, "S K Omega I -> I (CBN skips Omega)"),
        # 1-var colliding capture traps
        (1, Call(Abs(Abs(Call(Var(1), Var(0)))), Call(Var(0), Var(0))), True, "1-var colliding self-app capture"),
        (1, Call(Abs(Abs(Abs(Call(Var(2), Call(Var(1), Var(0)))))), Var(0)), True, "1-var double binder colliding capture"),
        # 2-var and 3-var open terms (including neutral spines and nested capture)
        (2, Call(Call(Call(C, Var(1)), Var(0)), Omega), True, "2-var C x y Omega -> (x Omega) y"),
        (2, Call(Call(Call(B, Var(1)), Var(0)), Omega), False, "2-var B x y Omega -> x (y Omega)"),
        (3, Call(Call(Call(S, Var(2)), Var(1)), Var(0)), True, "3-var S x y z -> (x z) (y z)"),
        (3, Call(Abs(Abs(Abs(Call(Call(Var(2), Var(0)), Var(1))))), Call(Var(2), Var(1))), True, "3-var deep colliding capture"),
        (3, Call(Call(Var(2), Omega), Call(Var(1), Var(0))), False, "3-var already neutral WHNF"),
    ]

    prog = [
        "!(import! &self guest)",
        '!(bind! &svc (guest:open (document:text &source) "CBN"))',
        "(= (ask $q) (let (Guest $id $v $f) &svc ($f $q)))",
    ]
    step_counts: list[int] = []
    for idx_c, (k, term, collide, _lbl) in enumerate(cases):
        ctx.check(max_free_var(term) < k, f"targeted case {idx_c} well-scoped under {k} free vars")
        enc = open_term_to_relay(k, term, collide=collide)
        st, whnf_t, nsteps = eval_cbn(term, limit=24)
        ctx.equal(st, "whnf", f"targeted case {idx_c} terminates")
        step_counts.append(nsteps)
        # Construct an altered term distinct from whnf_t for replay refusal
        wrong_t = Call(whnf_t, Abs(Var(0))) if isinstance(whnf_t, Abs) else Abs(whnf_t)
        wrong_enc = open_term_to_relay(k, wrong_t)
        prog.append(f"!(bind! &tc{idx_c} (quote {enc}))")
        prog.append(f"!(bind! &tw{idx_c} (quote {wrong_enc}))")
        prog.append(
            f"!(let* (($tc &tc{idx_c}) ($tw &tw{idx_c})) "
            f"(TC{idx_c} "
            f"(let $r (ask (quote (Query Infer (openEval $tc) 120000))) "
            f"  (case $r (((Inferred $id $cl $art) "
            f"    (EvalCheck $cl (== (ask (quote (Query (Replay $art) $cl 120000))) (Checked $id)) "
            f"               (ask (quote (Query (Replay $art) (openEval $tc $tw) 120000))))) "
            f"    ($bad $bad)))) "
            f"(let $s (ask (quote (Query Infer (openSteps {fuel_to_relay(nsteps)} $tc) 120000))) "
            f"  (case $s (((Inferred $id $cl $art) $cl) ($bad $bad)))) "
            f"(car-atom (ask (quote (Query Infer (openSteps {fuel_to_relay(nsteps + 1)} $tc) 120000))))))"
        )
    lines = run_relay_code_with_source(binary, MODULE_FILE, "\n".join(prog) + "\n", cwd=ROOT)
    by_tag = parse_tags(lines, expected_tags=[f"TC{i}" for i in range(len(cases))])
    for idx_c, (k, term, _collide, lbl) in enumerate(cases):
        eval_chk, exact_steps_claim, too_many_steps = by_tag[f"TC{idx_c}"]
        ctx.equal(eval_chk[0], "EvalCheck", f"{lbl} EvalCheck head")
        verify_claim_against_oracle(
            eval_chk[1], f"{lbl} openEval", ctx,
            expected_head="openEval", expected_k=k, expected_term=term,
        )
        ctx.equal(eval_chk[2], "True", f"{lbl} replay accepted")
        ctx.equal(eval_chk[3], ("Rejected", "article"), f"{lbl} altered replay rejected")
        verify_claim_against_oracle(
            exact_steps_claim, f"{lbl} exact openSteps", ctx,
            expected_head="openSteps", expected_fuel=step_counts[idx_c], expected_k=k, expected_term=term,
        )
        ctx.equal(too_many_steps, "NotDerived", f"{lbl} steps(n+1) is NotDerived at WHNF")


# ---------------------------------------------------------------------------
# Pillar 3: Randomized Untyped Lambda Differential Fuzz (40 terms)
# ---------------------------------------------------------------------------

def random_term(rng: random.Random, depth: int, n_vars: int) -> Term:
    if depth <= 0:
        if n_vars > 0 and rng.random() < 0.7:
            return Var(rng.randrange(n_vars))
        return Abs(Var(0))
    pick = rng.random()
    if pick < 0.25 and n_vars > 0:
        return Var(rng.randrange(n_vars))
    if pick < 0.55:
        return Abs(random_term(rng, depth - 1, n_vars + 1))
    return Call(random_term(rng, depth - 1, n_vars), random_term(rng, depth - 1, n_vars))


def verify_randomized_differential(binary: Path, ctx: CounterContext) -> None:
    rng = random.Random(2026122805)
    terms: list[tuple[int, Term, int]] = []
    for i in range(40):
        k = i % 3  # 0, 1, or 2 free variables
        t = random_term(rng, depth=3 if i < 28 else 4, n_vars=k)
        f = rng.randrange(5)  # fuel 0..4
        terms.append((k, t, f))

    prog = [
        "!(import! &self guest)",
        '!(bind! &svc (guest:open (document:text &source) "CBN"))',
        "(= (ask $q) (let (Guest $id $v $f) &svc ($f $q)))",
    ]
    eval_checked = 0
    pending_checked = 0
    for idx_t, (k, t, f) in enumerate(terms):
        ctx.check(max_free_var(t) < k, f"fuzz {idx_t} well-scoped under {k} free vars")
        enc = open_term_to_relay(k, t, collide=(idx_t % 2 == 1))
        obs_kind, obs_term = observe_cbn(t, f)
        flipped_kind = "Pending" if obs_kind == "Value" else "Value"
        flipped_obs = open_obs_to_relay(k, flipped_kind, obs_term)
        st, _whnf, nsteps = eval_cbn(t, limit=12)
        do_eval = (st == "whnf" and nsteps <= 10)
        if do_eval:
            eval_checked += 1
        if obs_kind == "Pending":
            pending_checked += 1
        prog.append(f"!(bind! &rt{idx_t} (quote {enc}))")
        prog.append(f"!(bind! &rf{idx_t} (quote {flipped_obs}))")
        eval_part = (
            "(case (ask (quote (Query Infer (openEval $rt) 120000))) "
            "  (((Inferred $id $cl $art) $cl) ($bad $bad)))"
            if do_eval else "SkippedDivergent"
        )
        prog.append(
            f"!(let* (($rt &rt{idx_t}) ($rf &rf{idx_t})) "
            f"(FZ{idx_t} "
            f"(car-atom (ask (quote (Query Check (openWhnf $rt) 120000)))) "
            f"(case (ask (quote (Query Infer (openStep $rt) 120000))) "
            f"  (((Inferred $id $cl $art) (Stepped $cl)) ($other (car-atom $other)))) "
            f"(case (ask (quote (Query Infer (openObserve {fuel_to_relay(f)} $rt) 120000))) "
            f"  (((Inferred $id $cl $art) "
            f"    (ObsOut $cl (== (ask (quote (Query (Replay $art) $cl 120000))) (Checked $id)) "
            f"            (ask (quote (Query (Replay $art) (openObserve {fuel_to_relay(f)} $rt $rf) 120000))))) "
            f"   ($bad $bad))) "
            f"{eval_part}))"
        )

    ctx.check(eval_checked >= 25, f"expected >=25 terminating fuzz cases, got {eval_checked}")
    ctx.check(pending_checked >= 4, f"expected >=4 Pending fuzz cases, got {pending_checked}")

    lines = run_relay_code_with_source(binary, MODULE_FILE, "\n".join(prog) + "\n", cwd=ROOT, timeout=120)
    by_tag = parse_tags(lines, expected_tags=[f"FZ{i}" for i in range(len(terms))])
    for idx_t, (k, t, f) in enumerate(terms):
        whnf_tag, step_res, obs_res, eval_res = by_tag[f"FZ{idx_t}"]
        ctx.equal(whnf_tag, "Checked" if is_whnf(t) else "NotDerived", f"fuzz {idx_t} openWhnf")
        exp_step = step_cbn(t)
        if exp_step is None:
            ctx.equal(step_res, "NotDerived", f"fuzz {idx_t} openStep NotDerived")
        else:
            ctx.check(isinstance(step_res, tuple) and step_res[0] == "Stepped", f"fuzz {idx_t} Stepped")
            verify_claim_against_oracle(
                step_res[1], f"fuzz {idx_t} openStep", ctx,
                expected_head="openStep", expected_k=k, expected_term=t,
            )
        ctx.check(isinstance(obs_res, tuple) and obs_res[0] == "ObsOut", f"fuzz {idx_t} ObsOut")
        verify_claim_against_oracle(
            obs_res[1], f"fuzz {idx_t} openObserve", ctx,
            expected_head="openObserve", expected_fuel=f, expected_k=k, expected_term=t,
        )
        ctx.equal(obs_res[2], "True", f"fuzz {idx_t} openObserve replay accepted")
        ctx.equal(obs_res[3], ("Rejected", "article"), f"fuzz {idx_t} flipped Value/Pending rejected")
        if eval_res != "SkippedDivergent":
            verify_claim_against_oracle(
                eval_res, f"fuzz {idx_t} openEval", ctx,
                expected_head="openEval", expected_k=k, expected_term=t,
            )


# ---------------------------------------------------------------------------
# Pillar 4: Session Equivalence, Document Controls & Four-Surface Round-Trip
# ---------------------------------------------------------------------------

def verify_sessions_and_controls(binary: Path, baseline_lines: list[str], ctx: CounterContext) -> None:
    session_prog = """
!(import! &self guest)
!(bind! &doc (document:text &source))
!(bind! &cold (guest:open &doc "CBN"))
!(bind! &book (guest:book &doc))
!(bind! &book-open (let (Book $b) &book ($b (quote (Open "CBN")))))
!(bind! &prep (let (Book $b) &book ($b (quote (Prepare "CBN")))))
!(bind! &prep-open (let (Prepared $p) &prep ($p Open)))
!(bind! &prep-scoped (let (Prepared $p) &prep ($p (quote (Scoped ())))))
(= (run-batch (Guest $id $v $ask))
   (let* (($i (quote (Abs (fn x x))))
          ($k (quote (Abs (fn x (Abs (fn y x))))))
          ($w (quote (Abs (fn x (Call x x)))))
          ($o (quote (Call $w $w)))
          ($t (quote (Call (Call $k $i) $o)))
          ($c (quote (WithVar (fn x (Close (Call (Abs (fn y (Abs (fn x y)))) x))))))
          ((Inferred $a1 $c1 $p1) ($ask (quote (Query Infer (eval $t) 60000))))
          ((Inferred $a2 $c2 $p2) ($ask (quote (Query Infer (openEval $c) 60000))))
          ((Inferred $a3 $c3 $p3) ($ask (quote (Query Infer (observe (Succ Zero) $o) 60000))))
          ((Proved $a4 $w4) ($ask (quote (Proof Find "Term" $t ~>* $i 60000)))))
     (Batch $c1 $c2 $c3
            (== ($ask (quote (Query (Replay $p1) $c1 60000))) (Checked $id))
            (== ($ask (quote (Query (Replay $p2) $c2 60000))) (Checked $id))
            (== ($ask (quote (Query (Replay $p3) $c3 60000))) (Checked $id))
            (== ($ask (quote (Proof (Replay $w4) "Term" $t ~>* $i 60000))) (Checked $id)))))
(= (svc-id (Guest $id $v $f)) $id)
!(S1 (== (svc-id &cold) (svc-id &book-open))
     (== (svc-id &cold) (svc-id &prep-open))
     (== (svc-id &cold) (svc-id &prep-scoped)))
!(bind! &b-cold (run-batch &cold))
!(S0 &b-cold)
!(S2 (== &b-cold (run-batch &book-open))
     (== &b-cold (run-batch &prep-open))
     (== &b-cold (run-batch &prep-scoped)))
!(S3 (car-atom (guest:open &doc "Missing"))
     (car-atom (guest:open "not a valid module" "CBN"))
     (let (Prepared $p) &prep ($p (quote (Scoped (("Bogus" 0))))))
     (let (Guest $id $v $ask) &prep-scoped
       ($ask (quote (Query Check (openEval (Close Zero) (Close Zero)) 60000)))))
"""
    lines = run_relay_code_with_source(binary, MODULE_FILE, session_prog, cwd=ROOT)
    by_tag = parse_tags(lines, expected_tags=["S1", "S0", "S2", "S3"])
    ctx.equal(by_tag["S1"], ("True", "True", "False"), "session stamps: open routes equal, scoped distinct")
    comb = build_standard_combinators()
    ki_omega = Call(Call(comb["K"], comb["I"]), comb["Omega"])
    cap1_term = Call(Abs(Abs(Var(1))), Var(0))
    batch = by_tag["S0"][0]
    ctx.equal((batch[0], len(batch)), ("Batch", 8), "S0 baseline batch shape")
    verify_claim_against_oracle(batch[1], "S0 cold eval K I Omega", ctx, expected_head="eval", expected_term=ki_omega)
    verify_claim_against_oracle(batch[2], "S0 cold openEval cap1", ctx, expected_head="openEval",
                                expected_k=1, expected_term=cap1_term)
    verify_claim_against_oracle(batch[3], "S0 cold observe 1 Omega", ctx, expected_head="observe",
                                expected_fuel=1, expected_term=comb["Omega"], expected_obs_kind="Pending")
    ctx.equal(batch[4:], ("True", "True", "True", "True"), "S0 baseline batch all 4 replays True")
    ctx.equal(by_tag["S2"], ("True", "True", "True"), "all 4 session modes agree on verified batch")
    ctx.equal(
        by_tag["S3"],
        ("Refused", "Refused", ("Outside", "resets"), ("Rejected", ("Scope", "openEval", "0", '"OpenTerm"'))),
        "document & scoped negative controls",
    )

    # Four-surface syntax round-tripping on lambda_guest.metta
    with tempfile.TemporaryDirectory() as work:
        wdir = Path(work)
        for syn in ("pystyle", "spoken", "atoms"):
            rendered = print_relay_syntax(binary, EXAMPLE_FILE, syn, cwd=wdir)
            rt = wdir / f"lambda_guest.{syn}"
            rt.write_text(rendered, encoding="utf-8")
            got = run_relay_with_source(binary, MODULE_FILE.resolve(), rt, cwd=wdir, syntax=syn)
            ctx.equal(got, baseline_lines, f"four-surface round-trip {syn}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta", help="path to cetta executable")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    ctx = CounterContext()
    baseline_lines = verify_example(binary, ctx)
    verify_targeted_corpus(binary, ctx)
    verify_randomized_differential(binary, ctx)
    verify_sessions_and_controls(binary, baseline_lines, ctx)

    print(
        f"PASS: lambda_guest verified ({ctx.passed} checks: independent CBN evaluator, "
        "in-root & out-of-root example, 11 targeted combinator/3-var capture cases, "
        "40 randomized closed/open differential terms, 4 session modes, 4 surfaces, "
        "replay & boundary controls)"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
