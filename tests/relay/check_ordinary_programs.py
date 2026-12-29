#!/usr/bin/env python3
"""Independent truth oracle and verification suite for multi-argument recursive
equations, general multi-clause pattern equations (booleans, pairs, zero/succ,
nested fields, multiple argument positions, disjoint FirstOf and multi-route
overlapping AllOf), general explicit case, and multi-equation Space programs
in the Ordinary and ArgumentFirst Relay.module evaluations.

Verifies:
1. Standalone examples/relay/observations/ordinary_programs.metta across all
   ten sections (composed Space arithmetic, evaluation-order separation, stale
   and wrong replay refusals, shadowing, Bekic mutual recursion, refusals,
   multi-clause zero/(succ $k) equations, unmatched held calls vs explicit case,
   general boolean/pair/nested/multi-arg patterns, and multi-route overlapping
   equations & revised Spaces)
2. Independent substitution-based Python operational evaluator mirroring
   langdef/definitions/Relay.module (Ordinary & ArgumentFirst, exact Frontier,
   Reads history, BindWait continuation suspension, revisit resumption, closed
   Held terms, and Clause/Outcome/decide/pickFirst/joinAll/Dispatch semantics)
   differential-checked against compiled Program ASTs
3. Structural AST invariants: only emitted guest Evaluation constructors, full
   binder closedness, FirstOf for pairwise-disjoint clauses vs AllOf for
   overlapping clauses, structural AST equality across Space insertion orders
   for uniquely ordered DAGs and variable renaming, semantic invariance across
   swapped disjoint clauses and reversed mutual SCCs, zero Bekic factories on
   acyclic/non-cyclic shadowed programs, and single-copy bodies
4. Multi-argument recursion matrix (1, 2, and 3 arguments), partial application,
   first-class equation values, CBV sharing, direct comparison with real
   ordinary Relay, multiplicities, recoverable held calls on unmatched inputs
   vs NoneLeft on explicit case and matched-empty bodies
5. Shadowing, capture avoidance, cross-row variable isolation, open-variable
   non-mutation, revised Spaces, RequestReplay preservation & changed-destination
   refusals, and refusal of nonlinear patterns, arity mismatches, zero-arg,
   unsupported constructors/literals, malformed case arms, reserved/idx heads,
   forged Contextual terms, open sources/spaces/names, non-Space values, dead
   broken equations, and malformed inputs
6. ($ask Ports) inspection on both Plain and Scoped guests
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
RELAY_MODULE = ROOT / "langdef" / "definitions" / "Relay.module"
SEALED_MODULE = ROOT / "langdef" / "relay" / "Sealed.module"
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "ordinary_programs.metta"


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
# Total S-expression parser for Relay outputs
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
    binary: Path,
    path: Path,
    extra_args: list[str] | None = None,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    cmd = [str(binary), "--lang", "relay"]
    if extra_args:
        cmd.extend(extra_args)
    cmd.append(str(path))
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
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
            check(item != (), f"unexpected unit item () in non-unit line: {stripped!r}")
            rows.append(item)
    if expected_unit_lines is not None:
        check_eq(unit_lines, expected_unit_lines, f"expected {expected_unit_lines} unit lines from {path.name}")
    return rows


def run_relay_snippet(
    binary: Path,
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
            binary,
            Path(tf.name),
            extra_args=extra_args,
            expected_unit_lines=expected_unit_lines,
        )


def tagged_dict(section: tuple[Any, ...], expected_tag: str) -> dict[str, tuple[Any, ...]]:
    check(len(section) >= 1 and section[0] == expected_tag, f"expected {expected_tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 1, f"malformed entry {entry!r} in {expected_tag}")
        key = str(entry[0])
        check(key not in out, f"duplicate field {key!r} in {expected_tag}")
        out[key] = entry[1:]
    return out


def nat_sexp(n: int) -> Any:
    res: Any = "zero"
    for _ in range(n):
        res = ("succ", res)
    return res


# ---------------------------------------------------------------------------
# Strict AST Invariant Checker for Compiled Ordinary Guest Programs
# ---------------------------------------------------------------------------
# Only constructors actually emitted by guest:program / guest:equation /
# guest:invoke (excludes runtime-only ApplyValue, Branch, CasesNat,
# Inside, BindFrame, AskFor, Pair, AddValues).

EMITTED_GUEST_HEADS = frozenset({
    "Return", "Choose", "LetValue", "Call", "Next", "Together", "Plus", "succ",
    "Select", "MatchNat", "MatchNatOr",
    "Dispatch", "Accept", "OnZero", "OnSucc", "OnTrue", "OnFalse",
    "OnPair", "FirstOf", "AllOf",
    "Held", "Fn", "Rec", "Lam", "idx",
})
EMITTED_GUEST_ATOMS = frozenset({"zero", "Fail", True, False})


def verify_program_ast(node: Any, depth: int = 0) -> dict[str, int]:
    """Verify compiled Program uses ONLY emitted guest Evaluation constructors
    and has ZERO free de Bruijn indices (every idx < depth)."""
    counts: dict[str, int] = {}

    def walk(x: Any, d: int) -> None:
        if x in EMITTED_GUEST_ATOMS or isinstance(x, bool):
            if isinstance(x, str):
                counts[x] = counts.get(x, 0) + 1
            return
        if isinstance(x, tuple):
            check(len(x) >= 1, f"empty tuple inside Program AST: {x!r}")
            head = x[0]
            check(head in EMITTED_GUEST_HEADS, f"disallowed constructor {head!r} in compiled Program AST")
            counts[head] = counts.get(head, 0) + 1
            if head == "idx":
                check(len(x) == 2 and isinstance(x[1], int), f"malformed idx: {x!r}")
                check(0 <= x[1] < d, f"free de Bruijn index {x[1]} at binder depth {d}")
                return
            if head == "Lam":
                check(len(x) == 2, f"malformed Lam: {x!r}")
                walk(x[1], d + 1)
                return
            if head == "succ":
                check(len(x) == 2, f"malformed numeral: {x!r}")
            elif head == "Plus":
                check(len(x) == 3, f"malformed addition: {x!r}")
            elif head == "MatchNat":
                check(len(x) == 4 and isinstance(x[3], tuple) and x[3][0] == "Lam", f"malformed MatchNat: {x!r}")
            elif head == "MatchNatOr":
                check(
                    len(x) == 5
                    and isinstance(x[3], tuple) and x[3][0] == "Lam"
                    and isinstance(x[4], tuple) and x[4][0] == "Lam",
                    f"malformed MatchNatOr: {x!r}",
                )
            elif head == "Dispatch":
                check(len(x) == 3, f"malformed Dispatch: {x!r}")
            elif head == "Accept":
                check(len(x) == 2, f"malformed Accept: {x!r}")
            elif head in ("OnZero", "OnTrue", "OnFalse", "FirstOf", "AllOf"):
                check(len(x) == 3, f"malformed {head}: {x!r}")
            elif head == "OnSucc":
                check(len(x) == 3 and isinstance(x[2], tuple) and x[2][0] == "Lam", f"malformed OnSucc: {x!r}")
            elif head == "OnPair":
                check(
                    len(x) == 3
                    and isinstance(x[2], tuple) and x[2][0] == "Lam"
                    and isinstance(x[2][1], tuple) and x[2][1][0] == "Lam",
                    f"malformed OnPair: {x!r}",
                )
            elif head == "Held":
                check(len(x) == 2, f"malformed Held: {x!r}")
            for child in x[1:]:
                walk(child, d)
            return
        raise CheckFailure(f"unexpected atom {x!r} in compiled Program AST")

    walk(node, depth)
    return counts


def recover_held_call(val: Any) -> tuple[Any, list[Any], Any]:
    """Recover (callable_datum, [arg0, ..., arg_{k-1}], inner_program) from
    a Held(Call(...Call(Return(fn), Return(a0))..., Return(a_{k-1}))) datum."""
    check(isinstance(val, tuple) and len(val) == 2 and val[0] == "Held", f"expected Held datum, got {val!r}")
    inner = val[1]
    args_rev: list[Any] = []
    cur = inner
    while isinstance(cur, tuple) and len(cur) == 3 and cur[0] == "Call":
        arg_node = cur[2]
        check(
            isinstance(arg_node, tuple) and len(arg_node) == 2 and arg_node[0] == "Return",
            f"expected Return(arg) in held Call spine: {arg_node!r}",
        )
        args_rev.append(arg_node[1])
        cur = cur[1]
    check(len(args_rev) >= 1, f"held Call must have >=1 argument: {inner!r}")
    check(
        isinstance(cur, tuple) and len(cur) == 2 and cur[0] == "Return",
        f"expected Return(callable) at head of held Call spine: {cur!r}",
    )
    args_rev.reverse()
    return cur[1], args_rev, inner


# ---------------------------------------------------------------------------
# Independent Substitution-Based Python Operational Evaluator for Relay.module
# ---------------------------------------------------------------------------
# Mirrors langdef/definitions/Relay.module (Requests, Contexts, Evaluation,
# Ordinary, ArgumentFirst) directly on de Bruijn S-expressions:
# - Exact capture-avoiding de Bruijn shift/substitution (zero ClosureVal leaks,
#   zero dangling idx inside Held(Branch ...) or Held(ApplyValue ...))
# - Exact Inside / BindFrame / Here / BindWait continuation suspension
# - Exact resume and revisit semantics with Reads validation

def db_shift(node: Any, delta: int, cutoff: int = 0) -> Any:
    if isinstance(node, tuple) and len(node) >= 1:
        tag = node[0]
        if tag == "idx":
            k = node[1]
            return ("idx", k + delta) if k >= cutoff else node
        if tag == "Lam":
            return ("Lam", db_shift(node[1], delta, cutoff + 1))
        return (tag,) + tuple(db_shift(c, delta, cutoff) for c in node[1:])
    return node


def db_subst(node: Any, val: Any, depth: int = 0) -> Any:
    """Substitute closed or open de Bruijn term `val` for `(idx depth)`."""
    if isinstance(node, tuple) and len(node) >= 1:
        tag = node[0]
        if tag == "idx":
            k = node[1]
            if k == depth:
                return db_shift(val, depth, 0)
            if k > depth:
                return ("idx", k - 1)
            return node
        if tag == "Lam":
            return ("Lam", db_subst(node[1], val, depth + 1))
        return (tag,) + tuple(db_subst(c, val, depth) for c in node[1:])
    return node


def db_subst2(body: Any, outer_val: Any, inner_val: Any) -> Any:
    """Substitute outer binder (idx 1 := outer_val) and inner binder (idx 0 := inner_val)."""
    after_inner = db_subst(body, db_shift(inner_val, 1, 0), 0)
    return db_subst(after_inner, outer_val, 0)


def is_plain_data(v: Any) -> bool:
    if v == "zero":
        return True
    if isinstance(v, tuple) and len(v) >= 2 and v[0] in ("succ", "Pair", "Held"):
        return True
    return False


def is_bool_val(v: Any) -> bool:
    return isinstance(v, bool)


def is_fn_val(v: Any) -> bool:
    return isinstance(v, tuple) and len(v) == 2 and v[0] in ("Fn", "Rec")


def reads_current(world: dict[Any, Any], reads: Any) -> bool:
    if reads == "Start":
        return True
    if isinstance(reads, tuple) and len(reads) == 4 and reads[0] == "Read":
        q, a, rest = reads[1], reads[2], reads[3]
        return world.get(q) == a and reads_current(world, rest)
    raise CheckFailure(f"malformed Reads log: {reads!r}")


def eval_follow(
    world: dict[Any, Any],
    cont: Any,
    front: Any,
    arg_first: bool,
    fuel: int,
) -> Any:
    """Exact mirror of Relay.module Contexts.follow(w, c, f) -> g."""
    if fuel <= 0:
        raise CheckFailure("Python oracle exceeded fuel in follow")
    if cont == "Here":
        return front
    check(isinstance(cont, tuple) and len(cont) == 3 and cont[0] == "BindFrame", f"bad cont: {cont!r}")
    k_lam, rest_c = cont[1], cont[2]
    check(isinstance(k_lam, tuple) and k_lam[0] == "Lam", "BindFrame expects Lam")
    tag = front[0]
    if tag == "Answer":
        a, r = front[1], front[2]
        next_f = eval_run(world, r, db_subst(k_lam[1], a, 0), arg_first, fuel - 1)
        return eval_follow(world, rest_c, next_f, arg_first, fuel - 1)
    if tag == "NoneLeft":
        return front
    if tag == "Both":
        return (
            "Both",
            eval_follow(world, cont, front[1], arg_first, fuel - 1),
            eval_follow(world, cont, front[2], arg_first, fuel - 1),
        )
    if tag == "Wait":
        q, h_lam, r = front[1], front[2], front[3]
        check(isinstance(h_lam, tuple) and h_lam[0] == "Lam", "Wait expects Lam")
        # BindWait: Wait(q, ^y. Inside(h[y], BindFrame(k, rest_c)), r)
        # Shift BindFrame(k, rest_c) by +1 because it moves under ^y!
        shifted_cont = db_shift(cont, 1, 0)
        return ("Wait", q, ("Lam", ("Inside", h_lam[1], shifted_cont)), r)
    raise CheckFailure(f"unknown Frontier in follow: {front!r}")


def eval_decide(clause: Any, fuel: int = 8000) -> Any:
    """Exact mirror of Relay.module Evaluation decide/pickFirst/joinAll."""
    if fuel <= 0:
        raise CheckFailure("Python oracle exceeded fuel in decide")
    check(isinstance(clause, tuple) and len(clause) >= 2, f"malformed Clause: {clause!r}")
    tag = clause[0]
    if tag == "Accept":
        check(len(clause) == 2, f"malformed Accept: {clause!r}")
        return ("Matched", clause[1])
    if tag == "OnZero":
        check(len(clause) == 3, f"malformed OnZero: {clause!r}")
        return eval_decide(clause[2], fuel - 1) if clause[1] == "zero" else "Missed"
    if tag == "OnSucc":
        check(len(clause) == 3, f"malformed OnSucc: {clause!r}")
        x, k_lam = clause[1], clause[2]
        check(isinstance(k_lam, tuple) and k_lam[0] == "Lam", "OnSucc expects Lam")
        if isinstance(x, tuple) and len(x) == 2 and x[0] == "succ":
            return eval_decide(db_subst(k_lam[1], x[1], 0), fuel - 1)
        return "Missed"
    if tag == "OnTrue":
        check(len(clause) == 3, f"malformed OnTrue: {clause!r}")
        return eval_decide(clause[2], fuel - 1) if clause[1] is True else "Missed"
    if tag == "OnFalse":
        check(len(clause) == 3, f"malformed OnFalse: {clause!r}")
        return eval_decide(clause[2], fuel - 1) if clause[1] is False else "Missed"
    if tag == "OnPair":
        check(len(clause) == 3, f"malformed OnPair: {clause!r}")
        x, p_lam = clause[1], clause[2]
        check(
            isinstance(p_lam, tuple) and p_lam[0] == "Lam"
            and isinstance(p_lam[1], tuple) and p_lam[1][0] == "Lam",
            "OnPair expects two nested Lams",
        )
        if isinstance(x, tuple) and len(x) == 3 and x[0] == "Pair":
            return eval_decide(db_subst2(p_lam[1][1], x[1], x[2]), fuel - 1)
        return "Missed"
    if tag == "FirstOf":
        check(len(clause) == 3, f"malformed FirstOf: {clause!r}")
        o1 = eval_decide(clause[1], fuel - 1)
        return o1 if o1 != "Missed" else eval_decide(clause[2], fuel - 1)
    if tag == "AllOf":
        check(len(clause) == 3, f"malformed AllOf: {clause!r}")
        o1 = eval_decide(clause[1], fuel - 1)
        o2 = eval_decide(clause[2], fuel - 1)
        if o1 != "Missed" and o2 != "Missed":
            return ("Matched", ("Choose", o1[1], o2[1]))
        if o1 != "Missed":
            return o1
        if o2 != "Missed":
            return o2
        return "Missed"
    raise CheckFailure(f"unsupported Clause tag in oracle: {tag!r}")


def frontier_answers(front: Any) -> list[Any]:
    """Extract all Answer values from a Frontier in left-to-right order,
    preserving exact multiplicities."""
    tag = front[0]
    if tag == "Answer":
        return [front[1]]
    if tag == "NoneLeft":
        return []
    if tag == "Both":
        return frontier_answers(front[1]) + frontier_answers(front[2])
    raise CheckFailure(f"unexpected Frontier in frontier_answers: {front!r}")


def multiset(items: Any) -> dict[Any, int]:
    counts: dict[Any, int] = {}
    for x in items:
        counts[x] = counts.get(x, 0) + 1
    return counts


def eval_run(
    world: dict[Any, Any],
    reads: Any,
    prog: Any,
    arg_first: bool,
    fuel: int = 8000,
) -> Any:
    """Exact substitution-based mirror of Relay.module run(w, r, p) -> f."""
    if fuel <= 0:
        raise CheckFailure("Python oracle exceeded fuel in run")
    if prog == "Fail":
        return ("NoneLeft", reads)
    check(isinstance(prog, tuple) and len(prog) >= 1, f"invalid Program: {prog!r}")
    tag = prog[0]
    if tag == "Return":
        return ("Answer", prog[1], reads)
    if tag == "Choose":
        return (
            "Both",
            eval_run(world, reads, prog[1], arg_first, fuel - 1),
            eval_run(world, reads, prog[2], arg_first, fuel - 1),
        )
    if tag == "AskFor":
        q, k_lam = prog[1], prog[2]
        check(isinstance(k_lam, tuple) and k_lam[0] == "Lam", "AskFor expects Lam")
        if q in world:
            a = world[q]
            return eval_run(world, ("Read", q, a, reads), db_subst(k_lam[1], a, 0), arg_first, fuel - 1)
        return ("Wait", q, k_lam, reads)
    if tag == "Inside":
        f = eval_run(world, reads, prog[1], arg_first, fuel - 1)
        return eval_follow(world, prog[2], f, arg_first, fuel - 1)
    if tag == "LetValue":
        return eval_run(world, reads, ("Inside", prog[1], ("BindFrame", prog[2], "Here")), arg_first, fuel - 1)
    if tag == "Call":
        p, q = prog[1], prog[2]
        if not arg_first:
            # LetValue(p, ^a. LetValue(q_shifted, ^b. ApplyValue(idx 1, idx 0)))
            desugared = (
                "LetValue",
                p,
                ("Lam", ("LetValue", db_shift(q, 1, 0), ("Lam", ("ApplyValue", ("idx", 1), ("idx", 0))))),
            )
        else:
            # LetValue(q, ^b. LetValue(p_shifted, ^a. ApplyValue(idx 0, idx 1)))
            desugared = (
                "LetValue",
                q,
                ("Lam", ("LetValue", db_shift(p, 1, 0), ("Lam", ("ApplyValue", ("idx", 0), ("idx", 1))))),
            )
        return eval_run(world, reads, desugared, arg_first, fuel - 1)
    if tag == "ApplyValue":
        fn_v, arg_v = prog[1], prog[2]
        if is_plain_data(fn_v) or is_bool_val(fn_v):
            return ("Answer", ("Held", ("ApplyValue", fn_v, arg_v)), reads)
        if is_fn_val(fn_v):
            if fn_v[0] == "Fn":
                k_lam = fn_v[1]
                check(isinstance(k_lam, tuple) and k_lam[0] == "Lam", "Fn expects Lam")
                return eval_run(world, reads, db_subst(k_lam[1], arg_v, 0), arg_first, fuel - 1)
            if fn_v[0] == "Rec":
                outer_lam = fn_v[1]
                check(
                    isinstance(outer_lam, tuple)
                    and outer_lam[0] == "Lam"
                    and isinstance(outer_lam[1], tuple)
                    and outer_lam[1][0] == "Lam",
                    "Rec expects two nested Lams",
                )
                return eval_run(world, reads, db_subst2(outer_lam[1][1], fn_v, arg_v), arg_first, fuel - 1)
        raise CheckFailure(f"cannot apply value {fn_v!r}")
    if tag == "Next":
        return eval_run(
            world,
            reads,
            ("LetValue", prog[1], ("Lam", ("Return", ("succ", ("idx", 0))))),
            arg_first,
            fuel - 1,
        )
    if tag == "Plus":
        p, q = prog[1], prog[2]
        after = ("Lam", ("AddValues", ("idx", 1), ("idx", 0)))
        return eval_run(world, reads, ("LetValue", p, ("Lam", ("LetValue", db_shift(q, 1, 0), after))),
                        arg_first, fuel - 1)
    if tag == "AddValues":
        total = 0
        for value in prog[1:]:
            while isinstance(value, tuple) and len(value) == 2 and value[0] == "succ":
                total += 1
                value = value[1]
            check(value == "zero", f"non-natural operand: {value!r}")
        return ("Answer", nat_sexp(total), reads)
    if tag == "Together":
        p, q = prog[1], prog[2]
        return eval_run(
            world,
            reads,
            ("LetValue", p, ("Lam", ("LetValue", db_shift(q, 1, 0), ("Lam", ("Return", ("Pair", ("idx", 1), ("idx", 0))))))),
            arg_first,
            fuel - 1,
        )
    if tag == "Select":
        c, y, n = prog[1], prog[2], prog[3]
        return eval_run(
            world,
            reads,
            ("LetValue", c, ("Lam", ("Branch", ("idx", 0), db_shift(y, 1, 0), db_shift(n, 1, 0)))),
            arg_first,
            fuel - 1,
        )
    if tag == "Branch":
        c_v, y, n = prog[1], prog[2], prog[3]
        if c_v is True:
            return eval_run(world, reads, y, arg_first, fuel - 1)
        if c_v is False:
            return eval_run(world, reads, n, arg_first, fuel - 1)
        if is_plain_data(c_v) or is_fn_val(c_v):
            return ("Answer", ("Held", ("Branch", c_v, y, n)), reads)
        raise CheckFailure(f"unexpected Branch guard {c_v!r}")
    if tag == "MatchNat":
        p, z, k_lam = prog[1], prog[2], prog[3]
        return eval_run(
            world,
            reads,
            (
                "LetValue",
                p,
                ("Lam", ("CasesNat", ("idx", 0), db_shift(z, 1, 0), db_shift(k_lam, 1, 0), ("Lam", "Fail"))),
            ),
            arg_first,
            fuel - 1,
        )
    if tag == "MatchNatOr":
        p, z, k_lam, m_lam = prog[1], prog[2], prog[3], prog[4]
        return eval_run(
            world,
            reads,
            (
                "LetValue",
                p,
                (
                    "Lam",
                    (
                        "CasesNat",
                        ("idx", 0),
                        db_shift(z, 1, 0),
                        db_shift(k_lam, 1, 0),
                        db_shift(m_lam, 1, 0),
                    ),
                ),
            ),
            arg_first,
            fuel - 1,
        )
    if tag == "CasesNat":
        v, z, k_lam, m_lam = prog[1], prog[2], prog[3], prog[4]
        check(isinstance(k_lam, tuple) and k_lam[0] == "Lam", "CasesNat expects succ Lam")
        check(isinstance(m_lam, tuple) and m_lam[0] == "Lam", "CasesNat expects miss Lam")
        if v == "zero":
            return eval_run(world, reads, z, arg_first, fuel - 1)
        if isinstance(v, tuple) and len(v) == 2 and v[0] == "succ":
            return eval_run(world, reads, db_subst(k_lam[1], v[1], 0), arg_first, fuel - 1)
        return eval_run(world, reads, db_subst(m_lam[1], v, 0), arg_first, fuel - 1)
    if tag == "Dispatch":
        check(len(prog) == 3, f"malformed Dispatch: {prog!r}")
        outcome = eval_decide(prog[1], fuel - 1)
        if outcome == "Missed":
            return eval_run(world, reads, prog[2], arg_first, fuel - 1)
        check(isinstance(outcome, tuple) and len(outcome) == 2 and outcome[0] == "Matched", f"bad Outcome: {outcome!r}")
        return eval_run(world, reads, outcome[1], arg_first, fuel - 1)
    raise CheckFailure(f"unsupported Program tag in oracle: {tag!r}")


def eval_resume(world: dict[Any, Any], front: Any, arg_first: bool, fuel: int = 8000) -> Any:
    """Exact mirror of Relay.module Requests.resume(w, f) -> g."""
    tag = front[0]
    if tag in ("Answer", "NoneLeft"):
        check(reads_current(world, front[2 if tag == "Answer" else 1]), "resume requires current reads")
        return front
    if tag == "Wait":
        q, k_lam, r = front[1], front[2], front[3]
        check(reads_current(world, r), "resume Wait requires current reads")
        return eval_run(world, r, ("AskFor", q, k_lam), arg_first, fuel - 1)
    if tag == "Both":
        return (
            "Both",
            eval_resume(world, front[1], arg_first, fuel - 1),
            eval_resume(world, front[2], arg_first, fuel - 1),
        )
    raise CheckFailure(f"unknown Frontier in resume: {front!r}")


def eval_program(
    expr: Any,
    world: dict[Any, Any] | None = None,
    arg_first: bool = False,
) -> Any:
    return eval_run(world or {}, "Start", expr, arg_first=arg_first)


# ---------------------------------------------------------------------------
# Section 1: Verify standalone examples/relay/observations/ordinary_programs.metta
# ---------------------------------------------------------------------------

def verify_example_file(binary: Path) -> None:
    rows = run_relay_file(
        binary,
        EXAMPLE,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=101,
    )
    check_eq(len(rows), 10, "ordinary_programs.metta should emit exactly 10 sections")

    def obs(ans: Any) -> tuple[Any, ...]:
        return ("Observed", ans, True, ("Rejected", "article"))

    # 1. ComposedSection
    sec1 = tagged_dict(rows[0], "ComposedSection")
    exp_mul = nat_sexp(2 * (2 * 2))
    exp_part = nat_sexp(2 * (1 + 2))
    exp_cbv = ("Both", ("Answer", nat_sexp(0), "Start"), ("Answer", nat_sexp(2), "Start"))
    check_eq(sec1["NativeMul"], (exp_mul,), "NativeMul = 8")
    check_eq(sec1["MulOrd"], (obs(("Answer", exp_mul, "Start")),), "MulOrd = 8")
    check_eq(sec1["MulArg"], (obs(("Answer", exp_mul, "Start")),), "MulArg = 8")
    check_eq(sec1["MulFromSelfEq"], (True,), "Space &arith and selective &self compile identically")
    check_eq(sec1["PartialOrd"], (obs(("Answer", exp_part, "Start")),), "PartialOrd = 6")
    check_eq(sec1["PartialArg"], (obs(("Answer", exp_part, "Start")),), "PartialArg = 6")
    check_eq(sec1["CbvNative"], ((nat_sexp(0), nat_sexp(2)),), "CbvNative = (0 2)")
    check_eq(sec1["CbvOrd"], (obs(exp_cbv),), "CbvOrd preserves CBV sharing (0, 2)")
    check_eq(sec1["CbvArg"], (obs(exp_cbv),), "CbvArg preserves CBV sharing (0, 2)")
    check_eq(sec1["UnaryInvokeOrd"], (obs(("Answer", nat_sexp(2 * 2), "Start")),), "Unary invoke twice(2) = 4")
    check_eq(sec1["MultiInvokeOrd"], (obs(("Answer", nat_sexp(2 + 3), "Start")),), "Multi invoke Ordinary add(2, 3) = 5")
    check_eq(sec1["MultiInvokeArg"], (obs(("Answer", nat_sexp(2 + 3), "Start")),), "Multi invoke ArgumentFirst add(2, 3) = 5")

    # 2. OrderSection
    sec2 = tagged_dict(rows[1], "OrderSection")
    check_eq(sec2["DemandOrd"], (("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), True), "Ordinary: amb before empty")
    check_eq(sec2["DemandArg"], (("NoneLeft", "Start"), True), "ArgumentFirst: empty before amb")
    check_eq(sec2["CrossOrderRefused"], (("Rejected", "article"), ("Rejected", "article")), "Cross-order replay refused")
    check_eq(sec2["WaitKeyOrd"], (nat_sexp(0),), "Ordinary waits on first argument key zero")
    check_eq(sec2["WaitKeyArg"], (nat_sexp(1),), "ArgumentFirst waits on second argument key (succ zero)")
    check_eq(sec2["CrossWaitRefused"], (("Rejected", "article"),), "Cross-order Wait replay refused")
    ord_reads = ("Read", nat_sexp(1), nat_sexp(2), ("Read", nat_sexp(0), nat_sexp(1), "Start"))
    arg_reads = ("Read", nat_sexp(0), nat_sexp(1), ("Read", nat_sexp(1), nat_sexp(2), "Start"))
    check_eq(sec2["RevisitOrd"], (("Answer", nat_sexp(1 + 2), ord_reads), True), "Ordinary revisit answer + read log")
    check_eq(sec2["RevisitArg"], (("Answer", nat_sexp(1 + 2), arg_reads), True), "ArgumentFirst revisit answer + read log")
    check_eq(sec2["StaleWorldRefused"], (("Rejected", "article"),), "Stale world revisit replay refused")

    # 3. StaleReplaySection
    sec3 = tagged_dict(rows[2], "StaleReplaySection")
    check_eq(sec3["V1Answer"], (("Answer", exp_mul, "Start"), True), "V1 multiply answer")
    check_eq(sec3["V2Native"], (nat_sexp(0),), "V2 revised add makes multiply = 0 natively")
    check_eq(sec3["V2Answer"], (("Answer", nat_sexp(0), "Start"), True), "V2 guest multiply = 0")
    check_eq(sec3["StaleAtOld"], (("Rejected", "article"),), "V1 proof rejected on V2 program at old answer")
    check_eq(sec3["StaleAtNew"], (("Rejected", "article"),), "V1 proof rejected on V2 program at new answer")
    check_eq(sec3["WrongAnswer"], (("Rejected", "article"), ("Rejected", "article")), "Wrong answers rejected")

    # 4. ShadowSection
    sec4 = tagged_dict(rows[3], "ShadowSection")
    check_eq(sec4["FnShadow"], (nat_sexp(1), obs(("Answer", nat_sexp(1), "Start")), obs(("Answer", nat_sexp(1), "Start"))), "FnShadow")
    let_exp = ("Pair", nat_sexp(1), nat_sexp(2))
    check_eq(sec4["LetShadow"], (let_exp, obs(("Answer", let_exp, "Start")), obs(("Answer", let_exp, "Start"))), "LetShadow")
    check_eq(sec4["CaseZeroShadow"], (nat_sexp(2), obs(("Answer", nat_sexp(2), "Start"))), "CaseZeroShadow")
    cs_exp = ("Pair", nat_sexp(2), nat_sexp(1))
    check_eq(sec4["CaseSuccShadow"], (cs_exp, obs(("Answer", cs_exp, "Start")), obs(("Answer", cs_exp, "Start"))), "CaseSuccShadow")
    check_eq(sec4["NoFalseCycle"], (nat_sexp(2), obs(("Answer", nat_sexp(2), "Start"))), "NoFalseCycle")

    # 5. MutualSection
    sec5 = tagged_dict(rows[4], "MutualSection")
    eo_exp = ("Pair", 4 % 2 == 0, 3 % 2 == 1)
    m3_exp = ("Pair", 3 % 3 == 0, 2 % 3 == 0)
    mix_exp = nat_sexp(4 + 1)
    amb_exp = ("Both", ("Answer", 1 % 2 == 0, "Start"), ("Answer", 2 % 2 == 0, "Start"))
    check_eq(sec5["EvenOdd"], (eo_exp, obs(("Answer", eo_exp, "Start")), obs(("Answer", eo_exp, "Start"))), "EvenOdd")
    check_eq(sec5["Mod3"], (m3_exp, obs(("Answer", m3_exp, "Start")), obs(("Answer", m3_exp, "Start"))), "Mod3")
    check_eq(sec5["MixedMultiArg"], (mix_exp, obs(("Answer", mix_exp, "Start")), obs(("Answer", mix_exp, "Start"))), "MixedMultiArg")
    check_eq(sec5["MutualAmb"], (obs(amb_exp), obs(amb_exp)), "MutualAmb")

    # 6. RefusalsSection
    sec6 = tagged_dict(rows[5], "RefusalsSection")
    expected_refusals = {
        "DuplicateWantedName": ("Untranslated",),
        "DuplicateParam": ("Untranslated",),
        "NonlinearPattern": ("Untranslated", "Untranslated", "Untranslated"),
        "ArityMismatch": ("Untranslated", "Untranslated"),
        "UnsupportedPattern": ("Untranslated", "Untranslated", "Untranslated", "Untranslated"),
        "MalformedCase": ("Untranslated", "Untranslated", "Untranslated"),
        "CrossClauseVar": ("Untranslated",),
        "ZeroArgEq": ("Untranslated",),
        "ZeroArgLeafConflict": ("Untranslated",),
        "ReservedName": ("Untranslated", "Untranslated", "Untranslated"),
        "OpenRhs": ("Untranslated",),
        "OpenGoal": ("Untranslated",),
        "OpenSource": ("Untranslated", "Untranslated", "Untranslated"),
        "NonSpace": ("Untranslated", "Untranslated", "Untranslated"),
        "MissingNamedEq": ("Untranslated",),
        "UnknownCallee": ("Untranslated",),
        "DeadBrokenEqInSpace": ("Untranslated",),
        "EmptyInvokeArgs": ("Untranslated",),
        "BadSourceTag": ("Untranslated",),
        "ForgedContextual": ("Untranslated", "Untranslated", "Untranslated", "Untranslated", "Untranslated"),
    }
    check_eq(set(sec6.keys()), set(expected_refusals.keys()), "RefusalsSection fields")
    for k, exp_v in expected_refusals.items():
        check_eq(sec6[k], exp_v, f"Refusal {k}")

    # 7. MultiClauseSection
    sec7 = tagged_dict(rows[6], "MultiClauseSection")
    expected_s7_keys = {
        "NativeMul", "MulOrd", "MulArg", "CaseMulOrd",
        "MatchesRenamedAST", "MatchesSwappedSemantic", "CaseUsesDistinctEliminator",
        "NativeAlt3", "Alt3Ord", "Alt3Arg", "CaseAlt3Ord",
        "DemandOrd", "DemandArg",
        "EditV2Native", "EditV2Ans", "EditStaleOld", "EditStaleNew",
        "MutualNative", "MutualOrd", "MutualArg",
        "ShadowNative", "ShadowOrd", "ShadowArg",
    }
    check_eq(set(sec7.keys()), expected_s7_keys, "MultiClauseSection exact keys")
    mc_mul = nat_sexp(2 * 3)
    check_eq(sec7["NativeMul"], (mc_mul,), "MultiClause NativeMul = 6")
    check_eq(sec7["MulOrd"], (obs(("Answer", mc_mul, "Start")),), "MultiClause MulOrd = 6")
    check_eq(sec7["MulArg"], (obs(("Answer", mc_mul, "Start")),), "MultiClause MulArg = 6")
    check_eq(sec7["CaseMulOrd"], (obs(("Answer", mc_mul, "Start")),), "Explicit case MulOrd = 6")
    check_eq(sec7["MatchesRenamedAST"], (True,), "MultiClause renamed vars + reordered functions compile identically")
    check_eq(sec7["MatchesSwappedSemantic"], (True, True, True, True), "Swapped disjoint clauses & selective Space agree semantically")
    check_eq(sec7["CaseUsesDistinctEliminator"], (True,), "MultiClause Held fallback AST != explicit case Fail fallback AST")
    mc_alt = nat_sexp(3)
    check_eq(sec7["NativeAlt3"], (mc_alt,), "MultiClause NativeAlt3(1, 3, 3) = 3")
    check_eq(sec7["Alt3Ord"], (obs(("Answer", mc_alt, "Start")),), "MultiClause Alt3Ord = 3")
    check_eq(sec7["Alt3Arg"], (obs(("Answer", mc_alt, "Start")),), "MultiClause Alt3Arg = 3")
    check_eq(sec7["CaseAlt3Ord"], (obs(("Answer", mc_alt, "Start")),), "Explicit case Alt3Ord = 3")
    check_eq(sec7["DemandOrd"], (obs(("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start"))),), "MultiClause Ordinary demand")
    check_eq(sec7["DemandArg"], (obs(("NoneLeft", "Start")),), "MultiClause ArgumentFirst demand")
    mc_v2 = nat_sexp(8)
    check_eq(sec7["EditV2Native"], (mc_v2,), "MultiClause edited add-r makes mul-mc(2, 3) = 8 natively")
    check_eq(sec7["EditV2Ans"], (("Answer", mc_v2, "Start"), True), "MultiClause edited guest answer = 8")
    check_eq(sec7["EditStaleOld"], (("Rejected", "article"),), "MultiClause stale proof rejected at old answer")
    check_eq(sec7["EditStaleNew"], (("Rejected", "article"),), "MultiClause stale proof rejected at new answer")
    check_eq(sec7["MutualNative"], (("Pair", True, True),), "MultiClause MutualNative")
    check_eq(sec7["MutualOrd"], (obs(("Answer", ("Pair", True, True), "Start")),), "MultiClause MutualOrd")
    check_eq(sec7["MutualArg"], (obs(("Answer", ("Pair", True, True), "Start")),), "MultiClause MutualArg")
    sh_exp = ("Pair", nat_sexp(0), nat_sexp(2))
    check_eq(sec7["ShadowNative"], (sh_exp,), "MultiClause ShadowNative")
    check_eq(sec7["ShadowOrd"], (obs(("Answer", sh_exp, "Start")),), "MultiClause ShadowOrd")
    check_eq(sec7["ShadowArg"], (obs(("Answer", sh_exp, "Start")),), "MultiClause ShadowArg")

    # 8. UnmatchedCallSection
    sec8 = tagged_dict(rows[7], "UnmatchedCallSection")
    expected_s8_keys = {
        "DirectMcMiss", "DirectCaseMiss", "CaseMissGuest",
        "McMissRecover", "Slot0MissRecover", "Slot2MissRecover",
        "LazySkip", "LazyTake", "DupMissNative", "DupMissGuest",
        "SuspendMissOrd", "SuspendMissArg", "SuspendCaseMiss",
        "EditHeldDistinct", "EditMissReplay",
        "PartialDirectInert", "PartialCurriedOk", "PartialCurriedMiss",
        "Slot0PartialMiss", "Slot0MissEmpty",
    }
    check_eq(set(sec8.keys()), expected_s8_keys, "UnmatchedCallSection exact keys")
    check_eq(sec8["DirectMcMiss"], (("add-r", nat_sexp(1), True),), "Direct Relay multi-clause miss stays inert")
    check_eq(sec8["DirectCaseMiss"], ((),), "Direct Relay explicit case miss is empty")
    check_eq(sec8["CaseMissGuest"], (obs(("NoneLeft", "Start")), obs(("NoneLeft", "Start"))), "Guest explicit case miss is NoneLeft")
    check_eq(
        sec8["McMissRecover"],
        (True, nat_sexp(1), True, True, True, True, True, True, True, True),
        "Slot-1 miss recovers exact callable, args, and idempotent re-run in both policies",
    )
    check_eq(sec8["Slot0MissRecover"], (True, True, True, nat_sexp(1)), "Slot-0 miss recovers callable + args")
    check_eq(sec8["Slot2MissRecover"], (True, True, nat_sexp(1), ("Pair", "zero", True), False), "Slot-2 miss recovers callable + args")
    check_eq(sec8["LazySkip"], ("zero", obs(("Answer", "zero", "Start"))), "Lazy untaken miss branch skipped")
    check_eq(sec8["LazyTake"], (("add-r", nat_sexp(1), True), ("Pair", True, True)), "Lazy taken miss branch skips empty")
    check_eq(sec8["DupMissNative"], ((("add-r", "zero", True), ("add-r", "zero", True)),), "Direct Relay keeps duplicate misses")
    check_eq(sec8["DupMissGuest"], (("Pair", True, True),), "Guest keeps duplicate held-call occurrences")
    ord_miss_reads = ("Read", nat_sexp(1), True, ("Read", "zero", nat_sexp(1), "Start"))
    arg_miss_reads = ("Read", "zero", nat_sexp(1), ("Read", nat_sexp(1), True, "Start"))
    check_eq(sec8["SuspendMissOrd"], ("zero", True, ord_miss_reads), "Ordinary suspended non-Nat resumes to held call")
    check_eq(sec8["SuspendMissArg"], (nat_sexp(1), True, arg_miss_reads), "ArgumentFirst suspended non-Nat resumes to held call")
    check_eq(sec8["SuspendCaseMiss"], (("NoneLeft", ord_miss_reads),), "Suspended explicit case resumes to NoneLeft")
    check_eq(sec8["EditHeldDistinct"], (True, True, True), "Edited equation changes held callable and answer")
    check_eq(sec8["EditMissReplay"], (("Rejected", "article"),) * 4, "Edited/tampered/NoneLeft held-call replays all rejected")
    check_eq(sec8["PartialDirectInert"], ((("add-r", nat_sexp(1)), "zero"),), "Direct Relay partial application is inert")
    check_eq(sec8["PartialCurriedOk"], (obs(("Answer", nat_sexp(3), "Start")),), "Curried partial application succeeds on Nat")
    check_eq(sec8["PartialCurriedMiss"], (("Pair", True, True),), "Curried partial application holds on non-Nat")
    check_eq(sec8["Slot0PartialMiss"], (("Pair", True, ("Pair", True, ("Pair", nat_sexp(1), True))),), "Slot-0 partial holds once saturated")
    check_eq(sec8["Slot0MissEmpty"], ((), obs(("NoneLeft", "Start")), obs(("NoneLeft", "Start"))), "(mul-mc True (empty)) -> NoneLeft")

    # 9. GeneralPatternsSection
    sec9 = tagged_dict(rows[8], "GeneralPatternsSection")
    expected_s9_keys = {
        "BoolNot", "OnlyTrueHit", "OnlyTrueMiss", "FstInvoke",
        "NestedHits", "NestedPartialMiss", "DeepNested",
        "MultiSlotCombine", "MultiSlotMiss", "Route3Arg",
        "MutualPat", "ShadowNested", "CombineOrder", "CombineSuspend",
        "GeneralCase",
    }
    check_eq(set(sec9.keys()), expected_s9_keys, "GeneralPatternsSection exact keys")
    check_eq(sec9["BoolNot"], (("Pair", False, True), obs(("Answer", ("Pair", False, True), "Start")), obs(("Answer", ("Pair", False, True), "Start"))), "BoolNot")
    check_eq(sec9["OnlyTrueHit"], ("zero", obs(("Answer", "zero", "Start"))), "OnlyTrueHit")
    check_eq(sec9["OnlyTrueMiss"], (("only-true", False), ("Pair", False, True)), "OnlyTrueMiss holds False")
    check_eq(sec9["FstInvoke"], (obs(("Answer", True, "Start")), ("Pair", "zero", True)), "Single-clause pattern guest:invoke hit & held miss")
    nest_exp = ("Pair", nat_sexp(1), ("Pair", True, "zero"))
    check_eq(sec9["NestedHits"], (nest_exp, obs(("Answer", nest_exp, "Start")), obs(("Answer", nest_exp, "Start"))), "NestedHits")
    check_eq(sec9["NestedPartialMiss"], (("nested", ("Pair", True, "zero")), True, ("Pair", True, "zero"), True), "Nested partial miss recovers full outer call")
    deep_exp = ("Pair", "zero", ("Pair", True, nat_sexp(1)))
    check_eq(sec9["DeepNested"], (deep_exp, obs(("Answer", deep_exp, "Start")), obs(("Answer", deep_exp, "Start"))), "DeepNested")
    comb_exp = ("Pair", "zero", ("Pair", True, "zero"))
    check_eq(sec9["MultiSlotCombine"], (comb_exp, obs(("Answer", comb_exp, "Start")), obs(("Answer", comb_exp, "Start"))), "MultiSlotCombine")
    check_eq(sec9["MultiSlotMiss"], (("combine", False, True), True, False, True, True), "MultiSlotMiss recovers full args")
    check_eq(sec9["Route3Arg"], (("Pair", True, True), obs(("Answer", ("Pair", True, True), "Start")), obs(("Answer", ("Pair", True, True), "Start"))), "Route3Arg")
    check_eq(sec9["MutualPat"], (("Pair", True, False), obs(("Answer", ("Pair", True, False), "Start")), obs(("Answer", ("Pair", True, False), "Start"))), "MutualPat")
    sh_nest_exp = ("Pair", nat_sexp(1), "zero")
    check_eq(sec9["ShadowNested"], (sh_nest_exp, obs(("Answer", sh_nest_exp, "Start")), obs(("Answer", sh_nest_exp, "Start"))), "ShadowNested")
    check_eq(sec9["CombineOrder"], (obs(("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start"))), obs(("NoneLeft", "Start"))), "CombineOrder separates Ordinary vs ArgumentFirst")
    comb_o_reads = ("Read", nat_sexp(1), ("Pair", "zero", True), ("Read", "zero", False, "Start"))
    comb_a_reads = ("Read", "zero", False, ("Read", nat_sexp(1), ("Pair", "zero", True), "Start"))
    comb_m_reads = ("Read", nat_sexp(1), True, ("Read", "zero", False, "Start"))
    check_eq(
        sec9["CombineSuspend"],
        ("zero", nat_sexp(1), ("Answer", ("Pair", True, "zero"), comb_o_reads), ("Answer", ("Pair", True, "zero"), comb_a_reads), True, False, True, comb_m_reads),
        "CombineSuspend: both evaluation orders + held miss on resume",
    )
    check_eq(
        sec9["GeneralCase"],
        (
            obs(("Answer", "zero", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("NoneLeft", "Start")),
            obs(("Answer", "zero", "Start")),
            obs(("Answer", ("Pair", nat_sexp(1), nat_sexp(1)), "Start")),
        ),
        "GeneralCase: nested hit, misses, commit-on-empty, let/fn shadowing",
    )

    # 10. OverlapAndRevisionSection
    sec10 = tagged_dict(rows[9], "OverlapAndRevisionSection")
    expected_s10_keys = {
        "OvDirectBoth", "OvEqsOrd", "OvEqsArg", "OvSwapped",
        "OvSingleRoutes", "OvMiss", "OvCatchall",
        "DupMultiplicity", "SplitMultiplicity",
        "EmptyVsHeld", "EmptyOverlap",
        "ReviseNested", "ReviseAddOverlap",
    }
    check_eq(set(sec10.keys()), expected_s10_keys, "OverlapAndRevisionSection exact keys")
    ov_a, ov_b = ("Pair", "zero", "zero"), ("Pair", nat_sexp(1), True)
    ov_both = ("Both", ("Answer", ov_a, "Start"), ("Answer", ov_b, "Start"))
    ov_swap = ("Both", ("Answer", ov_b, "Start"), ("Answer", ov_a, "Start"))
    check_eq(multiset(sec10["OvDirectBoth"][0]), multiset([ov_a, ov_b]), "OvDirectBoth multiset")
    check_eq(sec10["OvEqsOrd"], (ov_both, True), "OvEqsOrd preserves exact order & multiplicity")
    check_eq(sec10["OvEqsArg"], (obs(ov_both),), "OvEqsArg agrees on exact order & multiplicity")
    check_eq(sec10["OvSwapped"], (ov_swap, True, ("Rejected", "article")), "OvSwapped flips Both order & refuses old proof")
    check_eq(
        sec10["OvSingleRoutes"],
        (obs(("Answer", ("Pair", "zero", nat_sexp(1)), "Start")), obs(("Answer", ("Pair", nat_sexp(1), False), "Start"))),
        "OvSingleRoutes",
    )
    check_eq(sec10["OvMiss"], (("ov", nat_sexp(1), False), nat_sexp(1), False, True), "OvMiss holds unmatched overlap call")
    ov2_dir, ov2_z_obs, ov2_t_obs = sec10["OvCatchall"]
    check_eq(multiset(ov2_dir), multiset(["zero", nat_sexp(1)]), "OvCatchall direct Relay multiset")
    check(ov2_z_obs[0] == "Observed" and ov2_z_obs[2] is True and ov2_z_obs[3] == ("Rejected", "article"), "OvCatchall guest proof")
    check_eq(multiset(frontier_answers(ov2_z_obs[1])), multiset(["zero", nat_sexp(1)]), "OvCatchall guest matches direct Relay multiset")
    check_eq(ov2_t_obs, obs(("Answer", ("succ", True), "Start")), "OvCatchall non-zero single route")
    dup_front = ("Both", ("Answer", "zero", "Start"), ("Answer", "zero", "Start"))
    check_eq(sec10["DupMultiplicity"], (("zero", "zero"), obs(dup_front), obs(dup_front)), "DupMultiplicity preserves exact multiplicity 2")
    sp_dir, sp_ord, sp_arg = sec10["SplitMultiplicity"]
    exp_split_ms = multiset(["zero", nat_sexp(1), nat_sexp(1), nat_sexp(2)])
    check_eq(multiset(sp_dir), exp_split_ms, "SplitMultiplicity direct Relay multiset [0,1,1,2]")
    check(sp_ord[0] == "Observed" and sp_ord[2] is True and sp_arg[0] == "Observed" and sp_arg[2] is True, "SplitMultiplicity guest replays")
    check_eq(multiset(frontier_answers(sp_ord[1])), exp_split_ms, "SplitMultiplicity Ordinary preserves [0,1,1,2]")
    check_eq(multiset(frontier_answers(sp_arg[1])), exp_split_ms, "SplitMultiplicity ArgumentFirst preserves [0,1,1,2]")
    check_eq(sec10["EmptyVsHeld"], ((), obs(("NoneLeft", "Start")), ("f-empty", True), True, True), "EmptyVsHeld separates matched-empty from held miss")
    eo_dir, eo_obs = sec10["EmptyOverlap"]
    check_eq(eo_dir, (nat_sexp(1),), "EmptyOverlap direct Relay = [1]")
    check(eo_obs[0] == "Observed" and eo_obs[2] is True and eo_obs[3] == ("Rejected", "article"), "EmptyOverlap guest replay")
    check_eq(frontier_answers(eo_obs[1]), [nat_sexp(1)], "EmptyOverlap guest frontier answers = [1] alongside NoneLeft")
    check_eq(
        sec10["ReviseNested"],
        (("Pair", "zero", True), ("Answer", ("Pair", True, "zero"), "Start"), True, ("Answer", ("Pair", "zero", True), "Start"), True, ("Rejected", "article"), ("Rejected", "article")),
        "ReviseNested invalidates V1 proof at both old and new answers",
    )
    ra_dir, ra_v1, ra_v1_ok, ra_v2, ra_v2_ok, ra_bad1, ra_bad2 = sec10["ReviseAddOverlap"]
    check_eq(multiset(ra_dir), multiset(["zero", nat_sexp(1)]), "ReviseAddOverlap direct Relay multiset")
    check_eq(ra_v1, ("Answer", "zero", "Start"), "ReviseAddOverlap V1 single answer")
    check_eq((ra_v1_ok, ra_v2_ok), (True, True), "ReviseAddOverlap proofs valid")
    check_eq(multiset(frontier_answers(ra_v2)), multiset(["zero", nat_sexp(1)]), "ReviseAddOverlap V2 multiplicity 2")
    check_eq((ra_bad1, ra_bad2), (("Rejected", "article"), ("Rejected", "article")), "ReviseAddOverlap invalidates V1 proof")


# ---------------------------------------------------------------------------
# Section 2 & 3: Structural AST Checks, DAG/Mutual Invariance, Multi-Arg
#                Matrix, Bekic & AskFor/Wait/revisit & Held Oracle Differential
# ---------------------------------------------------------------------------

def verify_ast_structure_and_differential_matrix(binary: Path) -> None:
    # Self-test the Python substitution oracle on BindWait, Held(Branch), and Held(ApplyValue)
    # so regressions in continuation suspension or closed Held substitution are impossible.
    w_next = eval_program(("Next", ("AskFor", "zero", ("Lam", ("Return", ("idx", 0))))), world={})
    check_eq(w_next[0], "Wait", "oracle preserves Wait under Next")
    check_eq(eval_resume({"zero": nat_sexp(2)}, w_next, arg_first=False), ("Answer", nat_sexp(3), ("Read", "zero", nat_sexp(2), "Start")), "oracle BindWait resumes Next cleanly")
    held_branch = eval_program(
        ("LetValue", ("Return", "zero"), ("Lam", ("Select", ("Return", "zero"), ("Return", ("idx", 0)), ("Return", "zero")))),
        world={},
    )
    check_eq(held_branch, ("Answer", ("Held", ("Branch", "zero", ("Return", "zero"), ("Return", "zero"))), "Start"), "oracle substitutes inside Held(Branch)")
    held_app = eval_program(("Call", ("Return", "zero"), ("Return", ("Fn", ("Lam", ("Return", ("idx", 0)))))), world={})
    check_eq(held_app, ("Answer", ("Held", ("ApplyValue", "zero", ("Fn", ("Lam", ("Return", ("idx", 0)))))), "Start"), "oracle keeps closed Fn S-expr in Held(ApplyValue)")

    snippet = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $o) &book ($o (Open "Ordinary"))))
!(bind! &arg (let (Book $o) &book ($o (Open "ArgumentFirst"))))

(= (run-both $prog)
   (let (Program $p) $prog
     (let* (((Guest $oid $os $oask) &ord)
            ((Guest $aid $as $aask) &arg)
            ((Inferred $k1 (run $wo $ro $co $oa) $op) ($oask (quote (Query Infer (run EmptyTable Start $p) 600000))))
            ((Inferred $k2 (run $wa $ra $ca $aa) $ap) ($aask (quote (Query Infer (run EmptyTable Start $p) 600000))))
            ($ook (== ($oask (quote (Query (Replay $op) (run EmptyTable Start $p $oa) 600000))) (Checked $oid)))
            ($aok (== ($aask (quote (Query (Replay $ap) (run EmptyTable Start $p $aa) 600000))) (Checked $aid))))
       (RunOut $p $oa $ook $aa $aok))))

; Three Spaces with identical uniquely-ordered DAG equations added in three orders.
!(bind! &sp1 (new-space))
!(add-atom &sp1 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))
!(add-atom &sp1 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp1 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))

!(bind! &sp2 (new-space))
!(add-atom &sp2 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))
!(add-atom &sp2 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp2 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))

!(bind! &sp3 (new-space))
!(add-atom &sp3 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp3 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))
!(add-atom &sp3 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))

; 3-argument recursive equation space.
!(bind! &tri-sp (new-space))
!(add-atom &tri-sp (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &tri-sp (quote (= (add3 $x $y $z) (case $x ((zero (add $y $z)) ((succ $k) (succ (add3 $k $y $z))))))))
!(add-atom &tri-sp (quote (= (tri $x $y $z)
   (case $x ((zero (case $y ((zero $z) ((succ $j) (succ (tri zero $j $z))))))
             ((succ $k) (succ (tri $k $y $z))))))))

; Non-cyclic shadowed space (fn caller shadows caller -> must produce 0 Bekic factories!).
!(bind! &nc-sp (new-space))
!(add-atom &nc-sp (quote (= (caller $x) (leaf-fn $x))))
!(add-atom &nc-sp (quote (= (leaf-fn $x) (App (fn caller (caller $x)) (fn v (succ v))))))

; Mutual spaces: (even, odd) AND reversed (odd, even), plus 3-way and mixed multi-arg!
!(bind! &mut-sp (new-space))
!(add-atom &mut-sp (quote (= (even $n) (case $n ((zero True) ((succ $k) (odd $k)))))))
!(add-atom &mut-sp (quote (= (odd $n) (case $n ((zero False) ((succ $k) (even $k)))))))

!(bind! &mut-rev (new-space))
!(add-atom &mut-rev (quote (= (odd $n) (case $n ((zero False) ((succ $k) (even $k)))))))
!(add-atom &mut-rev (quote (= (even $n) (case $n ((zero True) ((succ $k) (odd $k)))))))

!(bind! &m3-sp (new-space))
!(add-atom &m3-sp (quote (= (r0 $n) (case $n ((zero True) ((succ $k) (r1 $k)))))))
!(add-atom &m3-sp (quote (= (r1 $n) (case $n ((zero False) ((succ $k) (r2 $k)))))))
!(add-atom &m3-sp (quote (= (r2 $n) (case $n ((zero False) ((succ $k) (r0 $k)))))))

!(bind! &mix-sp (new-space))
!(add-atom &mix-sp (quote (= (even-add $n $acc) (case $n ((zero $acc) ((succ $k) (odd-add $k (succ $acc))))))))
!(add-atom &mix-sp (quote (= (odd-add $n $acc) (case $n ((zero zero) ((succ $k) (even-add $k (add (succ zero) $acc))))))))
!(add-atom &mix-sp (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))

; Insertion-order structural invariance across uniquely ordered DAG Spaces!
!(let $q (quote (multiply (succ (succ zero)) (twice (succ zero))))
   (OrderInv
     (guest:program (Space &sp1) $q)
     (guest:program (Space &sp2) $q)
     (guest:program (Space &sp3) $q)))

; Structural AST checks for non-cyclic shadow and mutual SCCs.
!(AstCheck non-cyclic (guest:program (Space &nc-sp) (quote (caller zero))))
!(AstCheck mutual2 (guest:program (Space &mut-sp) (quote (even (succ (succ zero))))))
!(AstCheck mutual3 (guest:program (Space &m3-sp) (quote (r0 (succ (succ (succ zero)))))))

; Multi-arg & composed & mutual Bekic differential matrix (Native + Ordinary + ArgumentFirst + Python AST oracle).
!(Case mul-0-3 (in &sp1 (multiply zero (succ (succ (succ zero)))))
       (run-both (guest:program (Space &sp1) (quote (multiply zero (succ (succ (succ zero))))))))
!(Case mul-2-3 (in &sp1 (multiply (succ (succ zero)) (succ (succ (succ zero)))))
       (run-both (guest:program (Space &sp1) (quote (multiply (succ (succ zero)) (succ (succ (succ zero))))))))
!(Case mul-3-2 (in &sp1 (multiply (succ (succ (succ zero))) (succ (succ zero))))
       (run-both (guest:program (Space &sp1) (quote (multiply (succ (succ (succ zero))) (succ (succ zero)))))))
!(Case add3-1-2-1 (in &tri-sp (add3 (succ zero) (succ (succ zero)) (succ zero)))
       (run-both (guest:program (Space &tri-sp) (quote (add3 (succ zero) (succ (succ zero)) (succ zero))))))
!(Case tri-2-1-2 (in &tri-sp (tri (succ (succ zero)) (succ zero) (succ (succ zero))))
       (run-both (guest:program (Space &tri-sp) (quote (tri (succ (succ zero)) (succ zero) (succ (succ zero)))))))
!(Case tri-invoke (in &tri-sp (tri (succ zero) (succ (succ zero)) (succ zero)))
       (run-both (guest:invoke (quote (= (tri $x $y $z)
         (case $x ((zero (case $y ((zero $z) ((succ $j) (succ (tri zero $j $z))))))
                   ((succ $k) (succ (tri $k $y $z)))))))
         (Arguments (quote ((succ zero) (succ (succ zero)) (succ zero)))))))
!(Case mutual-eo (in &mut-sp (Pair (even (succ (succ (succ zero)))) (odd (succ (succ (succ zero))))))
       (run-both (guest:program (Space &mut-sp) (quote (Pair (even (succ (succ (succ zero)))) (odd (succ (succ (succ zero)))))))))
!(Case mutual-eo-rev (in &mut-rev (Pair (even (succ (succ (succ zero)))) (odd (succ (succ (succ zero))))))
       (run-both (guest:program (Space &mut-rev) (quote (Pair (even (succ (succ (succ zero)))) (odd (succ (succ (succ zero)))))))))
!(Case mutual-m3 (in &m3-sp (Pair (r0 (succ (succ (succ zero)))) (r1 (succ (succ (succ zero))))))
       (run-both (guest:program (Space &m3-sp) (quote (Pair (r0 (succ (succ (succ zero)))) (r1 (succ (succ (succ zero)))))))))
!(Case mutual-mix (in &mix-sp (even-add (succ (succ (succ (succ zero)))) (succ zero)))
       (run-both (guest:program (Space &mix-sp) (quote (even-add (succ (succ (succ (succ zero)))) (succ zero))))))

; Higher-order, CBV sharing, order asymmetry, Held terms, and unary compat checks!
!(EvalOnly ho-first-class (run-both (guest:program (Space &sp1) (quote (App (fn f (f (succ (succ zero)))) twice)))))
!(EvalOnly ho-partial (run-both (guest:program (Space &sp1) (quote (let $inc (add (succ zero)) (Pair ($inc zero) ($inc (succ (succ zero)))))))))
!(EvalOnly cbv-let-share (run-both (guest:program (Space &sp1) (quote (let $n (amb zero (succ zero)) (add $n $n))))))
!(EvalOnly cbv-two-amb (run-both (guest:program (Space &sp1) (quote (add (amb zero (succ zero)) (amb zero (succ zero)))))))
!(EvalOnly order-amb-empty (run-both (guest:program (Space &sp1) (quote (add (amb zero (succ zero)) (empty))))))
!(EvalOnly order-empty-amb (run-both (guest:program (Space &sp1) (quote (add (empty) (amb zero (succ zero)))))))
!(EvalOnly non-nat-fail (run-both (guest:program (Space &sp1) (quote (add True zero)))))
!(EvalOnly nested-shadow (run-both (guest:program (Equations (quote ((= (f $x $y) (App (App (fn y (fn x (Pair x y))) $x) $y)))))
                                                  (quote (f (succ zero) (succ (succ zero)))))))
!(EvalOnly held-branch-let (run-both (guest:program (quote (let $x zero (if $x $x (succ $x)))))))
!(EvalOnly held-apply-fn (run-both (guest:program (quote (App zero (fn x x))))))
!(EvalOnly empty-eqs (run-both (guest:program (Equations ()) (quote (succ (succ zero))))))
!(EvalOnly unary-compat (run-both (guest:invoke (quote (= (dbl $n) (case $n ((zero zero) ((succ $k) (succ (succ (dbl $k)))))))) (quote (succ (succ (succ zero)))))))

; AskFor / Wait / revisit differential check through BOTH Relay and Python oracle!
!(let* (((Program $add-fn)
         (guest:equation (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y)))))))))
        ($ask-prog (quote (Call (Call $add-fn (AskFor zero (fn a (Return a))))
                                (AskFor (succ zero) (fn b (Return b))))))
        ((Guest $oid $os $oask) &ord)
        ((Guest $aid $as $aask) &arg)
        ((Inferred $ok1 (run $ow1 Start $op1 $owait) $op1p)
         ($oask (quote (Query Infer (run EmptyTable Start $ask-prog) 600000))))
        ((Inferred $ak1 (run $aw1 Start $ap1 $await) $ap1p)
         ($aask (quote (Query Infer (run EmptyTable Start $ask-prog) 600000))))
        ($fresh (quote (Bind zero (succ zero) (Bind (succ zero) (succ (succ zero)) EmptyTable))))
        ((Inferred $ok2 $ogoal $orev)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-prog $owait $fresh) 600000))))
        ((Inferred $ak2 $agoal $arev)
         ($aask (quote (Query Infer (revisit EmptyTable $ask-prog $await $fresh) 600000)))))
   (AskCheck $ask-prog $owait (index-atom $ogoal 5) $await (index-atom $agoal 5)))
"""
    rows = run_relay_snippet(
        binary,
        snippet,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=37,
    )
    check_eq(len(rows), 27, "AST & differential matrix emits 27 rows")

    # 1. Insertion-order structural invariance + acyclic AST structure!
    inv_row = rows[0]
    check_eq(inv_row[0], "OrderInv", "OrderInv tag")
    p1, p2, p3 = inv_row[1], inv_row[2], inv_row[3]
    check(p1[0] == "Program" and p2[0] == "Program" and p3[0] == "Program", "all 3 orderings compile to Program")
    check_eq(p1, p2, "sp1 == sp2 regardless of Space insertion order")
    check_eq(p2, p3, "sp2 == sp3 regardless of Space insertion order")
    arith_counts = verify_program_ast(p1[1])
    check_eq(arith_counts.get("Rec", 0), 3, "twice/add/multiply has exact 3 Recs (1 per equation)")
    check_eq(arith_counts.get("LetValue", 0), 6, "acyclic twice/add/multiply has 3 top-level + 3 case LetValues (0 Bekic factories)")
    check_eq(arith_counts.get("Dispatch", 0), 3, "twice/add/multiply emits 3 Dispatch nodes for explicit cases")
    check_eq(arith_counts.get("FirstOf", 0), 3, "explicit cases use FirstOf")
    check_eq(arith_counts.get("AllOf", 0), 0, "explicit cases emit 0 AllOf")
    check_eq(arith_counts.get("Fn", 0), 2, "only the 2 trailing params of add & multiply emit Fn")

    # 2. Non-cyclic shadow & mutual SCC AST checks!
    nc_row = rows[1]
    check(nc_row[0] == "AstCheck" and nc_row[1] == "non-cyclic" and nc_row[2][0] == "Program", "non-cyclic AstCheck")
    nc_counts = verify_program_ast(nc_row[2][1])
    check_eq(nc_counts.get("Rec", 0), 2, "non-cyclic shadow has 2 Recs")
    check_eq(nc_counts.get("LetValue", 0), 2, "non-cyclic shadow has exact 2 LetValues (0 Bekic factories)")

    m2_row = rows[2]
    check(m2_row[0] == "AstCheck" and m2_row[1] == "mutual2" and m2_row[2][0] == "Program", "mutual2 AstCheck")
    m2_counts = verify_program_ast(m2_row[2][1])
    check_eq(m2_counts.get("Rec", 0), 2, "2-way mutual SCC has exact 2 Recs (no duplicated bodies)")

    m3_row = rows[3]
    check(m3_row[0] == "AstCheck" and m3_row[1] == "mutual3" and m3_row[2][0] == "Program", "mutual3 AstCheck")
    m3_counts = verify_program_ast(m3_row[2][1])
    check_eq(m3_counts.get("Rec", 0), 3, "3-way mutual SCC has exact 3 Recs (no duplicated bodies)")

    # 3. Native + Ordinary + ArgumentFirst + Python AST oracle checks (including Bekic mutual & reversed mutual)!
    expected_cases = {
        "mul-0-3": nat_sexp(0 * 3),
        "mul-2-3": nat_sexp(2 * 3),
        "mul-3-2": nat_sexp(3 * 2),
        "add3-1-2-1": nat_sexp(1 + 2 + 1),
        "tri-2-1-2": nat_sexp(2 + 1 + 2),
        "tri-invoke": nat_sexp(1 + 2 + 1),
        "mutual-eo": ("Pair", False, True),
        "mutual-eo-rev": ("Pair", False, True),
        "mutual-m3": ("Pair", True, False),
        "mutual-mix": nat_sexp(4 + 1),
    }
    for row in rows[4:14]:
        check(row[0] == "Case" and len(row) == 4, f"malformed Case row {row!r}")
        tag, native_val, run_out = row[1], row[2], row[3]
        check(run_out[0] == "RunOut" and len(run_out) == 6, f"malformed RunOut {run_out!r}")
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        exp_val = expected_cases[tag]
        check_eq(native_val, exp_val, f"{tag}: native matches math")
        oracle_ord = eval_program(prog_ast, arg_first=False)
        oracle_arg = eval_program(prog_ast, arg_first=True)
        check_eq(ord_ans, ("Answer", exp_val, "Start"), f"{tag}: Ordinary matches math")
        check_eq(arg_ans, ("Answer", exp_val, "Start"), f"{tag}: ArgumentFirst matches math")
        check_eq(ord_ans, oracle_ord, f"{tag}: Ordinary matches independent Python AST oracle")
        check_eq(arg_ans, oracle_arg, f"{tag}: ArgumentFirst matches independent Python AST oracle")

    # 4. Higher-order, CBV sharing, asymmetric order, Held, shadowing, and unary compat checks!
    for row in rows[14:26]:
        check(row[0] == "EvalOnly" and len(row) == 3, f"malformed EvalOnly row {row!r}")
        tag, run_out = row[1], row[2]
        check(run_out[0] == "RunOut" and len(run_out) == 6, f"malformed RunOut {run_out!r}")
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        oracle_ord = eval_program(prog_ast, arg_first=False)
        oracle_arg = eval_program(prog_ast, arg_first=True)
        check_eq(ord_ans, oracle_ord, f"{tag}: Ordinary matches independent Python AST oracle")
        check_eq(arg_ans, oracle_arg, f"{tag}: ArgumentFirst matches independent Python AST oracle")

        if tag == "ho-first-class":
            check_eq(ord_ans, ("Answer", nat_sexp(4), "Start"), "first-class twice(2) = 4")
        elif tag == "ho-partial":
            check_eq(ord_ans, ("Answer", ("Pair", nat_sexp(1), nat_sexp(3)), "Start"), "partial inc(0)=1, inc(2)=3")
        elif tag == "cbv-let-share":
            check_eq(ord_ans, ("Both", ("Answer", nat_sexp(0), "Start"), ("Answer", nat_sexp(2), "Start")), "let sharing yields {0, 2}")
        elif tag == "cbv-two-amb":
            check_eq(
                ord_ans,
                (
                    "Both",
                    ("Both", ("Answer", nat_sexp(0), "Start"), ("Answer", nat_sexp(1), "Start")),
                    ("Both", ("Answer", nat_sexp(1), "Start"), ("Answer", nat_sexp(2), "Start")),
                ),
                "two distinct amb args yield 4 branches {0,1,1,2}",
            )
        elif tag == "order-amb-empty":
            check_eq(ord_ans, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "Ordinary: amb before empty")
            check_eq(arg_ans, ("NoneLeft", "Start"), "ArgumentFirst: empty before amb")
        elif tag == "order-empty-amb":
            check_eq(ord_ans, ("NoneLeft", "Start"), "Ordinary: empty before amb")
            check_eq(arg_ans, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "ArgumentFirst: amb before empty")
        elif tag == "non-nat-fail":
            check_eq(ord_ans, ("NoneLeft", "Start"), "non-nat scrutinee produces NoneLeft")
        elif tag == "nested-shadow":
            check_eq(ord_ans, ("Answer", ("Pair", nat_sexp(2), nat_sexp(1)), "Start"), "nested fn shadow yields (Pair 2 1)")
        elif tag == "held-branch-let":
            check_eq(
                ord_ans,
                ("Answer", ("Held", ("Branch", "zero", ("Return", "zero"), ("Next", ("Return", "zero")))), "Start"),
                "Held(Branch) under let substitutes bound variable cleanly",
            )
        elif tag == "held-apply-fn":
            check_eq(
                ord_ans,
                ("Answer", ("Held", ("ApplyValue", "zero", ("Fn", ("Lam", ("Return", ("idx", 0)))))), "Start"),
                "Held(ApplyValue) keeps closed Fn S-expr cleanly",
            )
        elif tag == "empty-eqs":
            check_eq(ord_ans, ("Answer", nat_sexp(2), "Start"), "empty Equations list compiles goal cleanly")
        elif tag == "unary-compat":
            check_eq(ord_ans, ("Answer", nat_sexp(6), "Start"), "unary guest:invoke backward compat dbl(3) = 6")

    # 5. AskFor / Wait / revisit differential check against the substitution oracle!
    ask_row = rows[26]
    check(isinstance(ask_row, tuple) and len(ask_row) == 6 and ask_row[0] == "AskCheck", f"malformed AskCheck {ask_row!r}")
    ask_prog, r_owait, r_ores, r_await, r_ares = ask_row[1:]
    o_owait = eval_program(ask_prog, world={}, arg_first=False)
    o_await = eval_program(ask_prog, world={}, arg_first=True)
    check_eq(r_owait, o_owait, "Ordinary Wait frontier (with BindWait continuation) matches Python oracle exactly")
    check_eq(r_await, o_await, "ArgumentFirst Wait frontier (with BindWait continuation) matches Python oracle exactly")
    fresh_world = {nat_sexp(0): nat_sexp(1), nat_sexp(1): nat_sexp(2)}
    check_eq(r_ores, eval_resume(fresh_world, o_owait, arg_first=False), "Ordinary revisit result matches Python oracle")
    check_eq(r_ares, eval_resume(fresh_world, o_await, arg_first=True), "ArgumentFirst revisit result matches Python oracle")


# ---------------------------------------------------------------------------
# Section 4b: Multi-Clause zero/(succ $k) AST Equivalence, Differential
#             Matrix (Slot 0/1/2, Mutual, Mixed, Demand & AskFor/Wait/revisit)
# ---------------------------------------------------------------------------

def verify_multi_clause_matrix(binary: Path) -> None:
    snippet = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $open) &book ($open (Open "Ordinary"))))
!(bind! &arg (let (Book $open) &book ($open (Open "ArgumentFirst"))))

(= (run-one (Guest $id $syn $ask) (Program $prog))
   (case ($ask (quote (Query Infer (run EmptyTable Start $prog) 600000)))
     (((Inferred $key (run $w $r $p $ans) $proof)
       (One $ans (== ($ask (quote (Query (Replay $proof) (run EmptyTable Start $prog $ans) 600000))) (Checked $id))))
      ($other $other))))

(= (run-both (Program $prog))
   (let* (((One $oa $ook) (run-one &ord (Program $prog)))
          ((One $aa $aok) (run-one &arg (Program $prog))))
     (RunOut $prog $oa $ook $aa $aok)))

!(bind! &mc-sp (new-space))
!(add-atom &mc-sp (quote (= (twice-mc zero) zero)))
!(add-atom &mc-sp (quote (= (twice-mc (succ $k)) (succ (succ (twice-mc $k))))))
!(add-atom &mc-sp (quote (= (add-r $x (succ $m)) (succ (add-r $x $m)))))
!(add-atom &mc-sp (quote (= (add-r $a zero) $a)))
!(add-atom &mc-sp (quote (= (mul-mc (succ $n) $y) (add-r $y (mul-mc $n $y)))))
!(add-atom &mc-sp (quote (= (mul-mc zero $z) zero)))
!(add-atom &mc-sp (quote (= (alt3 $u $v zero) $u)))
!(add-atom &mc-sp (quote (= (alt3 $p $q (succ $r)) (alt3 $q $p $r))))

!(bind! &mc-case-sp (new-space))
!(add-atom &mc-case-sp (quote (= (twice-mc $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice-mc $k)))))))))
!(add-atom &mc-case-sp (quote (= (add-r $x $y) (case $y ((zero $x) ((succ $m) (succ (add-r $x $m))))))))
!(add-atom &mc-case-sp (quote (= (mul-mc $x $y) (case $x ((zero zero) ((succ $n) (add-r $y (mul-mc $n $y))))))))
!(add-atom &mc-case-sp (quote (= (alt3 $a $b $c) (case $c ((zero $a) ((succ $r) (alt3 $b $a $r)))))))

!(bind! &mc-mut (new-space))
!(add-atom &mc-mut (quote (= (even-mc (succ $a)) (odd-mc $a))))
!(add-atom &mc-mut (quote (= (even-mc zero) True)))
!(add-atom &mc-mut (quote (= (odd-mc zero) False)))
!(add-atom &mc-mut (quote (= (odd-mc (succ $b)) (even-mc $b))))

!(bind! &mc-mut-case (new-space))
!(add-atom &mc-mut-case (quote (= (even-mc $n) (case $n ((zero True) ((succ $k) (odd-mc $k)))))))
!(add-atom &mc-mut-case (quote (= (odd-mc $n) (case $n ((zero False) ((succ $k) (even-mc $k)))))))

!(bind! &mc-mut-rev (new-space))
!(add-atom &mc-mut-rev (quote (= (odd-mc (succ $b)) (even-mc $b))))
!(add-atom &mc-mut-rev (quote (= (even-mc zero) True)))
!(add-atom &mc-mut-rev (quote (= (odd-mc zero) False)))
!(add-atom &mc-mut-rev (quote (= (even-mc (succ $a)) (odd-mc $a))))

!(bind! &mc-mix (new-space))
!(add-atom &mc-mix (quote (= (even-mix zero $acc) $acc)))
!(add-atom &mc-mix (quote (= (even-mix (succ $k) $acc) (odd-mix $k (succ $acc)))))
!(add-atom &mc-mix (quote (= (odd-mix $n $acc) (case $n ((zero zero) ((succ $j) (even-mix $j (succ $acc))))))))

!(bind! &mc-nc (new-space))
!(add-atom &mc-nc (quote (= (leaf-mc zero) zero)))
!(add-atom &mc-nc (quote (= (leaf-mc (succ $k)) (App (fn caller-mc (caller-mc $k)) (fn v (succ v))))))
!(add-atom &mc-nc (quote (= (caller-mc $n) (leaf-mc $n))))

!(McAstEq
   (guest:program (Space &mc-sp) (quote (mul-mc (succ (succ zero)) (succ (succ (succ zero))))))
   (guest:program (Space &mc-case-sp) (quote (mul-mc (succ (succ zero)) (succ (succ (succ zero))))))
   (guest:program (Space &mc-mut) (quote (even-mc (succ (succ zero)))))
   (guest:program (Space &mc-mut-case) (quote (even-mc (succ (succ zero)))))
   (guest:program (Space &mc-nc) (quote (caller-mc (succ zero)))))

!(McCase twice-0 (in &mc-sp (twice-mc zero))
         (run-both (guest:program (Space &mc-sp) (quote (twice-mc zero)))))
!(McCase twice-2 (in &mc-sp (twice-mc (succ (succ zero))))
         (run-both (guest:program (Space &mc-sp) (quote (twice-mc (succ (succ zero)))))))
!(McCase addr-0-0 (in &mc-sp (add-r zero zero))
         (run-both (guest:program (Space &mc-sp) (quote (add-r zero zero)))))
!(McCase addr-2-0 (in &mc-sp (add-r (succ (succ zero)) zero))
         (run-both (guest:program (Space &mc-sp) (quote (add-r (succ (succ zero)) zero)))))
!(McCase addr-0-2 (in &mc-sp (add-r zero (succ (succ zero))))
         (run-both (guest:program (Space &mc-sp) (quote (add-r zero (succ (succ zero)))))))
!(McCase addr-2-3 (in &mc-sp (add-r (succ (succ zero)) (succ (succ (succ zero)))))
         (run-both (guest:program (Space &mc-sp) (quote (add-r (succ (succ zero)) (succ (succ (succ zero))))))))
!(McCase mul-0-3 (in &mc-sp (mul-mc zero (succ (succ (succ zero)))))
         (run-both (guest:program (Space &mc-sp) (quote (mul-mc zero (succ (succ (succ zero))))))))
!(McCase mul-2-3 (in &mc-sp (mul-mc (succ (succ zero)) (succ (succ (succ zero)))))
         (run-both (guest:program (Space &mc-sp) (quote (mul-mc (succ (succ zero)) (succ (succ (succ zero))))))))
!(McCase mul-3-2 (in &mc-sp (mul-mc (succ (succ (succ zero))) (succ (succ zero))))
         (run-both (guest:program (Space &mc-sp) (quote (mul-mc (succ (succ (succ zero))) (succ (succ zero)))))))
!(McCase alt3-0 (in &mc-sp (alt3 (succ zero) (succ (succ zero)) zero))
         (run-both (guest:program (Space &mc-sp) (quote (alt3 (succ zero) (succ (succ zero)) zero)))))
!(McCase alt3-1 (in &mc-sp (alt3 (succ zero) (succ (succ zero)) (succ zero)))
         (run-both (guest:program (Space &mc-sp) (quote (alt3 (succ zero) (succ (succ zero)) (succ zero))))))
!(McCase alt3-2 (in &mc-sp (alt3 (succ zero) (succ (succ zero)) (succ (succ zero))))
         (run-both (guest:program (Space &mc-sp) (quote (alt3 (succ zero) (succ (succ zero)) (succ (succ zero)))))))
!(McCase alt3-3 (in &mc-sp (alt3 (succ zero) (succ (succ zero)) (succ (succ (succ zero)))))
         (run-both (guest:program (Space &mc-sp) (quote (alt3 (succ zero) (succ (succ zero)) (succ (succ (succ zero))))))))
!(McCase mut-eo (in &mc-mut (Pair (even-mc (succ (succ (succ zero)))) (odd-mc (succ (succ (succ zero))))))
         (run-both (guest:program (Space &mc-mut) (quote (Pair (even-mc (succ (succ (succ zero)))) (odd-mc (succ (succ (succ zero)))))))))
!(McCase mut-eo-rev (in &mc-mut-rev (Pair (even-mc (succ (succ (succ zero)))) (odd-mc (succ (succ (succ zero))))))
         (run-both (guest:program (Space &mc-mut-rev) (quote (Pair (even-mc (succ (succ (succ zero)))) (odd-mc (succ (succ (succ zero)))))))))
!(McCase mut-mix (in &mc-mix (even-mix (succ (succ (succ (succ zero)))) (succ zero)))
         (run-both (guest:program (Space &mc-mix) (quote (even-mix (succ (succ (succ (succ zero)))) (succ zero))))))
!(McCase nc-caller (in &mc-nc (caller-mc (succ zero)))
         (run-both (guest:program (Space &mc-nc) (quote (caller-mc (succ zero))))))

!(McEval ho-partial (run-both (guest:program (Space &mc-sp)
   (quote (let $inc (add-r (succ zero)) (Pair ($inc zero) ($inc (succ (succ zero)))))))))
!(McEval cbv-share (run-both (guest:program (Space &mc-sp)
   (quote (add-r (amb zero (succ zero)) (succ zero))))))
!(McEval order-amb-empty (run-both (guest:program (Space &mc-sp)
   (quote (add-r (amb zero (succ zero)) (empty))))))
!(McEval order-empty-amb (run-both (guest:program (Space &mc-sp)
   (quote (add-r (empty) (amb zero (succ zero)))))))
!(McEval non-nat-slot1 (run-both (guest:program (Space &mc-sp)
   (quote (add-r zero True)))))
!(McEval non-nat-pair (run-both (guest:program (Space &mc-sp)
   (quote (add-r zero (Pair zero zero))))))
!(McEval non-nat-fn (run-both (guest:program (Space &mc-sp)
   (quote (add-r zero (fn x x))))))
!(McEval pred-let-shadow (run-both (guest:program (Equations (quote (
   (= (step-sh zero) zero)
   (= (step-sh (succ $k)) (let $k (succ $k) (Pair $k (succ $k)))))))
   (quote (step-sh (succ zero))))))

; AskFor / Wait / revisit on multi-clause slot-1 add-r compiled from Equations!
!(let* (((Program (LetValue $addr-fn $ignore))
         (guest:program (Equations (quote ((= (add-r $x (succ $m)) (succ (add-r $x $m)))
                                           (= (add-r $a zero) $a)))) (quote zero)))
        ($ask-prog (quote (Call (Call $addr-fn (AskFor zero (fn a (Return a))))
                                (AskFor (succ zero) (fn b (Return b))))))
        ((Guest $oid $os $oask) &ord)
        ((Guest $aid $as $aask) &arg)
        ((Inferred $ok1 (run $ow1 Start $op1 $owait) $op1p)
         ($oask (quote (Query Infer (run EmptyTable Start $ask-prog) 600000))))
        ((Inferred $ak1 (run $aw1 Start $ap1 $await) $ap1p)
         ($aask (quote (Query Infer (run EmptyTable Start $ask-prog) 600000))))
        ($fresh (quote (Bind zero (succ zero) (Bind (succ zero) (succ (succ zero)) EmptyTable))))
        ((Inferred $ok2 $ogoal $orev)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-prog $owait $fresh) 600000))))
        ((Inferred $ak2 $agoal $arev)
         ($aask (quote (Query Infer (revisit EmptyTable $ask-prog $await $fresh) 600000)))))
   (McAskCheck $ask-prog $owait (index-atom $ogoal 5) $await (index-atom $agoal 5)))
"""
    rows = run_relay_snippet(
        binary,
        snippet,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=39,
    )
    check_eq(len(rows), 27, "multi-clause matrix emits 27 rows")

    # 1. Multi-clause uses MatchNatOr (distinct from explicit case MatchNat),
    #    while preserving zero Bekic factories on non-cyclic shadow and exact AST invariance!
    ast_row = rows[0]
    check_eq(ast_row[0], "McAstEq", "McAstEq tag")
    p_mc, p_case, pm_mc, pm_case, p_nc = ast_row[1:]
    for label, p in (("p_mc", p_mc), ("p_case", p_case), ("pm_mc", pm_mc), ("pm_case", pm_case), ("p_nc", p_nc)):
        check(isinstance(p, tuple) and len(p) == 2 and p[0] == "Program", f"{label} compiles to Program")
        verify_program_ast(p[1])
    mc_counts = verify_program_ast(p_mc[1])
    case_counts = verify_program_ast(p_case[1])
    check_eq(mc_counts.get("Dispatch", 0), 4, "multi-clause Space emits 4 Dispatch nodes")
    check_eq(mc_counts.get("FirstOf", 0), 4, "disjoint multi-clause Space emits 4 FirstOf nodes")
    check_eq(mc_counts.get("AllOf", 0), 0, "disjoint multi-clause Space emits 0 AllOf nodes")
    check_eq(mc_counts.get("Held", 0), 4, "multi-clause Space emits 4 Held fallbacks")
    check_eq(mc_counts.get("Fail", 0), 0, "multi-clause Space emits 0 Fail fallbacks")
    check_eq(case_counts.get("Dispatch", 0), 4, "explicit case Space emits 4 Dispatch nodes")
    check_eq(case_counts.get("FirstOf", 0), 4, "explicit case Space emits 4 FirstOf nodes")
    check_eq(case_counts.get("AllOf", 0), 0, "explicit case Space emits 0 AllOf nodes")
    check_eq(case_counts.get("Fail", 0), 4, "explicit case Space emits 4 Fail fallbacks")
    check_eq(case_counts.get("Held", 0), 0, "explicit case Space emits 0 Held fallbacks")
    check(p_mc != p_case, "multi-clause Held fallback AST differs from explicit case Fail fallback AST")
    check(pm_mc != pm_case, "multi-clause mutual Held AST differs from explicit case mutual Fail AST")
    nc_counts = verify_program_ast(p_nc[1])
    check_eq(nc_counts.get("Rec", 0), 2, "multi-clause non-cyclic shadow has 2 Recs")
    check_eq(nc_counts.get("LetValue", 0), 2, "multi-clause non-cyclic shadow has 2 LetValues (0 Bekic factories)")

    # 2. 17 Native + Ordinary + ArgumentFirst + Python AST oracle differential cases!
    expected_mc_cases = {
        "twice-0": nat_sexp(0),
        "twice-2": nat_sexp(4),
        "addr-0-0": nat_sexp(0),
        "addr-2-0": nat_sexp(2),
        "addr-0-2": nat_sexp(2),
        "addr-2-3": nat_sexp(5),
        "mul-0-3": nat_sexp(0),
        "mul-2-3": nat_sexp(6),
        "mul-3-2": nat_sexp(6),
        "alt3-0": nat_sexp(1),
        "alt3-1": nat_sexp(2),
        "alt3-2": nat_sexp(1),
        "alt3-3": nat_sexp(2),
        "mut-eo": ("Pair", False, True),
        "mut-eo-rev": ("Pair", False, True),
        "mut-mix": nat_sexp(5),
        "nc-caller": nat_sexp(1),
    }
    seen_mc: set[str] = set()
    for row in rows[1:18]:
        check(row[0] == "McCase" and len(row) == 4, f"malformed McCase row {row!r}")
        tag, native_val, run_out = row[1], row[2], row[3]
        check(tag in expected_mc_cases and tag not in seen_mc, f"unexpected/duplicate McCase {tag!r}")
        seen_mc.add(tag)
        check(run_out[0] == "RunOut" and len(run_out) == 6, f"malformed RunOut {run_out!r}")
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        exp_val = expected_mc_cases[tag]
        check_eq(native_val, exp_val, f"{tag}: direct Relay matches math")
        check_eq(ord_ans, ("Answer", exp_val, "Start"), f"{tag}: Ordinary matches math")
        check_eq(arg_ans, ("Answer", exp_val, "Start"), f"{tag}: ArgumentFirst matches math")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches Python AST oracle")
        check_eq(arg_ans, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches Python AST oracle")
    check_eq(seen_mc, set(expected_mc_cases.keys()), "all 17 McCase tags covered")

    # 3. 8 Higher-order / CBV / demand-order / non-Nat / pred-shadow differential cases!
    for row in rows[18:26]:
        check(row[0] == "McEval" and len(row) == 3, f"malformed McEval row {row!r}")
        tag, run_out = row[1], row[2]
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches Python AST oracle")
        check_eq(arg_ans, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches Python AST oracle")
        if tag == "ho-partial":
            check_eq(ord_ans, ("Answer", ("Pair", nat_sexp(1), nat_sexp(3)), "Start"), "multi-clause partial application")
        elif tag == "cbv-share":
            check_eq(ord_ans, ("Both", ("Answer", nat_sexp(1), "Start"), ("Answer", nat_sexp(2), "Start")), "multi-clause CBV sharing")
        elif tag == "order-amb-empty":
            check_eq(ord_ans, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "slot-1 Ordinary: amb before empty")
            check_eq(arg_ans, ("NoneLeft", "Start"), "slot-1 ArgumentFirst: empty before amb")
        elif tag == "order-empty-amb":
            check_eq(ord_ans, ("NoneLeft", "Start"), "slot-1 Ordinary: empty before amb")
            check_eq(arg_ans, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "slot-1 ArgumentFirst: amb before empty")
        elif tag in ("non-nat-slot1", "non-nat-pair", "non-nat-fn"):
            check_eq(ord_ans[0], "Answer", f"{tag}: Ordinary returns held Answer, not NoneLeft")
            check_eq(ord_ans[2], "Start", f"{tag}: Ordinary reads Start")
            check_eq(arg_ans, ord_ans, f"{tag}: ArgumentFirst returns identical held Answer")
            fn_v, got_args, inner_prog = recover_held_call(ord_ans[1])
            check(is_fn_val(fn_v) and fn_v[0] == "Rec", f"{tag}: recovered callable is actual Rec")
            exp_second = True if tag == "non-nat-slot1" else (("Pair", "zero", "zero") if tag == "non-nat-pair" else ("Fn", ("Lam", ("Return", ("idx", 0)))))
            check_eq(got_args, ["zero", exp_second], f"{tag}: recovered slot-order args")
            check_eq(eval_program(inner_prog, arg_first=False), ord_ans, f"{tag}: held inner Program is idempotent (Ordinary)")
            check_eq(eval_program(inner_prog, arg_first=True), ord_ans, f"{tag}: held inner Program is idempotent (ArgumentFirst)")
        elif tag == "pred-let-shadow":
            check_eq(ord_ans, ("Answer", ("Pair", nat_sexp(1), nat_sexp(2)), "Start"), "let shadowing $k inside (succ $k) clause")

    # 4. AskFor / Wait / revisit on slot-1 multi-clause add-r vs Python substitution oracle!
    ask_row = rows[26]
    check(isinstance(ask_row, tuple) and len(ask_row) == 6 and ask_row[0] == "McAskCheck", f"malformed McAskCheck {ask_row!r}")
    ask_prog, r_owait, r_ores, r_await, r_ares = ask_row[1:]
    o_owait = eval_program(ask_prog, world={}, arg_first=False)
    o_await = eval_program(ask_prog, world={}, arg_first=True)
    check_eq(r_owait[1], nat_sexp(0), "slot-1 multi-clause Ordinary waits on arg 0 (zero)")
    check_eq(r_await[1], nat_sexp(1), "slot-1 multi-clause ArgumentFirst waits on arg 1 (succ zero)")
    check_eq(r_owait, o_owait, "slot-1 multi-clause Ordinary Wait matches Python oracle")
    check_eq(r_await, o_await, "slot-1 multi-clause ArgumentFirst Wait matches Python oracle")
    fresh_world = {nat_sexp(0): nat_sexp(1), nat_sexp(1): nat_sexp(2)}
    check_eq(r_ores, eval_resume(fresh_world, o_owait, arg_first=False), "slot-1 multi-clause Ordinary revisit matches oracle")
    check_eq(r_ares, eval_resume(fresh_world, o_await, arg_first=True), "slot-1 multi-clause ArgumentFirst revisit matches oracle")


# ---------------------------------------------------------------------------
# Section 4c: Unmatched Equation Call Contract, Composable MatchNatOr,
#             Direct Relay Comparison, Suspension, Duplicates, Edits & Partials
# ---------------------------------------------------------------------------

def verify_unmatched_call_contract(binary: Path) -> None:
    # Oracle self-tests for composable MatchNatOr + AskFor/BindWait suspension.
    comp_prog = (
        "MatchNatOr",
        ("Choose", ("Return", "zero"), ("Choose", ("Return", nat_sexp(2)), ("Choose", ("Return", True), ("Return", False)))),
        ("Return", "zero"),
        ("Lam", ("Return", ("idx", 0))),
        ("Lam", ("Branch", ("idx", 0), ("Return", nat_sexp(1)), ("Return", ("Pair", "zero", "zero")))),
    )
    check_eq(
        eval_program(comp_prog, arg_first=False),
        (
            "Both",
            ("Answer", "zero", "Start"),
            (
                "Both",
                ("Answer", nat_sexp(1), "Start"),
                ("Both", ("Answer", nat_sexp(1), "Start"), ("Answer", ("Pair", "zero", "zero"), "Start")),
            ),
        ),
        "oracle evaluates composable MatchNatOr -> Branch in single scrutinee pass",
    )
    ask_or = (
        "MatchNatOr",
        ("AskFor", "zero", ("Lam", ("Return", ("idx", 0)))),
        ("Return", "zero"),
        ("Lam", ("Return", ("idx", 0))),
        ("Lam", ("Branch", ("idx", 0), ("Return", nat_sexp(1)), ("Return", ("Pair", "zero", "zero")))),
    )
    w_or = eval_program(ask_or, world={}, arg_first=False)
    check_eq(w_or[0], "Wait", "oracle suspends MatchNatOr scrutinee with BindWait")
    check_eq(
        eval_resume({"zero": nat_sexp(2)}, w_or, arg_first=False),
        ("Answer", nat_sexp(1), ("Read", "zero", nat_sexp(2), "Start")),
        "oracle resumes MatchNatOr to succ arm",
    )
    check_eq(
        eval_resume({"zero": True}, w_or, arg_first=False),
        ("Answer", nat_sexp(1), ("Read", "zero", True, "Start")),
        "oracle resumes MatchNatOr to Branch fallback on True",
    )
    check_eq(
        eval_resume({"zero": False}, w_or, arg_first=False),
        ("Answer", ("Pair", "zero", "zero"), ("Read", "zero", False, "Start")),
        "oracle resumes MatchNatOr to Branch fallback on False",
    )

    snippet = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $open) &book ($open (Open "Ordinary"))))
!(bind! &arg (let (Book $open) &book ($open (Open "ArgumentFirst"))))

(= (run-one (Guest $id $syn $ask) (Program $prog))
   (case ($ask (quote (Query Infer (run EmptyTable Start $prog) 600000)))
     (((Inferred $key (run $w $r $p $ans) $proof)
       (One $ans (== ($ask (quote (Query (Replay $proof) (run EmptyTable Start $prog $ans) 600000))) (Checked $id)) $proof))
      ($other $other))))

(= (run-both (Program $prog))
   (let* (((One $oa $ook $op) (run-one &ord (Program $prog)))
          ((One $aa $aok $ap) (run-one &arg (Program $prog))))
     (RunOut $prog $oa $ook $aa $aok)))

!(bind! &u-sp (new-space))
!(add-atom &u-sp (quote (= (f1 zero) zero)))
!(add-atom &u-sp (quote (= (f1 (succ $k)) $k)))
!(add-atom &u-sp (quote (= (add-r $x (succ $m)) (succ (add-r $x $m)))))
!(add-atom &u-sp (quote (= (add-r $a zero) $a)))
!(add-atom &u-sp (quote (= (mul-mc (succ $n) $y) (add-r $y (mul-mc $n $y)))))
!(add-atom &u-sp (quote (= (mul-mc zero $z) zero)))
!(add-atom &u-sp (quote (= (alt3 $u $v zero) $u)))
!(add-atom &u-sp (quote (= (alt3 $p $q (succ $r)) (alt3 $q $p $r))))

!(bind! &u-v2 (new-space))
!(add-atom &u-v2 (quote (= (add-r $x (succ $m)) (succ (add-r $x $m)))))
!(add-atom &u-v2 (quote (= (add-r $a zero) (succ $a))))

!(bind! &u-case (new-space))
!(add-atom &u-case (quote (= (add-c $x $y) (case $y ((zero $x) ((succ $m) (succ (add-c $x $m))))))))

!(bind! &u-mut (new-space))
!(add-atom &u-mut (quote (= (even-mc (succ $a)) (odd-mc $a))))
!(add-atom &u-mut (quote (= (even-mc zero) True)))
!(add-atom &u-mut (quote (= (odd-mc zero) False)))
!(add-atom &u-mut (quote (= (odd-mc (succ $b)) (even-mc $b))))

!(bind! &u-mix (new-space))
!(add-atom &u-mix (quote (= (even-mix zero $acc) $acc)))
!(add-atom &u-mix (quote (= (even-mix (succ $k) $acc) (odd-mix $k (succ $acc)))))
!(add-atom &u-mix (quote (= (odd-mix $n $acc) (case $n ((zero zero) ((succ $j) (even-mix $j (succ $acc))))))))

; Compile actual runtime callable values for exact equality against recovered held callables.
!(Callable f1 (run-both (guest:program (Space &u-sp (quote (f1))) (quote f1))))
!(Callable add-r (run-both (guest:program (Space &u-sp (quote (add-r))) (quote add-r))))
!(Callable add-r-v2 (run-both (guest:program (Space &u-v2 (quote (add-r))) (quote add-r))))
!(Callable mul-mc (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote mul-mc))))
!(Callable alt3 (run-both (guest:program (Space &u-sp (quote (alt3))) (quote alt3))))
!(Callable even-mc (run-both (guest:program (Space &u-mut) (quote even-mc))))
!(Callable odd-mc (run-both (guest:program (Space &u-mut) (quote odd-mc))))
!(Callable even-mix (run-both (guest:program (Space &u-mix) (quote even-mix))))

; 1. Unmatched calls across slots 0, 1, 2, mutual SCCs, mixed SCCs, and direct Relay comparison!
!(Miss f1-true (in &u-sp (f1 True))
       (run-both (guest:program (Space &u-sp (quote (f1))) (quote (f1 True)))))
!(Miss f1-pair (in &u-sp (f1 (Pair zero zero)))
       (run-both (guest:program (Space &u-sp (quote (f1))) (quote (f1 (Pair zero zero))))))
!(Miss f1-fn (in &u-sp (f1 (fn x x)))
       (run-both (guest:program (Space &u-sp (quote (f1))) (quote (f1 (fn x x))))))
!(Miss addr-true (in &u-sp (add-r (succ zero) True))
       (run-both (guest:program (Space &u-sp (quote (add-r))) (quote (add-r (succ zero) True)))))
!(Miss addr-evalarg (in &u-sp (add-r (succ zero) (if True False zero)))
       (run-both (guest:program (Space &u-sp (quote (add-r))) (quote (add-r (succ zero) (if True False zero))))))
!(Miss mul-true (in &u-sp (mul-mc True (succ zero)))
       (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote (mul-mc True (succ zero))))))
!(Miss alt3-false (in &u-sp (alt3 (succ zero) (Pair zero True) False))
       (run-both (guest:program (Space &u-sp (quote (alt3))) (quote (alt3 (succ zero) (Pair zero True) False)))))
!(Miss even-true (in &u-mut (even-mc True))
       (run-both (guest:program (Space &u-mut) (quote (even-mc True)))))
!(Miss odd-false (in &u-mut (odd-mc False))
       (run-both (guest:program (Space &u-mut) (quote (odd-mc False)))))
!(Miss even-mix-true (in &u-mix (even-mix True (succ zero)))
       (run-both (guest:program (Space &u-mix) (quote (even-mix True (succ zero))))))

; 2. Interleaved/renamed AST invariance & swapped-clause semantic equivalence!
!(SwappedEq
   (guest:program (Equations (quote ((= (add-r $a zero) $a)
                                     (= (mul-mc (succ $k) $y) (add-r $y (mul-mc $k $y)))
                                     (= (add-r $x (succ $m)) (succ (add-r $x $m)))
                                     (= (mul-mc zero $z) zero)))) (quote (mul-mc True (succ zero))))
   (guest:program (Equations (quote ((= (mul-mc (succ $n) $w) (add-r $w (mul-mc $n $w)))
                                     (= (add-r $q zero) $q)
                                     (= (mul-mc zero $u) zero)
                                     (= (add-r $p (succ $j)) (succ (add-r $p $j)))))) (quote (mul-mc True (succ zero))))
   (run-both (guest:program (Equations (quote ((= (mul-mc zero $u) zero)
                                               (= (add-r $p (succ $j)) (succ (add-r $p $j)))
                                               (= (mul-mc (succ $n) $w) (add-r $w (mul-mc $n $w)))
                                               (= (add-r $q zero) $q)))) (quote (mul-mc (succ (succ zero)) (succ (succ (succ zero))))))))

; 3. Explicit case vs multi-clause, lazy untaken branches, composition, over-application & partials!
!(CaseSep case-true (answers:values (reify (in &u-case (add-c (succ zero) True))))
          (run-both (guest:program (Space &u-case) (quote (add-c (succ zero) True)))))
!(CaseSep case-on-miss (answers:values (reify (in &u-sp (case (f1 True) ((zero zero) ((succ $k) $k))))))
          (run-both (guest:program (Space &u-sp (quote (f1))) (quote (case (f1 True) ((zero zero) ((succ $k) $k)))))))
!(CaseSep lazy-skip (in &u-sp (if True zero (add-r (succ zero) True)))
          (run-both (guest:program (Space &u-sp (quote (add-r))) (quote (if True zero (add-r (succ zero) True))))))
!(CaseSep lazy-take (in &u-sp (if True (add-r (succ zero) True) (empty)))
          (run-both (guest:program (Space &u-sp (quote (add-r))) (quote (if True (add-r (succ zero) True) (empty))))))
!(CaseSep nest-miss (in &u-sp (f1 (f1 True)))
          (run-both (guest:program (Space &u-sp (quote (f1))) (quote (f1 (f1 True))))))
!(CaseSep over-app (in &u-sp ((f1 True) zero))
          (run-both (guest:program (Space &u-sp (quote (f1))) (quote ((f1 True) zero)))))
!(CaseSep carry-miss (in &u-sp (add-r (f1 True) (succ zero)))
          (run-both (guest:program (Space &u-sp (quote (f1 add-r))) (quote (add-r (f1 True) (succ zero))))))
!(CaseSep partial-slot0-val (in &u-sp (mul-mc True))
          (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote (mul-mc True)))))
!(CaseSep partial-slot0-apply (in &u-sp ((mul-mc True) (succ zero)))
          (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote (let $bad (mul-mc True) ($bad (succ zero)))))))
!(CaseSep partial-slot0-empty (answers:values (reify (in &u-sp (mul-mc True (empty)))))
          (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote (mul-mc True (empty))))))
!(CaseSep partial-empty-true (answers:values (reify (in &u-sp (mul-mc (empty) True))))
          (run-both (guest:program (Space &u-sp (quote (add-r mul-mc))) (quote (mul-mc (empty) True)))))
!(CaseSep partial-slot1-miss (in &u-sp ((add-r (succ zero)) True))
          (run-both (guest:program (Space &u-sp (quote (add-r))) (quote (let $inc (add-r (succ zero)) ($inc True))))))

; 4. Duplicate miss occurrences & order-sensitive cross-policy replay refusal!
!(let* (($p-dup2 (guest:program (Space &u-sp (quote (add-r))) (quote (add-r (amb zero zero) True))))
        ($p-dup4 (guest:program (Space &u-sp (quote (add-r))) (quote (add-r (amb zero (succ zero)) (amb True False)))))
        ((One $o4 $o4ok $o4p) (run-one &ord $p-dup4))
        ((One $a4 $a4ok $a4p) (run-one &arg $p-dup4))
        ((Guest $oid $os $oask) &ord)
        ((Guest $aid $as $aask) &arg)
        ((Program $p4-ast) $p-dup4)
        ($cross-oa ($aask (quote (Query (Replay $o4p) (run EmptyTable Start $p4-ast $o4) 600000))))
        ($cross-ao ($oask (quote (Query (Replay $a4p) (run EmptyTable Start $p4-ast $a4) 600000)))))
   (DupCheck (answers:values (reify (in &u-sp (add-r (amb zero zero) True))))
             (run-both $p-dup2)
             (answers:values (reify (in &u-sp (add-r (amb zero (succ zero)) (amb True False)))))
             (RunOut $p4-ast $o4 $o4ok $a4 $a4ok)
             $cross-oa $cross-ao))

; 5. Suspended argument + direct MatchNatOr suspension & composable chaining!
!(let* (($ask-or (quote (MatchNatOr (AskFor zero (fn x (Return x)))
                                    (Return zero)
                                    (fn k (Return k))
                                    (fn u (Branch u (Return (succ zero)) (Return (Pair zero zero)))))))
        ((Guest $oid $os $oask) &ord)
        ((Inferred $k1 (run $world1 Start $p1 $wait-or) $wp1)
         ($oask (quote (Query Infer (run EmptyTable Start $ask-or) 600000))))
        ($w-nat (quote (Bind zero (succ (succ zero)) EmptyTable)))
        ($w-true (quote (Bind zero True EmptyTable)))
        ($w-false (quote (Bind zero False EmptyTable)))
        ((Inferred $k2 $g-nat $p-nat) ($oask (quote (Query Infer (revisit EmptyTable $ask-or $wait-or $w-nat) 600000))))
        ((Inferred $k3 $g-true $p-true) ($oask (quote (Query Infer (revisit EmptyTable $ask-or $wait-or $w-true) 600000))))
        ((Inferred $k4 $g-false $p-false) ($oask (quote (Query Infer (revisit EmptyTable $ask-or $wait-or $w-false) 600000))))
        ($ok-nat (== ($oask (quote (Query (Replay $p-nat) $g-nat 600000))) (Checked $oid)))
        ($ok-true (== ($oask (quote (Query (Replay $p-true) $g-true 600000))) (Checked $oid)))
        ($ok-false (== ($oask (quote (Query (Replay $p-false) $g-false 600000))) (Checked $oid)))
        ($comp (quote (MatchNatOr (Choose (Return zero) (Choose (Return (succ (succ zero))) (Choose (Return True) (Return False))))
                                  (Return zero)
                                  (fn k (Return k))
                                  (fn u (Branch u (Return (succ zero)) (Return (Pair zero zero))))))))
   (ComposableCheck $ask-or $wait-or
                    (index-atom $g-nat 5) $ok-nat
                    (index-atom $g-true 5) $ok-true
                    (index-atom $g-false 5) $ok-false
                    (run-both (quote (Program $comp)))))

; 6. Edit invalidation & idempotent re-execution of recovered held programs in Relay!
!(let* (($p1 (guest:program (Space &u-sp (quote (add-r))) (quote (add-r (succ zero) True))))
        ($p2 (guest:program (Space &u-v2 (quote (add-r))) (quote (add-r (succ zero) True))))
        ((Program $p1-ast) $p1)
        ((Program $p2-ast) $p2)
        ((One $a1 $ok1 $pr1) (run-one &ord $p1))
        ((One $a2 $ok2 $pr2) (run-one &ord $p2))
        ((Answer (Held $inner1) Start) $a1)
        ((One $rr-o $rr-o-ok $rr-o-p) (run-one &ord (quote (Program $inner1))))
        ((One $rr-a $rr-a-ok $rr-a-p) (run-one &arg (quote (Program $inner1))))
        ((Guest $oid $os $oask) &ord)
        ($stale-old ($oask (quote (Query (Replay $pr1) (run EmptyTable Start $p2-ast $a1) 600000))))
        ($stale-new ($oask (quote (Query (Replay $pr1) (run EmptyTable Start $p2-ast $a2) 600000))))
        ($wrong-none ($oask (quote (Query (Replay $pr1) (run EmptyTable Start $p1-ast (NoneLeft Start)) 600000)))))
   (EditAndRerun $ok1 $ok2 (== $a1 $a2) (== $rr-o $a1) $rr-o-ok (== $rr-a $a1) $rr-a-ok
                 $stale-old $stale-new $wrong-none))
"""
    rows = run_relay_snippet(
        binary,
        snippet,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=27,
    )
    check_eq(len(rows), 34, "unmatched-call contract suite emits 34 rows")

    # Collect compiled runtime callable values for exact equality checks.
    callables: dict[str, Any] = {}
    for row in rows[0:8]:
        check(row[0] == "Callable" and len(row) == 3, f"malformed Callable row {row!r}")
        name, run_out = row[1], row[2]
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"Callable {name}: Ordinary replay")
        check_eq(arg_ok, True, f"Callable {name}: ArgumentFirst replay")
        check_eq(ord_ans, arg_ans, f"Callable {name}: Ordinary == ArgumentFirst")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"Callable {name}: matches oracle")
        check(ord_ans[0] == "Answer" and is_fn_val(ord_ans[1]) and ord_ans[1][0] == "Rec", f"Callable {name}: Rec value")
        callables[name] = ord_ans[1]
    check(callables["add-r"] != callables["add-r-v2"], "edited add-r has distinct compiled Rec callable")

    # 1. Verify all 10 Miss cases across slots 0/1/2 + mutual SCCs + mixed SCCs!
    expected_misses = {
        "f1-true": ("f1", ("f1", True), [True]),
        "f1-pair": ("f1", ("f1", ("Pair", "zero", "zero")), [("Pair", "zero", "zero")]),
        "f1-fn": ("f1", ("f1", ("Lam", ("idx", 0))), [("Fn", ("Lam", ("Return", ("idx", 0))))]),
        "addr-true": ("add-r", ("add-r", nat_sexp(1), True), [nat_sexp(1), True]),
        "addr-evalarg": ("add-r", ("add-r", nat_sexp(1), False), [nat_sexp(1), False]),
        "mul-true": ("mul-mc", ("mul-mc", True, nat_sexp(1)), [True, nat_sexp(1)]),
        "alt3-false": ("alt3", ("alt3", nat_sexp(1), ("Pair", "zero", True), False), [nat_sexp(1), ("Pair", "zero", True), False]),
        "even-true": ("even-mc", ("even-mc", True), [True]),
        "odd-false": ("odd-mc", ("odd-mc", False), [False]),
        "even-mix-true": ("even-mix", ("even-mix", True, nat_sexp(1)), [True, nat_sexp(1)]),
    }
    for row in rows[8:18]:
        check(row[0] == "Miss" and len(row) == 4, f"malformed Miss row {row!r}")
        tag, direct_val, run_out = row[1], row[2], row[3]
        fn_name, exp_direct, exp_args = expected_misses[tag]
        check_eq(direct_val, exp_direct, f"{tag}: direct Relay inert application")
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        check_eq(ord_ans, arg_ans, f"{tag}: Ordinary == ArgumentFirst")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches Python oracle")
        check_eq(arg_ans, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches Python oracle")
        check_eq(ord_ans[0], "Answer", f"{tag}: Answer frontier")
        check_eq(ord_ans[2], "Start", f"{tag}: Start reads")
        got_fn, got_args, inner_prog = recover_held_call(ord_ans[1])
        check_eq(got_fn, callables[fn_name], f"{tag}: recovered callable equals actual {fn_name}")
        check_eq(got_args, exp_args, f"{tag}: recovered arguments preserve values & slot order")
        check_eq(eval_program(inner_prog, arg_first=False), ord_ans, f"{tag}: inner held Call idempotent (Ordinary)")
        check_eq(eval_program(inner_prog, arg_first=True), ord_ans, f"{tag}: inner held Call idempotent (ArgumentFirst)")

    # 2. Interleaved + renamed AST invariance & swapped-clause semantic equivalence!
    sw_row = rows[18]
    check(sw_row[0] == "SwappedEq" and len(sw_row) == 4, f"malformed SwappedEq {sw_row!r}")
    check_eq(sw_row[1][0], "Program", "SwappedEq 1 compiles")
    check_eq(sw_row[2][0], "Program", "SwappedEq 2 compiles")
    verify_program_ast(sw_row[1][1])
    check_eq(sw_row[1], sw_row[2], "interleaved + renamed Dispatch ASTs are identical")
    sw_ast, sw_o, sw_ook, sw_a, sw_aok = sw_row[3][1:]
    verify_program_ast(sw_ast)
    check_eq((sw_ook, sw_aok), (True, True), "swapped disjoint clauses replay in both orders")
    check_eq(sw_o, ("Answer", nat_sexp(6), "Start"), "swapped disjoint clauses yield 6 (Ordinary)")
    check_eq(sw_a, ("Answer", nat_sexp(6), "Start"), "swapped disjoint clauses yield 6 (ArgumentFirst)")
    check_eq(sw_o, eval_program(sw_ast, arg_first=False), "swapped disjoint clauses match oracle (Ordinary)")
    check_eq(sw_a, eval_program(sw_ast, arg_first=True), "swapped disjoint clauses match oracle (ArgumentFirst)")

    # 3. Explicit case separation, lazy branches, composition, over-application & partials!
    for row in rows[19:31]:
        check(row[0] == "CaseSep" and len(row) == 4, f"malformed CaseSep {row!r}")
        tag, direct_val, run_out = row[1], row[2], row[3]
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq(ord_ok, True, f"{tag}: Ordinary replay")
        check_eq(arg_ok, True, f"{tag}: ArgumentFirst replay")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches oracle")
        check_eq(arg_ans, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches oracle")
        if tag in ("case-true", "case-on-miss"):
            check_eq(direct_val, (), f"{tag}: direct Relay explicit case is empty")
            check_eq(ord_ans, ("NoneLeft", "Start"), f"{tag}: Ordinary explicit case is NoneLeft")
            check_eq(arg_ans, ("NoneLeft", "Start"), f"{tag}: ArgumentFirst explicit case is NoneLeft")
        elif tag == "lazy-skip":
            check_eq(direct_val, "zero", "lazy-skip direct Relay = zero")
            check_eq(ord_ans, ("Answer", "zero", "Start"), "lazy-skip guest = zero")
        elif tag == "lazy-take":
            check_eq(direct_val, ("add-r", nat_sexp(1), True), "lazy-take direct Relay inert")
            got_fn, got_args, _ = recover_held_call(ord_ans[1])
            check_eq(got_fn, callables["add-r"], "lazy-take recovers add-r")
            check_eq(got_args, [nat_sexp(1), True], "lazy-take recovers args")
        elif tag == "nest-miss":
            check_eq(direct_val, ("f1", ("f1", True)), "nest-miss direct Relay")
            out_fn, out_args, _ = recover_held_call(ord_ans[1])
            check_eq(out_fn, callables["f1"], "nest-miss outer callable is f1")
            check_eq(len(out_args), 1, "nest-miss outer arity 1")
            in_fn, in_args, _ = recover_held_call(out_args[0])
            check_eq(in_fn, callables["f1"], "nest-miss inner callable is f1")
            check_eq(in_args, [True], "nest-miss inner arg is True")
        elif tag == "over-app":
            check_eq(direct_val, (("f1", True), "zero"), "over-app direct Relay")
            check(ord_ans[0] == "Answer" and ord_ans[1][0] == "Held", "over-app produces Held")
            outer_app = ord_ans[1][1]
            check(outer_app[0] == "ApplyValue" and outer_app[2] == "zero", "over-app outer is DataCall ApplyValue(..., zero)")
            in_fn, in_args, _ = recover_held_call(outer_app[1])
            check_eq(in_fn, callables["f1"], "over-app inner held callable is f1")
            check_eq(in_args, [True], "over-app inner held arg is True")
        elif tag == "carry-miss":
            check_eq(direct_val, ("succ", ("f1", True)), "carry-miss direct Relay")
            check(ord_ans[0] == "Answer" and ord_ans[1][0] == "succ", "carry-miss wraps Held inside succ")
            in_fn, in_args, _ = recover_held_call(ord_ans[1][1])
            check_eq(in_fn, callables["f1"], "carry-miss preserves f1")
            check_eq(in_args, [True], "carry-miss preserves True")
        elif tag == "partial-slot0-val":
            check_eq(direct_val, ("mul-mc", True), "direct Relay partial (mul-mc True) stays inert")
            check(ord_ans[0] == "Answer" and ord_ans[1][0] == "Fn", "curried Evaluation (mul-mc True) is a Fn, not Held")
        elif tag == "partial-slot0-apply":
            check_eq(direct_val, (("mul-mc", True), nat_sexp(1)), "direct Relay ((mul-mc True) 1) stays inert")
            got_fn, got_args, _ = recover_held_call(ord_ans[1])
            check_eq(got_fn, callables["mul-mc"], "partial-slot0-apply recovers mul-mc once saturated")
            check_eq(got_args, [True, nat_sexp(1)], "partial-slot0-apply recovers (True, 1)")
        elif tag in ("partial-slot0-empty", "partial-empty-true"):
            check_eq(direct_val, (), f"{tag}: direct Relay fails to empty")
            check_eq(ord_ans, ("NoneLeft", "Start"), f"{tag}: Ordinary -> NoneLeft")
            check_eq(arg_ans, ("NoneLeft", "Start"), f"{tag}: ArgumentFirst -> NoneLeft")
        elif tag == "partial-slot1-miss":
            check_eq(direct_val, (("add-r", nat_sexp(1)), True), "direct Relay ((add-r 1) True) stays inert")
            got_fn, got_args, _ = recover_held_call(ord_ans[1])
            check_eq(got_fn, callables["add-r"], "partial-slot1-miss recovers add-r")
            check_eq(got_args, [nat_sexp(1), True], "partial-slot1-miss recovers (1, True)")

    # 4. Duplicate miss occurrences & order-sensitive cross-policy replay refusal!
    dup_row = rows[31]
    check(dup_row[0] == "DupCheck" and len(dup_row) == 7, f"malformed DupCheck {dup_row!r}")
    dir2, run2, dir4, run4, cross_oa, cross_ao = dup_row[1:]
    check_eq(dir2, (("add-r", "zero", True), ("add-r", "zero", True)), "direct Relay emits 2 duplicate misses")
    p2_ast, o2, o2ok, a2, a2ok = run2[1:]
    verify_program_ast(p2_ast)
    check_eq(o2ok, True, "dup2 Ordinary replay")
    check_eq(a2ok, True, "dup2 ArgumentFirst replay")
    check_eq(o2, eval_program(p2_ast, arg_first=False), "dup2 Ordinary matches oracle")
    check_eq(a2, eval_program(p2_ast, arg_first=True), "dup2 ArgumentFirst matches oracle")
    check(o2[0] == "Both" and o2[1] == o2[2], "dup2 keeps both identical held-call occurrences")
    check_eq(len(dir4), 4, "direct Relay emits 4 misses for amb x amb")
    p4_ast, o4, o4ok, a4, a4ok = run4[1:]
    verify_program_ast(p4_ast)
    check_eq(o4ok, True, "dup4 Ordinary replay")
    check_eq(a4ok, True, "dup4 ArgumentFirst replay")
    check_eq(o4, eval_program(p4_ast, arg_first=False), "dup4 Ordinary matches oracle")
    check_eq(a4, eval_program(p4_ast, arg_first=True), "dup4 ArgumentFirst matches oracle")
    check(o4 != a4, "dup4 Ordinary tree order differs from ArgumentFirst tree order")
    check_eq(cross_oa, ("Rejected", "article"), "dup4 Ordinary proof rejected under ArgumentFirst")
    check_eq(cross_ao, ("Rejected", "article"), "dup4 ArgumentFirst proof rejected under Ordinary")

    # 5. Suspended MatchNatOr & direct composable MatchNatOr -> Branch!
    comp_row = rows[32]
    check(comp_row[0] == "ComposableCheck" and len(comp_row) == 10, f"malformed ComposableCheck {comp_row!r}")
    r_ask_or, r_wait_or, r_nat, ok_nat, r_true, ok_true, r_false, ok_false, comp_run = comp_row[1:]
    check_eq(ok_nat, True, "suspended MatchNatOr succ revisit replay")
    check_eq(ok_true, True, "suspended MatchNatOr True fallback revisit replay")
    check_eq(ok_false, True, "suspended MatchNatOr False fallback revisit replay")
    o_wait_or = eval_program(r_ask_or, world={}, arg_first=False)
    check_eq(r_wait_or, o_wait_or, "suspended MatchNatOr Wait matches Python oracle (4-arg CasesNat)")
    check_eq(r_nat, eval_resume({"zero": nat_sexp(2)}, o_wait_or, arg_first=False), "MatchNatOr succ revisit matches oracle")
    check_eq(r_true, eval_resume({"zero": True}, o_wait_or, arg_first=False), "MatchNatOr True revisit matches oracle")
    check_eq(r_false, eval_resume({"zero": False}, o_wait_or, arg_first=False), "MatchNatOr False revisit matches oracle")
    cp_ast, cp_o, cp_ook, cp_a, cp_aok = comp_run[1:]
    check_eq(cp_ook, True, "composable MatchNatOr -> Branch Ordinary replay")
    check_eq(cp_aok, True, "composable MatchNatOr -> Branch ArgumentFirst replay")
    check_eq(cp_o, eval_program(cp_ast, arg_first=False), "composable MatchNatOr -> Branch matches oracle")
    check_eq(cp_a, cp_o, "composable MatchNatOr -> Branch identical under ArgumentFirst")

    # 6. Edit invalidation & idempotent Relay re-execution of held Call!
    er_row = rows[33]
    check(er_row[0] == "EditAndRerun" and len(er_row) == 11, f"malformed EditAndRerun {er_row!r}")
    check_eq(
        er_row[1:],
        (True, True, False, True, True, True, True, ("Rejected", "article"), ("Rejected", "article"), ("Rejected", "article")),
        "EditAndRerun: distinct callables, idempotent Relay reruns, and all 3 invalid replays rejected",
    )


# ---------------------------------------------------------------------------
# Section 4d: General Boolean, Pair, Nested, Multi-Arg Patterns, General Case,
#             Multi-Route Overlapping Equations, Multiplicities, Revisions &
#             RequestReplay Preservation
# ---------------------------------------------------------------------------

def verify_general_patterns_and_overlap(binary: Path) -> None:
    # Self-test the independent Python oracle on Dispatch / FirstOf / AllOf / OnPair / BindWait.
    c_pair = (
        "OnPair",
        ("idx", 0),
        (
            "Lam",
            (
                "Lam",
                (
                    "OnTrue",
                    ("idx", 1),
                    ("OnSucc", ("idx", 0), ("Lam", ("Accept", ("Return", ("idx", 0))))),
                ),
            ),
        ),
    )
    p_disp = ("LetValue", ("AskFor", "zero", ("Lam", ("Return", ("idx", 0)))), ("Lam", ("Dispatch", c_pair, "Fail")))
    w_disp = eval_program(p_disp, world={}, arg_first=False)
    check_eq(w_disp[0], "Wait", "oracle suspends LetValue + Dispatch cleanly")
    check_eq(
        eval_resume({"zero": ("Pair", True, nat_sexp(2))}, w_disp, arg_first=False),
        ("Answer", nat_sexp(1), ("Read", "zero", ("Pair", True, nat_sexp(2)), "Start")),
        "oracle resumes nested OnPair+OnTrue+OnSucc hit",
    )
    check_eq(
        eval_resume({"zero": ("Pair", True, "zero")}, w_disp, arg_first=False),
        ("NoneLeft", ("Read", "zero", ("Pair", True, "zero"), "Start")),
        "oracle resumes nested OnPair+OnTrue+OnSucc partial miss to Fail",
    )

    snippet = """
!(import! &self guest)
!(import! &self theory)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $open) &book ($open (Open "Ordinary"))))
!(bind! &arg (let (Book $open) &book ($open (Open "ArgumentFirst"))))

(= (run-one (Guest $id $syn $ask) (Program $prog))
   (case ($ask (quote (Query Infer (run EmptyTable Start $prog) 600000)))
     (((Inferred $key (run $w $r $p $ans) $proof)
       (One $ans (== ($ask (quote (Query (Replay $proof) (run EmptyTable Start $prog $ans) 600000))) (Checked $id)) $proof))
      ($other $other))))

(= (run-both (Program $prog))
   (let* (((One $oa $ook $op) (run-one &ord (Program $prog)))
          ((One $aa $aok $ap) (run-one &arg (Program $prog))))
     (RunOut $prog $oa $ook $aa $aok)))

!(bind! &gp (new-space))
!(add-atom &gp (quote (= (bnot True) False)))
!(add-atom &gp (quote (= (bnot False) True)))
!(add-atom &gp (quote (= (band True $y) $y)))
!(add-atom &gp (quote (= (band False $y) False)))
!(add-atom &gp (quote (= (only-true True) zero)))
!(add-atom &gp (quote (= (fst (Pair $a $b)) $a)))
!(add-atom &gp (quote (= (swap (Pair $a $b)) (Pair $b $a))))
!(add-atom &gp (quote (= (even2 zero) True)))
!(add-atom &gp (quote (= (even2 (succ zero)) False)))
!(add-atom &gp (quote (= (even2 (succ (succ $k))) (even2 $k))))
!(add-atom &gp (quote (= (nested (Pair True (succ $k))) $k)))
!(add-atom &gp (quote (= (nested (Pair False $x)) (Pair $x zero))))
!(add-atom &gp (quote (= (deep (Pair (Pair True (succ (succ $k))) (Pair False (Pair $a $b)))) (Pair $k (Pair $b $a)))))
!(add-atom &gp (quote (= (combine True zero) zero)))
!(add-atom &gp (quote (= (combine True (succ $k)) $k)))
!(add-atom &gp (quote (= (combine False (Pair $a $b)) (Pair $b $a))))
!(add-atom &gp (quote (= (route True (Pair $a $b) zero) $a)))
!(add-atom &gp (quote (= (route True (Pair $a $b) (succ $k)) (route False (Pair $b $a) $k))))
!(add-atom &gp (quote (= (route False (Pair $a $b) zero) $b)))
!(add-atom &gp (quote (= (route False (Pair $a $b) (succ $k)) (route True (Pair $a $b) $k))))
!(add-atom &gp (quote (= (ping (Pair True zero)) True)))
!(add-atom &gp (quote (= (ping (Pair True (succ $k))) (pong (Pair False $k)))))
!(add-atom &gp (quote (= (pong (Pair False zero)) False)))
!(add-atom &gp (quote (= (pong (Pair False (succ $k))) (ping (Pair True $k)))))
!(add-atom &gp (quote (= (sh-pair (Pair $a (succ $b))) (let $a (succ $a) (App (fn sh-pair (sh-pair $b)) (fn v (Pair $a v)))))))

; Non-cyclic shadowed pattern definitions must emit 0 Bekic factories.
!(bind! &gp-nc (new-space))
!(add-atom &gp-nc (quote (= (leaf-p (Pair True $x)) (App (fn caller-p (caller-p $x)) (fn v (succ v))))))
!(add-atom &gp-nc (quote (= (leaf-p (Pair False $x)) $x)))
!(add-atom &gp-nc (quote (= (caller-p $p) (leaf-p $p))))

; Overlapping multi-route Space!
!(bind! &ov (new-space))
!(add-atom &ov (quote (= (ov $x True) (Pair zero $x))))
!(add-atom &ov (quote (= (ov zero $y) (Pair (succ zero) $y))))
!(add-atom &ov (quote (= (ov2 zero) zero)))
!(add-atom &ov (quote (= (ov2 $x) (succ $x))))
!(add-atom &ov (quote (= (fv $x) $x)))
!(add-atom &ov (quote (= (fv $x) (succ $x))))
!(add-atom &ov (quote (= (dup True) zero)))
!(add-atom &ov (quote (= (dup True) zero)))
!(add-atom &ov (quote (= (split zero) zero)))
!(add-atom &ov (quote (= (split (succ $k)) (split $k))))
!(add-atom &ov (quote (= (split (succ $k)) (succ (split $k)))))
!(add-atom &ov (quote (= (amb-ov zero) (amb zero (succ zero)))))
!(add-atom &ov (quote (= (amb-ov $x) (succ (succ $x)))))
!(add-atom &ov (quote (= (f-empty zero) (empty))))
!(add-atom &ov (quote (= (emp-ov zero) (empty))))
!(add-atom &ov (quote (= (emp-ov $x) (succ $x))))

; Revised Space editing a clause and adding an overlap.
!(bind! &gp-v2 (new-space))
!(add-atom &gp-v2 (quote (= (nested (Pair True (succ $k))) (succ $k))))
!(add-atom &gp-v2 (quote (= (nested (Pair False $x)) (Pair zero $x))))

; 1. Static disjointness AST check: disjoint -> FirstOf (0 AllOf), overlapping -> AllOf (>0)!
!(DisjointAst
   (guest:program (Space &gp (quote (bnot combine route))) (quote (bnot True)))
   (guest:program (Space &gp-nc) (quote (caller-p (Pair True zero))))
   (guest:program (Space &ov (quote (ov))) (quote (ov zero True)))
   (guest:program (Space &ov (quote (dup))) (quote (dup True)))
   (guest:program (Space &ov (quote (split))) (quote (split (succ zero)))))

; 2. Disjoint general-pattern differential cases (Direct Relay + Ordinary + ArgumentFirst + Oracle).
!(GpCase bnot-t (in &gp (bnot True)) (run-both (guest:program (Space &gp (quote (bnot))) (quote (bnot True)))))
!(GpCase bnot-f (in &gp (bnot False)) (run-both (guest:program (Space &gp (quote (bnot))) (quote (bnot False)))))
!(GpCase band-tf (in &gp (band True False)) (run-both (guest:program (Space &gp (quote (band))) (quote (band True False)))))
!(GpCase band-ft (in &gp (band False True)) (run-both (guest:program (Space &gp (quote (band))) (quote (band False True)))))
!(GpCase fst-ok (in &gp (fst (Pair zero True))) (run-both (guest:program (Space &gp (quote (fst))) (quote (fst (Pair zero True))))))
!(GpCase swap-ok (in &gp (swap (Pair (succ zero) False))) (run-both (guest:program (Space &gp (quote (swap))) (quote (swap (Pair (succ zero) False))))))
!(GpCase even2-3 (in &gp (even2 (succ (succ (succ zero))))) (run-both (guest:program (Space &gp (quote (even2))) (quote (even2 (succ (succ (succ zero))))))))
!(GpCase even2-4 (in &gp (even2 (succ (succ (succ (succ zero)))))) (run-both (guest:program (Space &gp (quote (even2))) (quote (even2 (succ (succ (succ (succ zero)))))))))
!(GpCase nested-t (in &gp (nested (Pair True (succ (succ zero))))) (run-both (guest:program (Space &gp (quote (nested))) (quote (nested (Pair True (succ (succ zero))))))))
!(GpCase nested-f (in &gp (nested (Pair False True))) (run-both (guest:program (Space &gp (quote (nested))) (quote (nested (Pair False True))))))
!(GpCase deep-ok (in &gp (deep (Pair (Pair True (succ (succ zero))) (Pair False (Pair (succ zero) True)))))
         (run-both (guest:program (Space &gp (quote (deep))) (quote (deep (Pair (Pair True (succ (succ zero))) (Pair False (Pair (succ zero) True))))))))
!(GpCase combine-tz (in &gp (combine True zero)) (run-both (guest:program (Space &gp (quote (combine))) (quote (combine True zero)))))
!(GpCase combine-ts (in &gp (combine True (succ (succ zero)))) (run-both (guest:program (Space &gp (quote (combine))) (quote (combine True (succ (succ zero)))))))
!(GpCase combine-fp (in &gp (combine False (Pair zero True))) (run-both (guest:program (Space &gp (quote (combine))) (quote (combine False (Pair zero True))))))
!(GpCase route-0 (in &gp (route True (Pair zero True) zero)) (run-both (guest:program (Space &gp (quote (route))) (quote (route True (Pair zero True) zero)))))
!(GpCase route-1 (in &gp (route True (Pair zero True) (succ zero))) (run-both (guest:program (Space &gp (quote (route))) (quote (route True (Pair zero True) (succ zero))))))
!(GpCase route-2 (in &gp (route True (Pair zero True) (succ (succ zero)))) (run-both (guest:program (Space &gp (quote (route))) (quote (route True (Pair zero True) (succ (succ zero)))))))
!(GpCase route-3 (in &gp (route True (Pair zero True) (succ (succ (succ zero))))) (run-both (guest:program (Space &gp (quote (route))) (quote (route True (Pair zero True) (succ (succ (succ zero))))))))
!(GpCase ping-2 (in &gp (ping (Pair True (succ (succ zero))))) (run-both (guest:program (Space &gp (quote (ping pong))) (quote (ping (Pair True (succ (succ zero))))))))
!(GpCase ping-3 (in &gp (ping (Pair True (succ (succ (succ zero)))))) (run-both (guest:program (Space &gp (quote (ping pong))) (quote (ping (Pair True (succ (succ (succ zero)))))))))
!(GpCase sh-pair (in &gp (sh-pair (Pair zero (succ zero)))) (run-both (guest:program (Space &gp (quote (sh-pair))) (quote (sh-pair (Pair zero (succ zero)))))))
!(GpCase nc-pat (in &gp-nc (caller-p (Pair True zero))) (run-both (guest:program (Space &gp-nc) (quote (caller-p (Pair True zero))))))
!(GpCase invoke-pat (in &gp (combine False (Pair zero True)))
         (run-both (guest:invoke (quote (= (combine False (Pair $a $b)) (Pair $b $a))) (Arguments (quote (False (Pair zero True)))))))

; 3. Partial / nested / multi-arg misses recovering exact callable + original args!
!(GpCallables
   (run-both (guest:program (Space &gp (quote (only-true))) (quote only-true)))
   (run-both (guest:program (Space &gp (quote (nested))) (quote nested)))
   (run-both (guest:program (Space &gp (quote (deep))) (quote deep)))
   (run-both (guest:program (Space &gp (quote (combine))) (quote combine)))
   (run-both (guest:program (Space &ov (quote (ov))) (quote ov)))
   (run-both (guest:program (Space &ov (quote (f-empty))) (quote f-empty))))

!(GpMiss miss-only-true (in &gp (only-true False)) (run-both (guest:program (Space &gp (quote (only-true))) (quote (only-true False)))))
!(GpMiss miss-nested-inner (in &gp (nested (Pair True zero))) (run-both (guest:program (Space &gp (quote (nested))) (quote (nested (Pair True zero))))))
!(GpMiss miss-nested-outer (in &gp (nested True)) (run-both (guest:program (Space &gp (quote (nested))) (quote (nested True)))))
!(GpMiss miss-deep-depth3 (in &gp (deep (Pair (Pair True (succ zero)) (Pair False (Pair zero True)))))
         (run-both (guest:program (Space &gp (quote (deep))) (quote (deep (Pair (Pair True (succ zero)) (Pair False (Pair zero True))))))))
!(GpMiss miss-combine-slot1 (in &gp (combine False True)) (run-both (guest:program (Space &gp (quote (combine))) (quote (combine False True)))))
!(GpMiss miss-combine-fn (in &gp (combine (fn x x) zero)) (run-both (guest:program (Space &gp (quote (combine))) (quote (combine (fn x x) zero)))))
!(GpMiss miss-ov-neither (in &ov (ov (succ zero) False)) (run-both (guest:program (Space &ov (quote (ov))) (quote (ov (succ zero) False)))))
!(GpMiss miss-f-empty (in &ov (f-empty True)) (run-both (guest:program (Space &ov (quote (f-empty))) (quote (f-empty True)))))

; 4. Overlapping multi-route equations & exact multiplicities compared with real Relay!
!(OvCase ov-both (answers:values (reify (in &ov (ov zero True))))
         (run-both (guest:program (Space &ov (quote (ov))) (quote (ov zero True)))))
!(OvCase ov-left (answers:values (reify (in &ov (ov (succ zero) True))))
         (run-both (guest:program (Space &ov (quote (ov))) (quote (ov (succ zero) True)))))
!(OvCase ov-right (answers:values (reify (in &ov (ov zero False))))
         (run-both (guest:program (Space &ov (quote (ov))) (quote (ov zero False)))))
!(OvCase ov2-zero (answers:values (reify (in &ov (ov2 zero))))
         (run-both (guest:program (Space &ov (quote (ov2))) (quote (ov2 zero)))))
!(OvCase ov2-true (answers:values (reify (in &ov (ov2 True))))
         (run-both (guest:program (Space &ov (quote (ov2))) (quote (ov2 True)))))
!(OvCase fv-zero (answers:values (reify (in &ov (fv zero))))
         (run-both (guest:program (Space &ov (quote (fv))) (quote (fv zero)))))
!(OvCase dup-t (answers:values (reify (in &ov (dup True))))
         (run-both (guest:program (Space &ov (quote (dup))) (quote (dup True)))))
!(OvCase split-2 (answers:values (reify (in &ov (split (succ (succ zero))))))
         (run-both (guest:program (Space &ov (quote (split))) (quote (split (succ (succ zero)))))))
!(OvCase amb-ov-0 (answers:values (reify (in &ov (amb-ov zero))))
         (run-both (guest:program (Space &ov (quote (amb-ov))) (quote (amb-ov zero)))))
!(OvCase f-empty-hit (answers:values (reify (in &ov (f-empty zero))))
         (run-both (guest:program (Space &ov (quote (f-empty))) (quote (f-empty zero)))))
!(OvCase emp-ov-0 (answers:values (reify (in &ov (emp-ov zero))))
         (run-both (guest:program (Space &ov (quote (emp-ov))) (quote (emp-ov zero)))))

; 5. General explicit case matrix, evaluation order separation & AskFor suspension!
!(GenCase case-bool-t (answers:values (reify (case True ((True zero) (False (succ zero))))))
          (run-both (guest:program (quote (case True ((True zero) (False (succ zero))))))))
!(GenCase case-bool-miss (answers:values (reify (case zero ((True zero) (False (succ zero))))))
          (run-both (guest:program (quote (case zero ((True zero) (False (succ zero))))))))
!(GenCase case-if-sep (answers:values (reify (if zero zero (succ zero))))
          (run-both (guest:program (quote (if zero zero (succ zero))))))
!(GenCase case-pair-swap (answers:values (reify (case (Pair zero True) (((Pair $a $b) (Pair $b $a))))))
          (run-both (guest:program (quote (case (Pair zero True) (((Pair $a $b) (Pair $b $a))))))))
!(GenCase case-nested-hit (answers:values (reify (case (Pair True (succ zero)) (((Pair True (succ $k)) $k) ((Pair False $x) $x)))))
          (run-both (guest:program (quote (case (Pair True (succ zero)) (((Pair True (succ $k)) $k) ((Pair False $x) $x)))))))
!(GenCase case-nested-miss (answers:values (reify (case (Pair True zero) (((Pair True (succ $k)) $k) ((Pair False $x) $x)))))
          (run-both (guest:program (quote (case (Pair True zero) (((Pair True (succ $k)) $k) ((Pair False $x) $x)))))))
!(GenCase case-commit-empty (answers:values (reify (case zero ((zero (empty)) ($x (succ $x))))))
          (run-both (guest:program (quote (case zero ((zero (empty)) ($x (succ $x))))))))
!(GenCase case-partial-fall (answers:values (reify (case (Pair False zero) (((Pair True $x) (empty)) ((Pair $b zero) $b)))))
          (run-both (guest:program (quote (case (Pair False zero) (((Pair True $x) (empty)) ((Pair $b zero) $b)))))))
!(GenCase case-nested-case (answers:values (reify (case (Pair True (succ zero)) (((Pair $b $n) (case $b ((True $n) (False zero))))))))
          (run-both (guest:program (quote (case (Pair True (succ zero)) (((Pair $b $n) (case $b ((True $n) (False zero))))))))))
!(GenCase case-let-outer (answers:values (reify (let $x (succ zero) (let $y (succ (succ zero)) (case (Pair zero True) (((Pair $x True) (Pair $x $y))))))))
          (run-both (guest:program (quote (let $x (succ zero) (let $y (succ (succ zero)) (case (Pair zero True) (((Pair $x True) (Pair $x $y))))))))))
!(GenCase case-fn-shadow (answers:values (reify (App (fn x (case (Pair zero True) (((Pair x True) x)))) (succ zero))))
          (run-both (guest:program (quote (App (fn x (case (Pair zero True) (((Pair x True) x)))) (succ zero))))))
!(GenCase order-ov-ae (answers:values (reify (in &ov (ov (amb zero (succ zero)) (empty)))))
          (run-both (guest:program (Space &ov (quote (ov))) (quote (ov (amb zero (succ zero)) (empty))))))
!(GenCase order-ov-ea (answers:values (reify (in &ov (ov (empty) (amb True False)))))
          (run-both (guest:program (Space &ov (quote (ov))) (quote (ov (empty) (amb True False))))))

; 6. AskFor/Wait/revisit on overlapping multi-arg equation AND on general explicit case!
!(let* (((Program (LetValue $ov-fn $ig1))
         (guest:program (Equations (quote ((= (ov $x True) (Pair zero $x))
                                           (= (ov zero $y) (Pair (succ zero) $y))))) (quote zero)))
        ($ask-ov (quote (Call (Call $ov-fn (AskFor zero (fn a (Return a))))
                              (AskFor (succ zero) (fn b (Return b))))))
        ($w-both (quote (Bind zero zero (Bind (succ zero) True EmptyTable))))
        ($w-miss (quote (Bind zero (succ zero) (Bind (succ zero) False EmptyTable))))
        ((Guest $oid $os $oask) &ord)
        ((Guest $aid $as $aask) &arg)
        ((Inferred $k1 (run $rw1 Start $rp1 $ow-ov) $wp1)
         ($oask (quote (Query Infer (run EmptyTable Start $ask-ov) 600000))))
        ((Inferred $k2 (run $rw2 Start $rp2 $aw-ov) $wp2)
         ($aask (quote (Query Infer (run EmptyTable Start $ask-ov) 600000))))
        ((Inferred $k3 $og-both $op-both)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-ov $ow-ov $w-both) 600000))))
        ((Inferred $k4 $ag-both $ap-both)
         ($aask (quote (Query Infer (revisit EmptyTable $ask-ov $aw-ov $w-both) 600000))))
        ((Inferred $k5 $og-miss $op-miss)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-ov $ow-ov $w-miss) 600000))))
        ($ok-ob (== ($oask (quote (Query (Replay $op-both) $og-both 600000))) (Checked $oid)))
        ($ok-ab (== ($aask (quote (Query (Replay $ap-both) $ag-both 600000))) (Checked $aid)))
        ($ok-om (== ($oask (quote (Query (Replay $op-miss) $og-miss 600000))) (Checked $oid)))
        ; Explicit case AskFor suspension
        ((Program $case-body) (guest:program (quote (fn x (case x (((Pair True (succ $k)) $k) ((Pair False $y) $y)))))))
        ($ask-case (quote (Call $case-body (AskFor zero (fn z (Return z))))))
        ($wc-hit (quote (Bind zero (Pair True (succ zero)) EmptyTable)))
        ($wc-miss (quote (Bind zero (Pair True zero) EmptyTable)))
        ((Inferred $k6 (run $rw6 Start $rp6 $ow-case) $wp6)
         ($oask (quote (Query Infer (run EmptyTable Start $ask-case) 600000))))
        ((Inferred $k7 $cg-hit $cp-hit)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-case $ow-case $wc-hit) 600000))))
        ((Inferred $k8 $cg-miss $cp-miss)
         ($oask (quote (Query Infer (revisit EmptyTable $ask-case $ow-case $wc-miss) 600000))))
        ($ok-ch (== ($oask (quote (Query (Replay $cp-hit) $cg-hit 600000))) (Checked $oid)))
        ($ok-cm (== ($oask (quote (Query (Replay $cp-miss) $cg-miss 600000))) (Checked $oid))))
   (AskOverlapAndCase
     $ask-ov $ow-ov $aw-ov (index-atom $og-both 5) $ok-ob (index-atom $ag-both 5) $ok-ab (index-atom $og-miss 5) $ok-om
     $ask-case $ow-case (index-atom $cg-hit 5) $ok-ch (index-atom $cg-miss 5) $ok-cm))

; 7. RequestReplay exact compilation preservation & changed-destination refusal!
!(let* (((Compiled $rn $rf $rcode) (guest:compile (document:text &source) "RequestReplay"))
        ((Declarations $_n $_f $decls) (guest:declarations (document:text &source) "RequestReplay"))
        ($exact (and (== $rcode (theory:program RequestReplay plain))
                     (== $decls (theory:text RequestReplay))))
        ($old (quote (Bind zero zero EmptyTable)))
        ($use (quote (BindFrame (fn x (AskFor zero (fn b (Guard b (succ zero) (Return (succ x)))))) Here)))
        ($new (quote (Bind zero (succ zero) EmptyTable)))
        ($claim (quote (review $old (Return zero) $use $new RedoConsumer)))
        ($proof (theory:article (theory:derive RequestReplay $claim 120000)))
        ($ok (theory:replay RequestReplay $claim $proof 120000))
        ($bad-verdict (theory:replay RequestReplay (quote (review $old (Return zero) $use $new RedoSource)) $proof 120000))
        ($bad-world (theory:replay RequestReplay (quote (review $old (Return zero) $use EmptyTable RedoConsumer)) $proof 120000))
        ; Also verify changed-destination replay refusal on revised &gp-v2!
        ($p1 (guest:program (Space &gp (quote (nested))) (quote (nested (Pair True (succ zero))))))
        ($p2 (guest:program (Space &gp-v2 (quote (nested))) (quote (nested (Pair True (succ zero))))))
        ((Program $p2-ast) $p2)
        ((One $a1 $ok1 $pr1) (run-one &ord $p1))
        ((One $a2 $ok2 $pr2) (run-one &ord $p2))
        ((Guest $oid $os $oask) &ord)
        ($rev-bad1 ($oask (quote (Query (Replay $pr1) (run EmptyTable Start $p2-ast $a1) 600000))))
        ($rev-bad2 ($oask (quote (Query (Replay $pr1) (run EmptyTable Start $p2-ast $a2) 600000)))))
   (ReplayAndRevision $exact $ok $bad-verdict $bad-world $a1 $ok1 $a2 $ok2 $rev-bad1 $rev-bad2))
"""
    rows = run_relay_snippet(
        binary,
        snippet,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=55,
    )
    check_eq(len(rows), 59, "general patterns & overlap suite emits 59 rows")

    # 1. Static disjointness AST checks: disjoint -> FirstOf (0 AllOf), overlapping -> AllOf (>0),
    #    non-cyclic shadow -> 0 Bekic factories!
    d_row = rows[0]
    check(d_row[0] == "DisjointAst" and len(d_row) == 6, f"malformed DisjointAst {d_row!r}")
    p_disj, p_nc, p_ov, p_dup, p_split = d_row[1:]
    for label, p in (("p_disj", p_disj), ("p_nc", p_nc), ("p_ov", p_ov), ("p_dup", p_dup), ("p_split", p_split)):
        check(p[0] == "Program", f"{label} compiles to Program")
    dc = verify_program_ast(p_disj[1])
    check(dc.get("FirstOf", 0) >= 6 and dc.get("AllOf", 0) == 0, f"disjoint functions use FirstOf only: {dc!r}")
    check(dc.get("OnTrue", 0) > 0 and dc.get("OnFalse", 0) > 0 and dc.get("OnPair", 0) > 0, f"expected bool/pair clauses: {dc!r}")
    ncc = verify_program_ast(p_nc[1])
    check_eq((ncc.get("Rec", 0), ncc.get("LetValue", 0), ncc.get("AllOf", 0)), (2, 2, 0), "non-cyclic pattern shadow has 0 Bekic factories")
    for label, p in (("p_ov", p_ov), ("p_dup", p_dup), ("p_split", p_split)):
        oc = verify_program_ast(p[1])
        check(oc.get("AllOf", 0) >= 1 and oc.get("FirstOf", 0) == 0, f"{label} overlapping clauses use AllOf: {oc!r}")

    # 2. 23 Disjoint general-pattern differential cases!
    expected_gp = {
        "bnot-t": False,
        "bnot-f": True,
        "band-tf": False,
        "band-ft": False,
        "fst-ok": "zero",
        "swap-ok": ("Pair", False, nat_sexp(1)),
        "even2-3": False,
        "even2-4": True,
        "nested-t": nat_sexp(1),
        "nested-f": ("Pair", True, "zero"),
        "deep-ok": ("Pair", "zero", ("Pair", True, nat_sexp(1))),
        "combine-tz": "zero",
        "combine-ts": nat_sexp(1),
        "combine-fp": ("Pair", True, "zero"),
        "route-0": "zero",
        "route-1": "zero",
        "route-2": True,
        "route-3": True,
        "ping-2": True,
        "ping-3": False,
        "sh-pair": ("Pair", nat_sexp(1), "zero"),
        "nc-pat": nat_sexp(1),
        "invoke-pat": ("Pair", True, "zero"),
    }
    seen_gp: set[str] = set()
    for row in rows[1:24]:
        check(row[0] == "GpCase" and len(row) == 4, f"malformed GpCase {row!r}")
        tag, direct_val, run_out = row[1], row[2], row[3]
        check(tag in expected_gp and tag not in seen_gp, f"unexpected/dup GpCase {tag!r}")
        seen_gp.add(tag)
        prog_ast, ord_ans, ord_ok, arg_ans, arg_ok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq((ord_ok, arg_ok), (True, True), f"{tag}: replays")
        exp = expected_gp[tag]
        check_eq(direct_val, exp, f"{tag}: direct Relay matches math")
        check_eq(ord_ans, ("Answer", exp, "Start"), f"{tag}: Ordinary matches math")
        check_eq(arg_ans, ("Answer", exp, "Start"), f"{tag}: ArgumentFirst matches math")
        check_eq(ord_ans, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches oracle")
        check_eq(arg_ans, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches oracle")
    check_eq(seen_gp, set(expected_gp.keys()), "all 23 GpCase tags covered")

    # 3. 8 Partial / nested / multi-arg Held miss recovery checks!
    cal_row = rows[24]
    check(cal_row[0] == "GpCallables" and len(cal_row) == 7, f"malformed GpCallables {cal_row!r}")
    gp_callables: dict[str, Any] = {}
    for name, run_out in zip(("only-true", "nested", "deep", "combine", "ov", "f-empty"), cal_row[1:], strict=True):
        prog_ast, oa, ook, aa, aok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq((ook, aok), (True, True), f"GpCallable {name}: replay")
        check_eq(oa, eval_program(prog_ast, arg_first=False), f"GpCallable {name}: matches oracle")
        check(oa[0] == "Answer" and is_fn_val(oa[1]) and oa[1][0] == "Rec", f"GpCallable {name}: Rec")
        gp_callables[name] = oa[1]

    expected_gp_misses = {
        "miss-only-true": ("only-true", ("only-true", False), [False]),
        "miss-nested-inner": ("nested", ("nested", ("Pair", True, "zero")), [("Pair", True, "zero")]),
        "miss-nested-outer": ("nested", ("nested", True), [True]),
        "miss-deep-depth3": (
            "deep",
            ("deep", ("Pair", ("Pair", True, nat_sexp(1)), ("Pair", False, ("Pair", "zero", True)))),
            [("Pair", ("Pair", True, nat_sexp(1)), ("Pair", False, ("Pair", "zero", True)))],
        ),
        "miss-combine-slot1": ("combine", ("combine", False, True), [False, True]),
        "miss-combine-fn": ("combine", ("combine", ("Lam", ("idx", 0)), "zero"), [("Fn", ("Lam", ("Return", ("idx", 0)))), "zero"]),
        "miss-ov-neither": ("ov", ("ov", nat_sexp(1), False), [nat_sexp(1), False]),
        "miss-f-empty": ("f-empty", ("f-empty", True), [True]),
    }
    for row in rows[25:33]:
        check(row[0] == "GpMiss" and len(row) == 4, f"malformed GpMiss {row!r}")
        tag, direct_val, run_out = row[1], row[2], row[3]
        fn_name, exp_direct, exp_args = expected_gp_misses[tag]
        check_eq(direct_val, exp_direct, f"{tag}: direct Relay inert call")
        prog_ast, oa, ook, aa, aok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq((ook, aok), (True, True), f"{tag}: replays")
        check_eq(oa, aa, f"{tag}: Ordinary == ArgumentFirst")
        check_eq(oa, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches oracle")
        check_eq(aa, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches oracle")
        got_fn, got_args, inner_prog = recover_held_call(oa[1])
        check_eq(got_fn, gp_callables[fn_name], f"{tag}: recovered callable equals actual {fn_name}")
        check_eq(got_args, exp_args, f"{tag}: recovered full original arguments")
        check_eq(eval_program(inner_prog, arg_first=False), oa, f"{tag}: held inner Call idempotent (Ordinary)")
        check_eq(eval_program(inner_prog, arg_first=True), oa, f"{tag}: held inner Call idempotent (ArgumentFirst)")

    # 4. 11 Overlapping multi-route & multiplicity cases compared with real Relay & Python oracle!
    expected_ov_ms = {
        "ov-both": [("Pair", "zero", "zero"), ("Pair", nat_sexp(1), True)],
        "ov-left": [("Pair", "zero", nat_sexp(1))],
        "ov-right": [("Pair", nat_sexp(1), False)],
        "ov2-zero": ["zero", nat_sexp(1)],
        "ov2-true": [("succ", True)],
        "fv-zero": ["zero", nat_sexp(1)],
        "dup-t": ["zero", "zero"],
        "split-2": ["zero", nat_sexp(1), nat_sexp(1), nat_sexp(2)],
        "amb-ov-0": ["zero", nat_sexp(1), nat_sexp(2)],
        "f-empty-hit": [],
        "emp-ov-0": [nat_sexp(1)],
    }
    for row in rows[33:44]:
        check(row[0] == "OvCase" and len(row) == 4, f"malformed OvCase {row!r}")
        tag, direct_vals, run_out = row[1], row[2], row[3]
        prog_ast, oa, ook, aa, aok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq((ook, aok), (True, True), f"{tag}: replays")
        check_eq(oa, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches oracle")
        check_eq(aa, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches oracle")
        exp_ms = multiset(expected_ov_ms[tag])
        check_eq(multiset(direct_vals), exp_ms, f"{tag}: direct Relay multiset & multiplicities")
        check_eq(multiset(frontier_answers(oa)), exp_ms, f"{tag}: Ordinary multiset & multiplicities match direct Relay")
        check_eq(multiset(frontier_answers(aa)), exp_ms, f"{tag}: ArgumentFirst multiset & multiplicities match direct Relay")
        if tag == "f-empty-hit":
            check_eq(oa, ("NoneLeft", "Start"), "f-empty matched-empty produces NoneLeft, not Held")
        elif tag == "emp-ov-0":
            check(oa[0] == "Both" and ("NoneLeft", "Start") in (oa[1], oa[2]), "emp-ov preserves NoneLeft route alongside Answer(1)")

    # 5. 13 General explicit case + overlap evaluation-order separation checks!
    for row in rows[44:57]:
        check(row[0] == "GenCase" and len(row) == 4, f"malformed GenCase {row!r}")
        tag, direct_vals, run_out = row[1], row[2], row[3]
        prog_ast, oa, ook, aa, aok = run_out[1:]
        verify_program_ast(prog_ast)
        check_eq((ook, aok), (True, True), f"{tag}: replays")
        check_eq(oa, eval_program(prog_ast, arg_first=False), f"{tag}: Ordinary matches oracle")
        check_eq(aa, eval_program(prog_ast, arg_first=True), f"{tag}: ArgumentFirst matches oracle")
        if tag in ("case-bool-miss", "case-nested-miss", "case-commit-empty"):
            check_eq(direct_vals, (), f"{tag}: direct Relay empty")
            check_eq(oa, ("NoneLeft", "Start"), f"{tag}: Ordinary NoneLeft")
            check_eq(aa, ("NoneLeft", "Start"), f"{tag}: ArgumentFirst NoneLeft")
        elif tag == "case-if-sep":
            check_eq(oa[0], "Answer", "if on non-bool holds, unlike explicit case")
            check(oa[1][0] == "Held" and oa[1][1][0] == "Branch", "if on non-bool returns Held(Branch ...)")
        elif tag == "order-ov-ae":
            check_eq(direct_vals, (), "order-ov-ae direct Relay empty")
            check_eq(oa, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "Ordinary evaluates arg0 amb before arg1 empty")
            check_eq(aa, ("NoneLeft", "Start"), "ArgumentFirst evaluates arg1 empty first")
        elif tag == "order-ov-ea":
            check_eq(direct_vals, (), "order-ov-ea direct Relay empty")
            check_eq(oa, ("NoneLeft", "Start"), "Ordinary evaluates arg0 empty first")
            check_eq(aa, ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start")), "ArgumentFirst evaluates arg1 amb before arg0 empty")
        else:
            check_eq(len(direct_vals), 1, f"{tag}: single direct Relay answer")
            check_eq(oa, ("Answer", direct_vals[0], "Start"), f"{tag}: Ordinary matches direct Relay")
            check_eq(aa, ("Answer", direct_vals[0], "Start"), f"{tag}: ArgumentFirst matches direct Relay")

    # 6. AskFor / Wait / revisit on overlapping multi-arg equation AND general explicit case!
    ask_row = rows[57]
    check(ask_row[0] == "AskOverlapAndCase" and len(ask_row) == 16, f"malformed AskOverlapAndCase {ask_row!r}")
    (
        ask_ov, ow_ov, aw_ov, og_both, ok_ob, ag_both, ok_ab, og_miss, ok_om,
        ask_case, ow_case, cg_hit, ok_ch, cg_miss, ok_cm,
    ) = ask_row[1:]
    check_eq((ok_ob, ok_ab, ok_om, ok_ch, ok_cm), (True, True, True, True, True), "all 5 AskFor revisits replay")
    o_ow = eval_program(ask_ov, world={}, arg_first=False)
    o_aw = eval_program(ask_ov, world={}, arg_first=True)
    check_eq(ow_ov, o_ow, "overlapping equation Ordinary Wait matches oracle")
    check_eq(aw_ov, o_aw, "overlapping equation ArgumentFirst Wait matches oracle")
    check_eq(ow_ov[1], "zero", "Ordinary waits on arg 0")
    check_eq(aw_ov[1], nat_sexp(1), "ArgumentFirst waits on arg 1")
    w_both = {"zero": "zero", nat_sexp(1): True}
    w_miss = {"zero": nat_sexp(1), nat_sexp(1): False}
    check_eq(og_both, eval_resume(w_both, o_ow, arg_first=False), "overlapping Ordinary revisit matches oracle")
    check_eq(ag_both, eval_resume(w_both, o_aw, arg_first=True), "overlapping ArgumentFirst revisit matches oracle")
    check_eq(frontier_answers(og_both), [("Pair", "zero", "zero"), ("Pair", nat_sexp(1), True)], "resumed overlap hits both routes in order")
    check_eq(og_miss, eval_resume(w_miss, o_ow, arg_first=False), "overlapping miss revisit matches oracle")
    check(og_miss[0] == "Answer" and og_miss[1][0] == "Held", "resumed overlap miss holds call")
    o_wc = eval_program(ask_case, world={}, arg_first=False)
    check_eq(ow_case, o_wc, "general case Wait matches oracle")
    check_eq(cg_hit, eval_resume({"zero": ("Pair", True, nat_sexp(1))}, o_wc, arg_first=False), "general case hit revisit matches oracle")
    check_eq(cg_miss, eval_resume({"zero": ("Pair", True, "zero")}, o_wc, arg_first=False), "general case miss revisit matches oracle")
    check_eq(cg_miss[0], "NoneLeft", "general case miss revisit produces NoneLeft")

    # 7. RequestReplay exact preservation & changed-destination refusals!
    rr_row = rows[58]
    check(rr_row[0] == "ReplayAndRevision" and len(rr_row) == 11, f"malformed ReplayAndRevision {rr_row!r}")
    exact, rr_ok, rr_bad_v, rr_bad_w, a1, ok1, a2, ok2, rev_bad1, rev_bad2 = rr_row[1:]
    check_eq(exact, True, "RequestReplay compiles byte-for-byte identically to baked theory:text RequestReplay")
    check_eq(rr_ok, ("Checked", "RequestReplay"), "RequestReplay valid derivation replays")
    check_eq(rr_bad_v, ("Rejected", "article"), "RequestReplay changed-verdict destination refused")
    check_eq(rr_bad_w, ("Rejected", "article"), "RequestReplay changed-world destination refused")
    check_eq((a1, ok1, a2, ok2), (("Answer", "zero", "Start"), True, ("Answer", nat_sexp(1), "Start"), True), "revised nested Space changes answer cleanly")
    check_eq((rev_bad1, rev_bad2), (("Rejected", "article"), ("Rejected", "article")), "revised nested Space refuses stale proof at both old and new answers")


# ---------------------------------------------------------------------------
# Section 5: Extended Negative Controls and Open-Variable Non-Mutation
# ---------------------------------------------------------------------------

def verify_extended_refusals(binary: Path) -> None:
    snippet = """
!(import! &self guest)
!(bind! &data-plus-eq (new-space))
!(add-atom &data-plus-eq (quote (Note harmless)))
!(add-atom &data-plus-eq (quote (= (inc $x) (succ $x))))

!(bind! &zeroarg (new-space))
!(add-atom &zeroarg (quote (= (f $x) (succ $x))))
!(add-atom &zeroarg (quote (= f zero)))

!(bind! &mc-leaf-conflict (new-space))
!(add-atom &mc-leaf-conflict (quote (= (f zero) zero)))
!(add-atom &mc-leaf-conflict (quote (= (f (succ $k)) $k)))
!(add-atom &mc-leaf-conflict (quote (= f zero)))

!(bind! &mc-arity-conflict (new-space))
!(add-atom &mc-arity-conflict (quote (= (f True) zero)))
!(add-atom &mc-arity-conflict (quote (= (f False $y) $y)))

!(bind! &mc-forged-space (new-space))
!(add-atom &mc-forged-space (quote (= (f $x) (Contextual 0 zero))))

!(bind! &mc-dead-broken (new-space))
!(add-atom &mc-dead-broken (quote (Note harmless)))
!(add-atom &mc-dead-broken (quote (= (good zero) zero)))
!(add-atom &mc-dead-broken (quote (= (good (succ $k)) (succ $k))))
!(add-atom &mc-dead-broken (quote (= (bad-sib (Pair $x $x)) $x)))

; Spaces with conflicting / sibling equations containing a non-scopeable opaque space.
!(bind! &opaque-val (new-space))
!(bind! &mc-opaque-rhs (new-space))
!(add-atom &mc-opaque-rhs (quote (= (f zero) zero)))
!(add-atom &mc-opaque-rhs (quote (= (f (succ $k)) $k)))
!(let $bad (cons-atom = (cons-atom (quote (f zero)) (cons-atom &opaque-val ())))
   (add-atom &mc-opaque-rhs $bad))

!(bind! &sc-opaque-rhs (new-space))
!(add-atom &sc-opaque-rhs (quote (= (f $x) (succ $x))))
!(let $bad (cons-atom = (cons-atom (quote (f $y)) (cons-atom &opaque-val ())))
   (add-atom &sc-opaque-rhs $bad))

!(bind! &mc-opaque-lhs (new-space))
!(add-atom &mc-opaque-lhs (quote (= (f zero) zero)))
!(add-atom &mc-opaque-lhs (quote (= (f (succ $k)) $k)))
!(let $lhs (cons-atom f (cons-atom &opaque-val ()))
   (let $bad (cons-atom = (cons-atom $lhs (quote (zero))))
     (add-atom &mc-opaque-lhs $bad)))

!(bind! &mc-opaque-sib (new-space))
!(add-atom &mc-opaque-sib (quote (= (good zero) zero)))
!(add-atom &mc-opaque-sib (quote (= (good (succ $k)) (succ $k))))
!(let $bad (cons-atom = (cons-atom (quote (bad $x)) (cons-atom &opaque-val ())))
   (add-atom &mc-opaque-sib $bad))

!(bind! &mc-lam-lhs (new-space))
!(add-atom &mc-lam-lhs (quote (= (good zero) zero)))
!(add-atom &mc-lam-lhs (quote (= (good (succ $k)) (succ $k))))
!(add-atom &mc-lam-lhs (quote (= (fn x x) zero)))

(= (add-self $a zero) $a)
(= (add-self $x (succ $m)) (succ (add-self $x $m)))

!(Neg dup-param-3arg (car-atom (guest:equation (quote (= (g $x $y $x) $y)))))
!(Neg nonlin-pair (car-atom (guest:equation (quote (= (same (Pair $x $x)) True)))))
!(Neg nonlin-nested-pair (car-atom (guest:equation (quote (= (same (Pair (succ $x) $x)) True)))))
!(Neg nonlin-deep-pair (car-atom (guest:equation (quote (= (same (Pair $a (Pair $b $a))) $b)))))
!(Neg nonlin-cross-arg-pair (car-atom (guest:program (Equations (quote ((= (f $x (Pair True $x)) $x)))) (quote (f zero (Pair True zero))))))
!(Neg nonlin-succ (car-atom (guest:program (Equations (quote ((= (f $x zero) $x) (= (f $x (succ $x)) $x)))) (quote (f zero zero)))))
!(Neg nonlin-other-vars (car-atom (guest:program (Equations (quote ((= (f $x $x zero) $x) (= (f $a $b (succ $k)) $a)))) (quote (f zero zero zero)))))
!(Neg nonlin-case-pair (car-atom (guest:program (quote (case (Pair zero zero) (((Pair $x $x) $x)))))))
!(Neg nonlin-case-unreachable (car-atom (guest:program (quote (case zero (($y $y) ((Pair $z $z) zero)))))))
!(Neg cross-row-open-var (car-atom (guest:program (Equations (quote ((= (f $x) $x) (= (g $y) (f $x))))) (quote (g zero)))))
!(Neg reserved-eq-sym (car-atom (guest:equation (quote (= (= $x) $x)))))
!(Neg reserved-fn-sym (car-atom (guest:equation (quote (= (fn $x) $x)))))
!(Neg reserved-quote-sym (car-atom (guest:equation (quote (= (quote $x) $x)))))
!(Neg reserved-true (car-atom (guest:equation (quote (= (True $x) $x)))))
!(Neg reserved-false (car-atom (guest:equation (quote (= (False $x) $x)))))
!(Neg reserved-pair (car-atom (guest:equation (quote (= (Pair $x) $x)))))
!(Neg reserved-amb (car-atom (guest:equation (quote (= (amb $x) $x)))))
!(Neg reserved-lam-head (car-atom (guest:equation (quote (= (lam $x) (succ $x))))))
!(Neg reserved-ctx-head (car-atom (guest:equation (quote (= (Contextual $x) (succ $x))))))
!(Neg unsup-ctor-pat (car-atom (guest:equation (quote (= (f (Foo $x)) $x)))))
!(Neg unsup-int-pat (car-atom (guest:equation (quote (= (f 42) zero)))))
!(Neg unsup-str-pat (car-atom (guest:equation (quote (= (f "hi") zero)))))
!(Neg unsup-nil-pat (car-atom (guest:equation (quote (= (f ()) zero)))))
!(Neg unsup-succ0-pat (car-atom (guest:equation (quote (= (f (succ)) zero)))))
!(Neg unsup-succ2-pat (car-atom (guest:equation (quote (= (f (succ $a $b)) $a)))))
!(Neg unsup-pair1-pat (car-atom (guest:equation (quote (= (f (Pair $a)) $a)))))
!(Neg unsup-pair3-pat (car-atom (guest:equation (quote (= (f (Pair $a $b $c)) $a)))))
!(Neg unsup-zero-app-pat (car-atom (guest:equation (quote (= (f (zero $x)) $x)))))
!(Neg unsup-true-app-pat (car-atom (guest:equation (quote (= (f (True $x)) $x)))))
!(Neg unsup-fn-pat (car-atom (guest:equation (quote (= (f (fn x x)) zero)))))
!(Neg unsup-amb-pat (car-atom (guest:equation (quote (= (f (amb zero zero)) zero)))))
!(Neg unsup-empty-pat (car-atom (guest:equation (quote (= (f (empty)) zero)))))
!(Neg malformed-case-empty (car-atom (guest:program (cons-atom case (quote (zero ()))))))
!(Neg malformed-case-arity1 (car-atom (guest:program (cons-atom case (quote (zero ((zero))))))))
!(Neg malformed-case-arity3 (car-atom (guest:program (cons-atom case (quote (zero ((zero zero zero))))))))
!(Neg malformed-case-nonlist (car-atom (guest:program (cons-atom case (quote (zero zero))))))
!(Neg malformed-case-ctor (car-atom (guest:program (quote (case zero (((Foo $x) $x)))))))
!(Neg malformed-case-free-dead (car-atom (guest:program (quote (case zero (($y $y) (zero $free)))))))
!(Neg non-list-args (car-atom (guest:invoke (quote (= (id $x) $x)) (Arguments zero))))
!(Neg open-invoke-arg (car-atom (guest:invoke (quote (= (add $x $y) $y)) (Arguments (quote (zero $free))))))
!(Neg unary-space-collision (car-atom (guest:program (quote (Space foo bar)))))
!(Neg unary-inspace-collision (car-atom (guest:program (quote (InSpace foo bar)))))
!(Neg non-eq-data-ignored (car-atom (guest:program (Space &data-plus-eq) (quote (inc zero)))))
!(Neg empty-wanted-ok (car-atom (guest:program (Space &data-plus-eq (quote ())) (quote (succ zero)))))
!(Neg non-list-wanted (car-atom (guest:program (Space &data-plus-eq inc) (quote (inc zero)))))
!(Neg reserved-wanted (car-atom (guest:program (Space &data-plus-eq (quote (succ))) (quote zero))))
!(Neg zeroarg-leaf-all (car-atom (guest:program (Space &zeroarg) (quote (f zero)))))
!(Neg zeroarg-leaf-sel (car-atom (guest:program (Space &zeroarg (quote (f))) (quote (f zero)))))
!(Neg forged-ctx-eq-valid (car-atom (guest:equation (quote (Contextual 1 (lam (= (f (idx 0)) (idx 0))))))))
!(Neg forged-ctx-eq-gen (car-atom (guest:equation (scope:generalize (quote (= (f $x) $x))))))
!(Neg forged-ctx-eq-junk (car-atom (guest:equation (quote (Contextual 5 42)))))
!(Neg forged-ctx-eqs-valid (car-atom (guest:program (Equations (quote ((Contextual 1 (lam (= (f (idx 0)) (idx 0))))))) (quote (f zero)))))
!(Neg forged-ctx-eqs-junk (car-atom (guest:program (Equations (quote ((Contextual 5 42)))) (quote zero))))
!(Neg forged-space-row (car-atom (guest:program (Space &mc-forged-space) (quote (f zero)))))
!(Neg open-source (car-atom (guest:program $open-src (quote zero))))
!(Neg open-space (car-atom (guest:program (Space $open-sp) (quote zero))))
!(Neg open-wanted-var (car-atom (guest:program (Space &data-plus-eq (quote (inc $open-nm))) (quote zero))))
!(Neg non-space-zero (car-atom (guest:program (Space zero) (quote zero))))
!(Neg non-space-int (car-atom (guest:program (Space 42) (quote zero))))
!(Neg non-space-str (car-atom (guest:program (Space "hi") (quote zero))))
!(Neg non-space-expr (car-atom (guest:program (Space (foo bar)) (quote zero))))
!(Neg non-space-sym (car-atom (guest:program (Space (quote &nope)) (quote zero))))
!(Neg non-space-sel (car-atom (guest:program (Space zero (quote ())) (quote zero))))
!(Neg non-space-world (car-atom (guest:program (Space (world:new (quote ()))) (quote zero))))
!(Neg non-scopeable-1arg (car-atom (guest:program &data-plus-eq)))
!(Neg non-scopeable-nested (car-atom (guest:program (cons-atom Pair (cons-atom zero (cons-atom &data-plus-eq ()))))))
!(Neg non-scopeable-goal (car-atom (guest:program (Space &data-plus-eq) &data-plus-eq)))
!(Neg mc-space-leaf-conflict (car-atom (guest:program (Space &mc-leaf-conflict) (quote (f zero)))))
!(Neg mc-space-leaf-conflict-sel (car-atom (guest:program (Space &mc-leaf-conflict (quote (f))) (quote (f zero)))))
!(Neg mc-space-arity-all (car-atom (guest:program (Space &mc-arity-conflict) (quote (f True)))))
!(Neg mc-space-arity-sel (car-atom (guest:program (Space &mc-arity-conflict (quote (f))) (quote (f True)))))
!(Neg mc-arity-mismatch (car-atom (guest:program (Equations (quote ((= (f zero) zero) (= (f (succ $k) $y) $y)))) (quote (f zero)))))
!(Neg mc-non-eq-row (car-atom (guest:program (Equations (quote ((= (f zero) zero) (not-an-eq)))) (quote (f zero)))))
!(Neg mc-cross-clause-var (car-atom (guest:program (Equations (quote ((= (f $a zero) $k) (= (f $x (succ $k)) $x)))) (quote (f zero zero)))))
!(Neg mc-free-zero-rhs (car-atom (guest:program (Equations (quote ((= (f zero) $free) (= (f (succ $k)) $k)))) (quote (f zero)))))
!(Neg mc-free-succ-rhs (car-atom (guest:program (Equations (quote ((= (f zero) zero) (= (f (succ $k)) (Pair $k $free))))) (quote (f zero)))))
!(Neg mc-forged-ctx-2nd (car-atom (guest:program (Equations (quote ((= (f zero) zero) (Contextual 1 (lam (= (f (succ (idx 0))) (idx 0))))))) (quote (f zero)))))
!(Neg mc-dead-broken-all (car-atom (guest:program (Space &mc-dead-broken) (quote (good zero)))))
!(Neg mc-dead-broken-sel-ok (car-atom (guest:program (Space &mc-dead-broken (quote (good))) (quote (good (succ zero))))))
!(Neg mc-self-sel-ok (car-atom (guest:program (Space &self (quote (add-self))) (quote (add-self (succ zero) (succ (succ zero)))))))
!(Neg mc-opaque-rhs-all (car-atom (guest:program (Space &mc-opaque-rhs) (quote (f zero)))))
!(Neg mc-opaque-rhs-sel (car-atom (guest:program (Space &mc-opaque-rhs (quote (f))) (quote (f zero)))))
!(Neg sc-opaque-rhs-all (car-atom (guest:program (Space &sc-opaque-rhs) (quote (f zero)))))
!(Neg sc-opaque-rhs-sel (car-atom (guest:program (Space &sc-opaque-rhs (quote (f))) (quote (f zero)))))
!(Neg mc-opaque-lhs-all (car-atom (guest:program (Space &mc-opaque-lhs) (quote (f zero)))))
!(Neg mc-opaque-lhs-sel (car-atom (guest:program (Space &mc-opaque-lhs (quote (f))) (quote (f zero)))))
!(Neg mc-opaque-sib-all (car-atom (guest:program (Space &mc-opaque-sib) (quote (good zero)))))
!(Neg mc-opaque-sib-sel-ok (car-atom (guest:program (Space &mc-opaque-sib (quote (good))) (quote (good (succ zero))))))
!(Neg mc-lam-lhs-all (car-atom (guest:program (Space &mc-lam-lhs) (quote (good zero)))))
!(Neg mc-lam-lhs-sel-ok (car-atom (guest:program (Space &mc-lam-lhs (quote (good))) (quote (good (succ zero))))))
!(NoMut eq-var (let $r (guest:equation $mv1) (Pair (get-metatype $mv1) (car-atom $r))))
!(NoMut inv-var (let $r (guest:invoke (quote (= (id $y) $y)) $mv2) (Pair (get-metatype $mv2) (car-atom $r))))
!(NoMut inv-args-var (let $r (guest:invoke (quote (= (id $y) $y)) (Arguments $mv3)) (Pair (get-metatype $mv3) (car-atom $r))))
!(NoMut inv-both-vars (let $r (guest:invoke $mv4 $mv5) (Pair (get-metatype $mv4) (Pair (get-metatype $mv5) (car-atom $r)))))
!(NoMut prog-var (let $r (guest:program $mv6 (quote zero)) (Pair (get-metatype $mv6) (car-atom $r))))
!(NoMut eqs-rows-var (let $r (guest:program (Equations $mv7) (quote zero)) (Pair (get-metatype $mv7) (car-atom $r))))
!(NoMut prog-head-var (let $r (guest:program (quote ($mv8 zero))) (Pair (get-metatype $mv8) (car-atom $r))))
!(NoMut src-head-var (let $r (guest:program (cons-atom $mv9 (cons-atom &data-plus-eq ())) (quote zero)) (Pair (get-metatype $mv9) (car-atom $r))))
!(NoMut inv-head-var (let $r (guest:invoke (quote (= (id $y) $y)) (quote ($mv10 zero))) (Pair (get-metatype $mv10) (car-atom $r))))
!(NoMut mc-open-clause (let $r (guest:program (Equations (cons-atom (quote (= (f zero) zero)) (cons-atom $mv11 ()))) (quote (f zero))) (Pair (get-metatype $mv11) (car-atom $r))))
!(NoMut case-open-arms (let $r (guest:program (cons-atom case (cons-atom zero (cons-atom $mv12 ())))) (Pair (get-metatype $mv12) (car-atom $r))))
"""
    rows = run_relay_snippet(binary, snippet, expected_unit_lines=41)
    check_eq(len(rows), 101, "extended refusal suite emits 101 rows")
    for row in rows[:90]:
        check(isinstance(row, tuple) and len(row) == 3 and row[0] == "Neg", f"malformed Neg row {row!r}")
        tag, res = row[1], row[2]
        if tag in ("non-eq-data-ignored", "empty-wanted-ok", "mc-dead-broken-sel-ok",
                   "mc-self-sel-ok", "mc-opaque-sib-sel-ok", "mc-lam-lhs-sel-ok"):
            check_eq(res, "Program", f"{tag} must compile to Program")
        else:
            check_eq(res, "Untranslated", f"negative control {tag} must return Untranslated")
    for row in rows[90:]:
        check(isinstance(row, tuple) and len(row) == 3 and row[0] == "NoMut", f"malformed NoMut row {row!r}")
        tag, pair = row[1], row[2]
        if tag == "inv-both-vars":
            check_eq(pair, ("Pair", "Variable", ("Pair", "Variable", "Untranslated")), f"{tag}: both open variables stay Variable")
        else:
            check_eq(pair, ("Pair", "Variable", "Untranslated"), f"{tag}: caller open variable must stay unmutated Variable")


# ---------------------------------------------------------------------------
# Section 6: ($ask Ports) Inspection on Plain and Scoped Guests
# ---------------------------------------------------------------------------

def verify_ports_request(binary: Path) -> None:
    snippet_sealed = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &plain (let (Book $p) &book ($p (quote (Open "Syntax")))))
!(bind! &scoped (let (Book $p) &book ($p (quote (Scoped "Syntax" (("Seal" 0)))))))
!(SealedPorts
   (let (Guest $id $v $ask) &plain ($ask Ports))
   (let (Guest $id $v $ask) &scoped ($ask Ports))
   (let (Guest $id $v $ask) &plain ($ask (quote (Ports))))
   (let (Guest $id $v $ask) &plain ($ask (quote (Ports extra)))))
"""
    rows = run_relay_snippet(
        binary,
        snippet_sealed,
        extra_args=["--relay-text", "source", str(SEALED_MODULE)],
        expected_unit_lines=4,
    )
    check_eq(len(rows), 1, "SealedPorts emits 1 row")
    check_eq(rows[0][0], "SealedPorts", "SealedPorts tag")
    plain_ports, scoped_ports, bad_p1, bad_p2 = rows[0][1], rows[0][2], rows[0][3], rows[0][4]
    check_eq(plain_ports, scoped_ports, "Plain and Scoped guests expose identical Ports list")
    check_eq(bad_p1, ("Outside", "request"), "(Ports) rejected as Outside request")
    check_eq(bad_p2, ("Outside", "request"), "(Ports extra) rejected as Outside request")
    expected_sealed_ports = (
        ("Ports", "localVar", 2, 0, ("Stage", "Term")),
        ("Ports", "scoped", 2, 0, ("Stage", "Term")),
        ("Ports", "closed", 1, 0, ("Term",)),
        ("Ports", "mentions", 2, 0, ("Stage", "Term")),
        ("Ports", "mayApply", 1, 0, ("Shape",)),
        ("Ports", "mayDrop", 1, 0, ("Shape",)),
        ("Ports", "normal", 2, 1, ("Stage", "Term", "Shape")),
        ("Ports", "ready", 1, 0, ("Term",)),
        ("Ports", "reduce", 2, 1, ("Stage", "Term", "Term")),
        ("Ports", "step", 1, 1, ("Term", "Term")),
    )
    check_eq(plain_ports, expected_sealed_ports, "Sealed ($ask Ports) matches Sealed.module Judgments")

    snippet_relay = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $p) &book ($p (quote (Open "Ordinary")))))
!(bind! &arg (let (Book $p) &book ($p (quote (Open "ArgumentFirst")))))
!(RelayPorts
   (let (Guest $id $v $ask) &ord ($ask Ports))
   (let (Guest $id $v $ask) &arg ($ask Ports)))
"""
    rrows = run_relay_snippet(
        binary,
        snippet_relay,
        extra_args=["--relay-text", "source", str(RELAY_MODULE)],
        expected_unit_lines=4,
    )
    check_eq(len(rrows), 1, "RelayPorts emits 1 row")
    ord_ports, arg_ports = rrows[0][1], rrows[0][2]
    check_eq(ord_ports, arg_ports, "Ordinary and ArgumentFirst expose identical Ports list")
    check(("Ports", "run", 3, 1, ("World", "Reads", "Program", "Frontier")) in ord_ports, "run port present in Ordinary")
    check(("Ports", "revisit", 4, 1, ("World", "Program", "Frontier", "World", "Frontier")) in ord_ports, "revisit port present in Ordinary")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    check(RELAY_MODULE.is_file(), f"missing Relay.module at {RELAY_MODULE}")
    check(SEALED_MODULE.is_file(), f"missing Sealed.module at {SEALED_MODULE}")
    check(EXAMPLE.is_file(), f"missing ordinary_programs.metta at {EXAMPLE}")

    caught = False
    try:
        tokenize_sexp('("unterminated')
    except CheckFailure:
        caught = True
    check(caught, "tokenize_sexp rejects unterminated string literals")

    verify_example_file(binary)
    verify_ast_structure_and_differential_matrix(binary)
    verify_multi_clause_matrix(binary)
    verify_unmatched_call_contract(binary)
    verify_general_patterns_and_overlap(binary)
    verify_extended_refusals(binary)
    verify_ports_request(binary)

    elapsed = time.monotonic() - t0
    print(f"OK: check_ordinary_programs passed {CHECKS} checks in {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
