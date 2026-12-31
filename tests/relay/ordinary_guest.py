"""Reference evaluator and compiler invariants for the Ordinary and ArgumentFirst guests."""
from __future__ import annotations

from typing import Any

from ordinary_checks import CheckFailure, check, nat_sexp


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
EMITTED_GUEST_ATOMS = frozenset({"zero", "Fail"})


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
                check(len(x) == 2 and type(x[1]) is int, f"malformed idx: {x!r}")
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
            if value != "zero":
                return ("Answer", ("Held", prog), reads)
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
