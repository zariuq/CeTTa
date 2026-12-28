"""Independent, binder-aware reference operations for checked application tests."""
from transport_support import S, check, parse_sexprs


DISALLOWED_SYMS = frozenset({
    "add-atom", "remove-atom", "add-reduct", "add-atoms",
    "remove-all-atoms", "change-state!", "new-state",
})
PROTECTED_PREFIXES = (
    "interface:", "math:", "module:", "type:", "theory:", "scope:",
    "principle:", "reasons:", "judgment:", "eqs:", "tel:", "pattern:", "induction:",
)
PROTECTED_BUILTINS = frozenset({
    "take", "search", "amb", "bind!", "import!", "import-as!", "quote",
    "map-atom", "filter-atom", "case", "let", "let*", "==", "if",
    "car-atom", "cdr-atom", "get-metatype",
})


def to_db(expr, ctx=()):
    """Convert surface or de Bruijn Relay AST into canonical de Bruijn tuples."""
    if isinstance(expr, S):
        if expr.text in ctx:
            return ("var", ctx[::-1].index(expr.text))
        return ("const", expr.text)
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad AST: {expr!r}")
    op = expr[0].text
    if op == "idx":
        check(len(expr) == 2 and type(expr[1]) is int and expr[1] >= 0, f"bad idx: {expr!r}")
        return ("var", expr[1])
    if op == "Sort":
        check(len(expr) == 2 and type(expr[1]) is int and expr[1] >= 0, f"bad Sort: {expr!r}")
        return ("Sort", expr[1])
    if op in ("Pi", "Sigma"):
        if len(expr) == 3:
            return (op, to_db(expr[1], ctx), to_db(expr[2], ctx + (None,)))
        check(len(expr) == 4 and isinstance(expr[1], S), f"bad {op}: {expr!r}")
        return (op, to_db(expr[2], ctx), to_db(expr[3], ctx + (expr[1].text,)))
    if op == "Lam":
        if len(expr) == 2:
            return ("BareLam", to_db(expr[1], ctx + (None,)))
        check(len(expr) == 3, f"bad Lam: {expr!r}")
        return ("Lam", to_db(expr[1], ctx), to_db(expr[2], ctx + (None,)))
    if op == "fn":
        if len(expr) == 3 and isinstance(expr[1], S):
            return ("BareLam", to_db(expr[2], ctx + (expr[1].text,)))
        check(len(expr) == 4 and isinstance(expr[1], S), f"bad fn: {expr!r}")
        return ("Lam", to_db(expr[2], ctx), to_db(expr[3], ctx + (expr[1].text,)))
    if op == "Ref":
        check(len(expr) >= 2 and isinstance(expr[1], S), f"bad Ref: {expr!r}")
        node = ("Ref", expr[1].text)
        for arg in expr[2:]:
            node = ("App", node, to_db(arg, ctx))
        return node
    if op in ("Case", "IndG"):
        check(len(expr) >= 2 and isinstance(expr[1], S), f"bad {op}: {expr!r}")
        return (op, ("const", expr[1].text)) + tuple(to_db(x, ctx) for x in expr[2:])
    return (op,) + tuple(to_db(x, ctx) for x in expr[1:])


def shift_db(term, delta, cutoff=0):
    tag = term[0]
    if tag == "var":
        return ("var", term[1] + delta) if term[1] >= cutoff else term
    if tag in ("const", "Sort", "Ref"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (tag, shift_db(term[1], delta, cutoff), shift_db(term[2], delta, cutoff + 1))
    if tag == "BareLam":
        return ("BareLam", shift_db(term[1], delta, cutoff + 1))
    return (tag,) + tuple(shift_db(x, delta, cutoff) for x in term[1:])


def subst_db(term, idx, val):
    tag = term[0]
    if tag == "var":
        if term[1] == idx:
            return val
        return ("var", term[1] - 1) if term[1] > idx else term
    if tag in ("const", "Sort", "Ref"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (tag, subst_db(term[1], idx, val), subst_db(term[2], idx + 1, shift_db(val, 1)))
    if tag == "BareLam":
        return ("BareLam", subst_db(term[1], idx + 1, shift_db(val, 1)))
    return (tag,) + tuple(subst_db(x, idx, val) for x in term[1:])


def py_peel_prefix(rule_db, early_dbs, later_dbs):
    """Independently compute the exact raw prefix residual: peel early args into rule, keep later args applied."""
    cur = rule_db
    for arg in early_dbs:
        check(cur[0] in ("Lam", "BareLam"), f"cannot peel non-lambda rule body: {cur!r}")
        body = cur[2] if cur[0] == "Lam" else cur[1]
        cur = subst_db(body, 0, arg)
    for arg in later_dbs:
        cur = ("App", cur, arg)
    return cur


def self_test_peeler():
    """Regression checks on to_db/shift_db/subst_db/py_peel_prefix (shadowing, mixed binders, open shift, labels)."""
    # 1. Shadowing & mixed named + anonymous de Bruijn binders.
    check(to_db(parse_sexprs("(fn x Nat (fn x Nat x))")[0]) ==
          ("Lam", ("const", "Nat"), ("Lam", ("const", "Nat"), ("var", 0))), "shadowing bug")
    check(to_db(parse_sexprs("(fn x Nat (Lam Nat x))")[0]) ==
          ("Lam", ("const", "Nat"), ("Lam", ("const", "Nat"), ("var", 1))), "mixed binder bug")
    check(to_db(parse_sexprs("(Pi x Nat (Sigma Nat x))")[0]) ==
          ("Pi", ("const", "Nat"), ("Sigma", ("const", "Nat"), ("var", 1))), "mixed Pi/Sigma bug")

    # 2. IndG family name and Case constructor label immunity under same-named binders.
    imm = to_db(parse_sexprs("(fn Nat (Sort 0) (fn zero Nat (IndG Nat (Params) (fn k Nat) (Cases (Case zero zero)) (Indices) zero)))")[0])
    indg = imm[2][2]
    check(indg[0] == "IndG" and indg[1] == ("const", "Nat"), f"IndG family captured: {indg!r}")
    zero_case = indg[4][1]
    check(zero_case == ("Case", ("const", "zero"), ("var", 0)), f"Case label captured: {zero_case!r}")

    # 3. Open-var shift under nested binders (cutoff > 0) + multi-arg Ref + 2-early/2-later peel.
    open_tm = ("Lam", ("const", "Nat"), ("App", ("var", 1), ("var", 0)))
    check(shift_db(open_tm, 2, 0) == ("Lam", ("const", "Nat"), ("App", ("var", 3), ("var", 0))), "shift_db bug")
    check(to_db(parse_sexprs("(Ref f a b)")[0]) ==
          ("App", ("App", ("Ref", "f"), ("const", "a")), ("const", "b")), "multi-arg Ref bug")
    rule = to_db(parse_sexprs("(fn a Nat (fn b Nat (fn c Nat (fn d Nat (App (App (Ref h) a) (Pair b (Pair c d)))))))")[0])
    peeled = py_peel_prefix(
        rule,
        [to_db(parse_sexprs("(fn z Nat (succ z))")[0]), to_db(parse_sexprs("(Ref x)")[0])],
        [to_db(parse_sexprs("(Ref y)")[0]), to_db(parse_sexprs("zero")[0])],
    )
    exp = to_db(parse_sexprs(
        "(App (App (fn c Nat (fn d Nat (App (App (Ref h) (fn z Nat (succ z))) (Pair (Ref x) (Pair c d))))) (Ref y)) zero)"
    )[0])
    check(peeled == exp, f"2-early/2-later peel mismatch: {peeled!r} != {exp!r}")


    rule = to_db(parse_sexprs("(fn a Nat (fn b Nat (fn c Nat (App (App (Ref h) a) (Pair b c)))))")[0])
    peeled = py_peel_prefix(
        rule,
        [to_db(parse_sexprs("(fn z Nat (succ z))")[0])],
        [to_db(parse_sexprs("(Ref y)")[0]), to_db(parse_sexprs("zero")[0])],
    )
    exp = to_db(parse_sexprs(
        "(App (App (fn b Nat (fn c Nat (App (App (Ref h) (fn z Nat (succ z))) (Pair b c)))) (Ref y)) zero)"
    )[0])
    check(peeled == exp, f"peel mismatch: {peeled!r} != {exp!r}")


def peano_to_int(expr):
    n = 0
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 2 and cur[0] == S("succ"):
        n += 1
        cur = cur[1]
    check(cur == S("zero"), f"expected Peano Nat, got {expr!r}")
    return n


def codomain(method, args):
    for arg in args:
        check(method[0] == "Pi", method)
        method = subst_db(method[2], 0, to_db(arg))
    return method


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def check_hygiene(forms, section, allow_eq_heads, *, allow_interface=False):
    for sym in walk_symbols(tuple(forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in {section}")
        if not allow_interface:
            check(not sym.startswith("interface:"), f"unexpected interface dependency {sym!r} in {section}")
    for tok in forms:
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            check(isinstance(head, S) and head.text in allow_eq_heads,
                  f"disallowed '=' definition {head!r} in {section}")
            check(not head.text.startswith(PROTECTED_PREFIXES), f"{section} shadows stdlib {head.text!r}")
            check(head.text not in PROTECTED_BUILTINS, f"{section} shadows builtin {head.text!r}")
