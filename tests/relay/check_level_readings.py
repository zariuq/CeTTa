"""Verify examples/relay/level_readings.metta with an independent bidirectional Python type-checker and controls."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/level_readings.metta"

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
ALLOWED_HEADER_EQS = frozenset({"pack-type", "verdict"})
FORBIDDEN_SUMMARY_SYMS = frozenset({
    "if", "bind!", "Checked", "Rejected", "Residual", "NotDerived", "Typed", "Normal",
})
EXP_VERDICT, = parse_sexprs("""
(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))
""")


class TypeFailure(Exception):
    """Expected typing rejection in the independent reference bidirectional checker."""


class NonSynthesizing(TypeFailure):
    """Term requires checking mode (e.g., bare lambda)."""


# --- Independent Python bidirectional cumulative type-checker (named -> de Bruijn core) ---
# Note: conversion here is untyped beta/proj/ann (sufficient for closed telescope fragment;
# typed Pi/Sigma eta is intentionally outside this minimal oracle).

def to_core(expr, ctx=()):
    """Convert surface MeTTa syntax to de Bruijn tuples (resolving innermost shadowed binders)."""
    if isinstance(expr, S):
        if expr.text in ctx:
            return ("var", ctx[::-1].index(expr.text))
        return ("const", expr.text)
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad surface expr: {expr!r}")
    op = expr[0].text
    if op == "Sort":
        check(len(expr) == 2 and isinstance(expr[1], int) and expr[1] >= 0, f"bad Sort: {expr!r}")
        return ("Sort", expr[1])
    if op == "idx":
        check(len(expr) == 2 and isinstance(expr[1], int) and expr[1] >= 0, f"bad idx: {expr!r}")
        return ("var", expr[1])
    if op in ("Pi", "Sigma"):
        if len(expr) == 3:
            return (op, to_core(expr[1], ctx), to_core(expr[2], ctx))
        check(len(expr) == 4 and isinstance(expr[1], S), f"bad {op}: {expr!r}")
        return (op, to_core(expr[2], ctx), to_core(expr[3], ctx + (expr[1].text,)))
    if op == "Lam":
        if len(expr) == 2:
            return ("BareLam", to_core(expr[1], ctx))
        if len(expr) == 3:
            return ("Lam", to_core(expr[1], ctx), to_core(expr[2], ctx))
        raise AssertionError(f"bad Lam: {expr!r}")
    if op == "fn":
        if len(expr) == 3 and isinstance(expr[1], S):
            return ("BareLam", to_core(expr[2], ctx + (expr[1].text,)))
        if len(expr) == 4 and isinstance(expr[1], S):
            return ("Lam", to_core(expr[2], ctx), to_core(expr[3], ctx + (expr[1].text,)))
        raise AssertionError(f"bad fn: {expr!r}")
    if op in ("App", "Pair", "Ann"):
        check(len(expr) == 3, f"bad {op}: {expr!r}")
        return (op, to_core(expr[1], ctx), to_core(expr[2], ctx))
    if op in ("Fst", "Snd", "Refl", "succ"):
        check(len(expr) == 2, f"bad {op}: {expr!r}")
        return (op, to_core(expr[1], ctx))
    if op == "Id":
        check(len(expr) == 4, f"bad Id: {expr!r}")
        return ("Id", to_core(expr[1], ctx), to_core(expr[2], ctx), to_core(expr[3], ctx))
    raise AssertionError(f"unsupported surface head {op!r} in {expr!r}")


def shift(term, delta, cutoff=0):
    tag = term[0]
    if tag == "var":
        return ("var", term[1] + delta) if term[1] >= cutoff else term
    if tag in ("const", "Sort"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (tag, shift(term[1], delta, cutoff), shift(term[2], delta, cutoff + 1))
    if tag == "BareLam":
        return ("BareLam", shift(term[1], delta, cutoff + 1))
    return (tag,) + tuple(shift(x, delta, cutoff) for x in term[1:])


def subst(term, idx, val):
    tag = term[0]
    if tag == "var":
        if term[1] == idx:
            return val
        return ("var", term[1] - 1) if term[1] > idx else term
    if tag in ("const", "Sort"):
        return term
    if tag in ("Pi", "Sigma", "Lam"):
        return (tag, subst(term[1], idx, val), subst(term[2], idx + 1, shift(val, 1)))
    if tag == "BareLam":
        return ("BareLam", subst(term[1], idx + 1, shift(val, 1)))
    return (tag,) + tuple(subst(x, idx, val) for x in term[1:])


def whnf(term, strict_dep=False):
    """Expose the operator or pair, never the unused operand or opposite field."""
    while True:
        tag = term[0]
        if tag == "Ann":
            term = term[2]
            continue
        if tag == "App":
            fn = whnf(term[1], strict_dep)
            if fn[0] == "Lam":
                term = subst(fn[2], 0, term[2])
                continue
            if fn[0] == "BareLam" and not strict_dep:
                term = subst(fn[1], 0, term[2])
                continue
            return ("App", fn, term[2])
        if tag == "Fst":
            p = whnf(term[1], strict_dep)
            if p[0] == "Pair":
                term = p[1]
                continue
            return ("Fst", p)
        if tag == "Snd":
            p = whnf(term[1], strict_dep)
            if p[0] == "Pair":
                term = p[2]
                continue
            return ("Snd", p)
        return term


def nf(term):
    """Full normal form in native mode (for independent normal-form predictions)."""
    t = whnf(term, False)
    if t[0] in ("var", "const", "Sort"):
        return t
    return (t[0],) + tuple(nf(x) for x in t[1:])


def conv(a, b):
    """Full structural conversion after weak-head normalization (native mode)."""
    a, b = whnf(a, False), whnf(b, False)
    if a == b:
        return True
    if a[0] != b[0] or len(a) != len(b):
        return False
    if a[0] in ("var", "const", "Sort"):
        return a == b
    return all(conv(x, y) for x, y in zip(a[1:], b[1:]))


def dep_joins(a, b):
    """Dependent joins on this grammar: head reduction, common root, successor and Pi."""
    a, b = whnf(a, True), whnf(b, True)
    if a == b:
        return True
    if a[0] == "succ" and b[0] == "succ":
        return dep_joins(a[1], b[1])
    if a[0] == "Pi" and b[0] == "Pi":
        return dep_joins(a[1], b[1]) and dep_joins(a[2], b[2])
    return False


def widens(a, b, strict_dep=False):
    """Cumulative subtyping: Sort/Sigma/Id-carrier covariant, Pi domain strictly INVARIANT."""
    if strict_dep:
        a, b = whnf(a, True), whnf(b, True)
        if a == b:
            return True
        if a[0] == "Sort" and b[0] == "Sort":
            return a[1] <= b[1]
        if a[0] == "Pi" and b[0] == "Pi":
            return dep_joins(a[1], b[1]) and widens(a[2], b[2], True)
        if a[0] == "Sigma" and b[0] == "Sigma":
            return widens(a[1], b[1], True) and widens(a[2], b[2], True)
        if a[0] == "Id" and b[0] == "Id":
            return widens(a[1], b[1], True) and dep_joins(a[2], b[2]) and dep_joins(a[3], b[3])
        return False
    a, b = whnf(a, False), whnf(b, False)
    if conv(a, b):
        return True
    if a[0] == "Sort" and b[0] == "Sort":
        return a[1] <= b[1]
    if a[0] == "Pi" and b[0] == "Pi":
        return conv(a[1], b[1]) and widens(a[2], b[2], False)
    if a[0] == "Sigma" and b[0] == "Sigma":
        return widens(a[1], b[1], False) and widens(a[2], b[2], False)
    if a[0] == "Id" and b[0] == "Id":
        return widens(a[1], b[1], False) and conv(a[2], b[2]) and conv(a[3], b[3])
    return False


def infer_sort(term, env, strict_dep=False):
    ty = py_infer(term, env, strict_dep)
    ty = whnf(ty, strict_dep)
    if ty[0] != "Sort":
        raise TypeFailure(f"expected Sort, got {ty!r}")
    return ty[1]


def py_infer(term, env=(), strict_dep=False):
    tag = term[0]
    if tag == "var":
        return shift(env[term[1]], term[1] + 1)
    if tag == "Sort":
        return ("Sort", term[1] + 1)
    if tag == "const":
        if term[1] in ("Nat", "Bool"):
            return ("Sort", 0)
        if term[1] == "zero":
            return ("const", "Nat")
        if term[1] in ("True", "False"):
            return ("const", "Bool")
        raise TypeFailure(f"unknown const {term[1]!r}")
    if tag == "succ":
        py_check(term[1], ("const", "Nat"), env, strict_dep)
        return ("const", "Nat")
    if tag in ("Pi", "Sigma"):
        l1 = infer_sort(term[1], env, strict_dep)
        l2 = infer_sort(term[2], (term[1],) + env, strict_dep)
        return ("Sort", max(l1, l2))
    if tag == "BareLam":
        raise NonSynthesizing("bare lambda cannot synthesize a type")
    if tag == "Lam":
        infer_sort(term[1], env, strict_dep)
        body_ty = py_infer(term[2], (term[1],) + env, strict_dep)
        return ("Pi", term[1], body_ty)
    if tag == "App":
        fn_ty = whnf(py_infer(term[1], env, strict_dep), strict_dep)
        if fn_ty[0] != "Pi":
            raise TypeFailure(f"expected Pi in App, got {fn_ty!r}")
        py_check(term[2], fn_ty[1], env, strict_dep)
        return subst(fn_ty[2], 0, term[2])
    if tag == "Pair":
        t1 = py_infer(term[1], env, strict_dep)
        t2 = py_infer(term[2], env, strict_dep)
        return ("Sigma", t1, shift(t2, 1))
    if tag == "Fst":
        p_ty = whnf(py_infer(term[1], env, strict_dep), strict_dep)
        if p_ty[0] != "Sigma":
            raise TypeFailure(f"expected Sigma in Fst, got {p_ty!r}")
        return p_ty[1]
    if tag == "Snd":
        p_ty = whnf(py_infer(term[1], env, strict_dep), strict_dep)
        if p_ty[0] != "Sigma":
            raise TypeFailure(f"expected Sigma in Snd, got {p_ty!r}")
        return subst(p_ty[2], 0, ("Fst", term[1]))
    if tag == "Id":
        lvl = infer_sort(term[1], env, strict_dep)
        py_check(term[2], term[1], env, strict_dep)
        py_check(term[3], term[1], env, strict_dep)
        return ("Sort", lvl)
    if tag == "Refl":
        a = py_infer(term[1], env, strict_dep)
        return ("Id", a, term[1], term[1])
    if tag == "Ann":
        infer_sort(term[1], env, strict_dep)
        py_check(term[2], term[1], env, strict_dep)
        return term[1]
    raise TypeFailure(f"unsupported term {term!r}")


def py_check(term, expected, env=(), strict_dep=False):
    exp = whnf(expected, strict_dep)
    if term[0] == "BareLam":
        if strict_dep:
            raise TypeFailure("BareLambda not admitted in authored Dependent theory")
        if exp[0] != "Pi":
            raise TypeFailure(f"expected Pi for BareLam, got {exp!r}")
        py_check(term[1], exp[2], (exp[1],) + env, False)
        return
    if term[0] == "Lam" and exp[0] == "Pi":
        infer_sort(term[1], env, strict_dep)
        dom_ok = dep_joins(term[1], exp[1]) if strict_dep else conv(term[1], exp[1])
        if not dom_ok:
            raise TypeFailure(f"Pi domain mismatch: {term[1]!r} != {exp[1]!r}")
        py_check(term[2], exp[2], (exp[1],) + env, strict_dep)
        return
    if term[0] == "Pair" and exp[0] == "Sigma":
        py_check(term[1], exp[1], env, strict_dep)
        py_check(term[2], subst(exp[2], 0, term[1]), env, strict_dep)
        return
    if not strict_dep and term[0] == "Refl" and exp[0] == "Id":
        py_check(term[1], exp[1], env, False)
        if not (conv(term[1], exp[2]) and conv(term[1], exp[3])):
            raise TypeFailure(f"Refl endpoints mismatch: {term[1]!r} vs {exp[2:]!r}")
        return
    inferred = py_infer(term, env, strict_dep)
    if not widens(inferred, exp, strict_dep):
        raise TypeFailure(f"inferred {inferred!r} does not widen to {exp!r}")


def py_accepts(term_ast, ty_ast, strict_dep=False):
    try:
        ty_core = to_core(ty_ast)
        infer_sort(ty_core, (), strict_dep)
        py_check(to_core(term_ast), ty_core, (), strict_dep)
        return True
    except TypeFailure:
        return False


def py_synthesizes(term_ast, strict_dep=False):
    try:
        return py_infer(to_core(term_ast), (), strict_dep)
    except TypeFailure:
        return None


def self_test_python_oracle():
    """Regression controls on the independent Python checker itself (shadowing + native vs Dependent precision)."""
    # B4: shadowed binder resolution must bind to innermost variable.
    shad = parse_sexprs("(fn x Nat (fn x Bool x))")[0]
    check(py_accepts(shad, parse_sexprs("(Pi x Nat (Pi x Bool Bool))")[0], False) is True, "shadowing native")
    check(py_accepts(shad, parse_sexprs("(Pi x Nat (Pi x Bool Bool))")[0], True) is True, "shadowing dep")
    check(py_accepts(shad, parse_sexprs("(Pi x Nat (Pi x Bool Nat))")[0], False) is False, "shadowing bad type")

    # The classifier itself may be a beta redex, even with explicit domains.
    computed, = parse_sexprs("(App (Ann (Pi n Nat (App (fn k Nat (Sort 0)) n)) (fn q Nat Nat)) zero)")
    for strict in (False, True):
        check(infer_sort(to_core(computed), (), strict) == 0, "computed classifier")

    # M1: exact Dependent limits vs native.
    for name, tm_s, ty_s in (
        ("IdDomCongr", "(fn p (Id (Sort 0) Nat Nat) zero)",
         "(Pi p (Id (Sort 0) (Fst (Pair Nat Bool)) Nat) Nat)"),
        ("AppArgCongr", "(fn f (Pi x Nat (Sort 0)) (fn p (App f zero) zero))",
         "(Pi f (Pi x Nat (Sort 0)) (Pi p (App f (Fst (Pair zero zero))) Nat))"),
    ):
        tm, ty = parse_sexprs(tm_s)[0], parse_sexprs(ty_s)[0]
        check(py_accepts(tm, ty, False) is True and py_accepts(tm, ty, True) is False,
              f"oracle precision regression on {name}")

    # A computed dependent Sigma supplies the second field's actual fibre.
    goal, = parse_sexprs("(App (fn unused Nat (Sigma A (Sort 0) (Id (Sort 0) A Nat))) zero)")
    for strict in (False, True):
        for item, accepted in (("Nat", True), ("Bool", False)):
            value, = parse_sexprs(f"(Pair {item} (Refl {item}))")
            check(py_accepts(value, goal, strict) is accepted, (item, goal, strict))

    # M2: native checking-mode Refl and dependent-Sigma bare lambda.
    for name, tm_s, ty_s in (
        ("CheckReflPair", "(Refl (Pair Nat (Refl Nat)))",
         "(Id (Sigma A (Sort 0) (Id (Sort 0) A Nat)) (Pair Nat (Refl Nat)) (Pair Nat (Refl Nat)))"),
        ("DepSigmaBareLam", "(Pair (fn x x) (Refl zero))",
         "(Sigma f (Pi x Nat Nat) (Id Nat (App f zero) zero))"),
    ):
        tm, ty = parse_sexprs(tm_s)[0], parse_sexprs(ty_s)[0]
        check(py_accepts(tm, ty, False) is True and py_accepts(tm, ty, True) is False,
              f"native checking-mode regression on {name}")


# --- Surface hygiene & verification ---

def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def check_hygiene(forms, section, allow_eq_heads):
    for sym in walk_symbols(tuple(forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in {section}")
    for tok in forms:
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            check(isinstance(head, S) and head.text in allow_eq_heads,
                  f"disallowed '=' definition {head!r} in {section}")
            check(not head.text.startswith(PROTECTED_PREFIXES), f"{section} shadows stdlib {head.text!r}")
            check(head.text not in PROTECTED_BUILTINS, f"{section} shadows builtin {head.text!r}")


def verify_surface():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    check_hygiene(header_forms, "header", ALLOWED_HEADER_EQS)
    check_hygiene(summary_forms, "summary", frozenset())

    eqs = {}
    binds = {}
    for i, tok in enumerate(header_forms):
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            eqs[tok[1][0].text] = tok
        if tok == S("!") and i + 1 < len(header_forms):
            form = header_forms[i + 1]
            if isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]

    check(eqs.get("verdict") == EXP_VERDICT, f"verdict helper mismatch: {eqs.get('verdict')!r}")
    req = {"&T0", "&T1", "&T-wide-dom", "&fam", "&bare", "&value", "&value-wide", "&bad-slot",
           "&ann0", "&ann1", "&ann0-bare", "&ann-wide", "&app0", "&app1", "&app0-bare",
           "&fst0", "&eqp0", "&eqp1", "&eqp0-bare", "&self0", "&self0-at", "&contra-tm", "&contra-ty"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")

    summary_syms = set(walk_symbols(tuple(summary_forms)))
    for sym in ("type:infer", "type:check", "type:normal", "theory:check", "Dependent",
                "&T0", "&T1", "&T-wide-dom", "&bare", "&value", "&ann0", "&ann1",
                "&ann-wide", "&eqp0", "&eqp1", "&self0", "&self0-at", "&contra-tm", "&contra-ty"):
        check(sym in summary_syms, f"summary missing real call/binding {sym!r}")
    for bad in FORBIDDEN_SUMMARY_SYMS:
        check(bad not in summary_syms, f"disallowed symbol {bad!r} in summary")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and rows[0][0] == S("LevelReadings") and len(rows[0]) == 6,
          f"unexpected summary output: {rows!r}")
    _, synth, two_lvls, projs, rejs, auth = rows[0]

    check(synth == (
        S("Synthesis"),
        (S("Bare"), (S("Residual"), S("domain-required"))),
        (S("Value"), S("Typed")),
        (S("Ann0Bare"), S("Typed")),
        (S("Ann0"), S("Typed")),
    ), f"unexpected Synthesis: {synth!r}")

    check(two_lvls == (
        S("TwoLevels"),
        (S("Bare0"), S("Checked")),
        (S("Bare1"), S("Checked")),
        (S("Value0"), S("Checked")),
        (S("Value1"), S("Checked")),
        (S("LiftBare"), S("Checked")),
        (S("LiftValue"), S("Checked")),
    ), f"unexpected TwoLevels: {two_lvls!r}")

    id00 = (S("Id"), S("Nat"), S("zero"), S("zero"))
    check(projs == (
        S("Projections"),
        (S("Fst0"), (S("Normal"), (S("Sort"), 0), id00)),
        (S("Eqp0At0"), S("Checked")),
        (S("Eqp0At1"), S("Checked")),
        (S("Eqp0Bare1"), S("Checked")),
        (S("Eqp0Norm"), (S("Normal"), (S("Id"), (S("Sort"), 0), id00, id00), (S("Refl"), id00))),
        (S("Self0At"), (S("Normal"), (S("Id"), id00, (S("Refl"), S("zero")), (S("Refl"), S("zero"))),
                        (S("Refl"), (S("Refl"), S("zero"))))),
    ), f"unexpected Projections: {projs!r}")

    check(rejs == (
        S("Rejections"),
        (S("DownAnn1To0"), (S("Rejected"), S("type-mismatch"))),
        (S("DownEqp1To0"), (S("Rejected"), S("type-mismatch"))),
        (S("DomainUp"), (S("Rejected"), S("type-mismatch"))),
        (S("DomainContra"), (S("Rejected"), S("type-mismatch"))),
        (S("PiContra"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongSlot"), (S("Rejected"), S("endpoints"))),
    ), f"unexpected Rejections: {rejs!r}")

    check(auth == (
        S("AuthoredDependent"),
        (S("Val0"), (S("Checked"), S("Dependent"))),
        (S("Val1"), (S("Checked"), S("Dependent"))),
        (S("LiftValue"), (S("Checked"), S("Dependent"))),
        (S("Eqp0At1"), (S("Checked"), S("Dependent"))),
        (S("HasSelf0"), (S("Checked"), S("Dependent"))),
        (S("DownAnn1To0"), (S("NotDerived"), S("Dependent"))),
        (S("DownEqp1To0"), (S("NotDerived"), S("Dependent"))),
        (S("DomainUp"), (S("NotDerived"), S("Dependent"))),
        (S("DomainContra"), (S("NotDerived"), S("Dependent"))),
        (S("PiContra"), (S("NotDerived"), S("Dependent"))),
        (S("WrongSlot"), (S("NotDerived"), S("Dependent"))),
        (S("BareOutside"), (S("NotDerived"), S("Dependent"))),
        (S("SelfAtBound"), (S("Checked"), S("Dependent"))),
    ), f"unexpected AuthoredDependent: {auth!r}")


def verify_coupled_oracle(binary):
    """Extract live bindings from level_readings.metta, run Python oracle + direct CeTTa checks 1:1 without helpers."""
    probe = example_parts()[0] + """
!(let* (($t0 &T0) ($t1 &T1) ($t2 (pack-type 2)) ($tw &T-wide-dom) ($f &fam)
        ($vb &bare) ($vl &value) ($vw &value-wide) ($vbad &bad-slot)
        ($a0 &ann0) ($a1 &ann1) ($a2 (quote (Ann $t2 $vl))) ($a0b &ann0-bare) ($aw &ann-wide)
        ($p0 &app0) ($p1 &app1) ($p0b &app0-bare)
        ($f0 &fst0) ($e0 &eqp0) ($e1 &eqp1) ($e0b &eqp0-bare) ($s0 &self0) ($sa &self0-at)
        ($ctm &contra-tm) ($cty &contra-ty)
        ($eq0-ty   (quote (Id (Sort 0) $f0 (App $f zero))))
        ($eq1-ty   (quote (Id (Sort 1) $f0 (App $f zero))))
        ($eq2-ty   (quote (Id (Sort 2) $f0 (App $f zero))))
        ($eq1b-ty  (quote (Id (Sort 1) (Fst $p0b) (App $f zero))))
        ($eq0-down (quote (Id (Sort 0) (Fst $p1) (App $f zero))))
        ($self0-ty (quote (Pi x $f0 (Id $f0 x x))))
        ($sa-ty    (quote (Id (Id Nat zero zero) (Refl zero) (Refl zero))))
        ((Typed $vl-inf) (type:infer $vl))
        ((Typed $a0-inf) (type:infer $a0))
        ((Typed $a0b-inf) (type:infer $a0b))
        ($bare-pair (quote (Pair (Id Nat zero zero) (Refl (Id Nat zero zero)))))
        ($dep-sig0  (quote (Sigma A (Sort 0) (Id (Sort 0) A (Id Nat zero zero)))))
        ($dep-sig1  (quote (Sigma A (Sort 1) (Id (Sort 1) A (Id Nat zero zero)))))
        ((Typed $bp-inf) (type:infer $bare-pair))
        ($fam2 (quote (fn k Nat (IndG Nat (Params) (fn _ (Sort 0))
                         (Cases (Case zero Bool) (Case succ (fn _ (fn _ Nat)))) (Indices) k))))
        ($app-fam2 (quote (App $a0 $fam2)))
        ($drv-lift (theory:derive Dependent (quote (checks $a0 $t1)) 120000))
        ($art-lift (theory:article $drv-lift)))
   (Oracle
     (Bindings
       (T0 $t0) (T1 $t1) (T2 $t2) (TWide $tw) (Fam $f)
       (Bare $vb) (Val $vl) (ValWide $vw) (BadSlot $vbad)
       (Ann0 $a0) (Ann1 $a1) (Ann2 $a2) (Ann0Bare $a0b) (AnnWide $aw)
       (App0 $p0) (App1 $p1) (App0Bare $p0b)
       (Fst0 $f0) (Eqp0 $e0) (Eqp1 $e1) (Eqp0Bare $e0b) (Self0 $s0) (Self0At $sa)
       (ContraTm $ctm) (ContraTy $cty)
       (Eq0Ty $eq0-ty) (Eq1Ty $eq1-ty) (Eq2Ty $eq2-ty) (Eq1bTy $eq1b-ty)
       (Eq0Down $eq0-down) (Self0Ty $self0-ty) (SaTy $sa-ty))
     (DirectSynth
       (car-atom (type:infer $vb))
       (== $a0-inf $a0b-inf)
       (car-atom (type:equal (Sort 1) $a0-inf $t0))
       (car-atom (type:equal (Sort 1) $vl-inf $t0))
       (car-atom (type:equal (Sort 1) $bp-inf $dep-sig0)))
     (DirectMatrix
       (bare@T0     (car-atom (type:check $vb $t0))       (theory:check Dependent (quote (checks $vb $t0)) 120000))
       (bare@T1     (car-atom (type:check $vb $t1))       (theory:check Dependent (quote (checks $vb $t1)) 120000))
       (bare@T2     (car-atom (type:check $vb $t2))       (theory:check Dependent (quote (checks $vb $t2)) 160000))
       (val@T0      (car-atom (type:check $vl $t0))       (theory:check Dependent (quote (checks $vl $t0)) 120000))
       (val@T1      (car-atom (type:check $vl $t1))       (theory:check Dependent (quote (checks $vl $t1)) 120000))
       (val@T2      (car-atom (type:check $vl $t2))       (theory:check Dependent (quote (checks $vl $t2)) 160000))
       (ann0@T1     (car-atom (type:check $a0 $t1))       (theory:check Dependent (quote (checks $a0 $t1)) 120000))
       (ann0@T2     (car-atom (type:check $a0 $t2))       (theory:check Dependent (quote (checks $a0 $t2)) 160000))
       (ann0b@T1    (car-atom (type:check $a0b $t1))      (theory:check Dependent (quote (checks $a0b $t1)) 120000))
       (ann0b@T2    (car-atom (type:check $a0b $t2))      (theory:check Dependent (quote (checks $a0b $t2)) 160000))
       (eqp0@0      (car-atom (type:check $e0 $eq0-ty))   (theory:check Dependent (quote (checks $e0 $eq0-ty)) 120000))
       (eqp0@1      (car-atom (type:check $e0 $eq1-ty))   (theory:check Dependent (quote (checks $e0 $eq1-ty)) 120000))
       (eqp0@2      (car-atom (type:check $e0 $eq2-ty))   (theory:check Dependent (quote (checks $e0 $eq2-ty)) 160000))
       (eqp0b@1     (car-atom (type:check $e0b $eq1b-ty)) (theory:check Dependent (quote (checks $e0b $eq1b-ty)) 120000))
       (self0@refl  (car-atom (type:check $sa $sa-ty))    (theory:check Dependent (quote (checks $sa $sa-ty)) 120000))
       (down1->0    (car-atom (type:check $a1 $t0))       (theory:check Dependent (quote (checks $a1 $t0)) 120000))
       (down2->1    (car-atom (type:check $a2 $t1))       (theory:check Dependent (quote (checks $a2 $t1)) 160000))
       (downEq1->0  (car-atom (type:check $e1 $eq0-down)) (theory:check Dependent (quote (checks $e1 $eq0-down)) 120000))
       (domainUp    (car-atom (type:check $a0 $tw))       (theory:check Dependent (quote (checks $a0 $tw)) 120000))
       (domainContra (car-atom (type:check $aw $t1))      (theory:check Dependent (quote (checks $aw $t1)) 120000))
       (piContra    (car-atom (type:check $ctm $cty))     (theory:check Dependent (quote (checks $ctm $cty)) 120000))
       (wrongSlot   (car-atom (type:check $vbad $t0))     (theory:check Dependent (quote (checks $vbad $t0)) 120000)))
     (HasSelf0Direct
       (car-atom (type:check $s0 $self0-ty))
       (theory:check Dependent (quote (has $s0 $self0-ty)) 120000))
     (NormsDirect
       (type:normal $f0)
       (type:normal $e0)
       (type:normal $sa))
     (BarePairChecks
       (car-atom (type:check $bare-pair $dep-sig0))
       (car-atom (type:check $bare-pair $dep-sig1))
       (theory:check Dependent (quote (checks $bare-pair $dep-sig0)) 120000)
       (theory:check Dependent (quote (checks $bare-pair $dep-sig1)) 120000))
     (UnseenFamily
       (type:normal (quote (Fst $app-fam2)))
       (type:normal (quote (App (Snd (Snd $app-fam2)) True))))
     (ArticleReplay
       (car-atom $drv-lift)
       (theory:replay Dependent (quote (checks $a0 $t1)) $art-lift 120000)
       (theory:replay Dependent (quote (checks $a1 $t0)) $art-lift 120000))))
"""
    # Avoid inline quote inside type:normal for UnseenFamily by binding in let*.
    probe = probe.replace(
        "($app-fam2 (quote (App $a0 $fam2)))",
        "($app-fam2 (quote (App $a0 $fam2))) ($fst-fam2 (quote (Fst $app-fam2))) ($self-fam2-at (quote (App (Snd (Snd $app-fam2)) True)))",
    ).replace(
        "(type:normal (quote (Fst $app-fam2)))\n       (type:normal (quote (App (Snd (Snd $app-fam2)) True)))",
        "(type:normal $fst-fam2)\n       (type:normal $self-fam2-at)",
    )
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}
    B = {entry[0].text: entry[1] for entry in data["Bindings"]}

    # 1. Verify extracted runtime bindings match canonical telescope structure (de Bruijn / alpha-exact!).
    exp_t0 = parse_sexprs("(Pi f (Pi k Nat (Sort 0)) (Sigma A (Sort 0) (Sigma eq (Id (Sort 0) A (App f zero)) (Pi x A (Id A x x)))))")[0]
    exp_t1 = parse_sexprs("(Pi f (Pi k Nat (Sort 0)) (Sigma A (Sort 1) (Sigma eq (Id (Sort 1) A (App f zero)) (Pi x A (Id A x x)))))")[0]
    exp_tw = parse_sexprs("(Pi f (Pi k Nat (Sort 1)) (Sigma A (Sort 1) (Sigma eq (Id (Sort 1) A (App f zero)) (Pi x A (Id A x x)))))")[0]
    check((to_core(B["T0"]), to_core(B["T1"]), to_core(B["TWide"])) == (to_core(exp_t0), to_core(exp_t1), to_core(exp_tw)),
          "extracted telescope types mismatch")
    check(to_core(B["ContraTm"]) == to_core(parse_sexprs("(Ann (Pi T (Sort 1) Nat) (fn T (Sort 1) zero))")[0])
          and to_core(B["ContraTy"]) == to_core(parse_sexprs("(Pi T (Sort 0) Nat)")[0]),
          "contravariant Pi bindings mismatch")

    # 2. Direct synthesis checks (coupled with Python oracle).
    check(py_synthesizes(B["Bare"], False) is None, "Python oracle must reject inferring &bare")
    val_inf = py_synthesizes(B["Val"], False)
    check(val_inf is not None and not widens(val_inf, to_core(B["T0"]), False),
          "&value inferred non-dependent Sigma must NOT widen to dependent &T0")
    check(py_synthesizes(B["Ann0Bare"], False) == to_core(B["T0"]), "Ann0Bare must synthesize &T0")
    check(data["DirectSynth"] == (S("Residual"), S("True"), S("Equal"), S("Rejected"), S("Rejected")),
          f"DirectSynth mismatch: {data['DirectSynth']!r}")

    # 3. 1:1 agreement across all 22 (native, Dependent) judgments using ONLY extracted ASTs!
    pairs = {
        "bare@T0": (B["Bare"], B["T0"]),
        "bare@T1": (B["Bare"], B["T1"]),
        "bare@T2": (B["Bare"], B["T2"]),
        "val@T0": (B["Val"], B["T0"]),
        "val@T1": (B["Val"], B["T1"]),
        "val@T2": (B["Val"], B["T2"]),
        "ann0@T1": (B["Ann0"], B["T1"]),
        "ann0@T2": (B["Ann0"], B["T2"]),
        "ann0b@T1": (B["Ann0Bare"], B["T1"]),
        "ann0b@T2": (B["Ann0Bare"], B["T2"]),
        "eqp0@0": (B["Eqp0"], B["Eq0Ty"]),
        "eqp0@1": (B["Eqp0"], B["Eq1Ty"]),
        "eqp0@2": (B["Eqp0"], B["Eq2Ty"]),
        "eqp0b@1": (B["Eqp0Bare"], B["Eq1bTy"]),
        "self0@refl": (B["Self0At"], B["SaTy"]),
        "down1->0": (B["Ann1"], B["T0"]),
        "down2->1": (B["Ann2"], B["T1"]),
        "downEq1->0": (B["Eqp1"], B["Eq0Down"]),
        "domainUp": (B["Ann0"], B["TWide"]),
        "domainContra": (B["AnnWide"], B["T1"]),
        "piContra": (B["ContraTm"], B["ContraTy"]),
        "wrongSlot": (B["BadSlot"], B["T0"]),
    }
    expected_counts = {"nat_ok": 15, "dep_ok": 9}
    got_nat_ok = got_dep_ok = 0
    for row in data["DirectMatrix"]:
        name, cetta_nat, cetta_dep = row[0].text, row[1], row[2]
        tm, ty = pairs[name]
        py_nat = py_accepts(tm, ty, strict_dep=False)
        py_dep = py_accepts(tm, ty, strict_dep=True)
        got_nat_ok += int(py_nat)
        got_dep_ok += int(py_dep)
        check(cetta_nat == (S("Checked") if py_nat else S("Rejected")),
              f"Native vs Python mismatch on {name}: cetta={cetta_nat!r} py={py_nat}")
        check(cetta_dep == ((S("Checked"), S("Dependent")) if py_dep else (S("NotDerived"), S("Dependent"))),
              f"Dependent vs Python mismatch on {name}: cetta={cetta_dep!r} py={py_dep}")
    check((got_nat_ok, got_dep_ok) == (expected_counts["nat_ok"], expected_counts["dep_ok"]),
          f"unexpected positive counts: {(got_nat_ok, got_dep_ok)}")

    # 4. HasSelf0 + exact normal-form cross-checks (Python nf() vs CeTTa type:normal).
    check(py_synthesizes(B["Self0"], True) == to_core(B["Self0Ty"]), "Python Dependent has Self0 mismatch")
    check(data["HasSelf0Direct"] == (S("Checked"), (S("Checked"), S("Dependent"))),
          f"HasSelf0Direct mismatch: {data['HasSelf0Direct']!r}")

    id00 = (S("Id"), S("Nat"), S("zero"), S("zero"))
    check(nf(to_core(B["Fst0"])) == to_core(id00), "Python nf(Fst0) mismatch")
    check(nf(to_core(B["Eqp0"])) == to_core((S("Refl"), id00)), "Python nf(Eqp0) mismatch")
    check(nf(to_core(B["Self0At"])) == to_core((S("Refl"), (S("Refl"), S("zero")))), "Python nf(Self0At) mismatch")
    check(data["NormsDirect"] == (
        (S("Normal"), (S("Sort"), 0), id00),
        (S("Normal"), (S("Id"), (S("Sort"), 0), id00, id00), (S("Refl"), id00)),
        (S("Normal"), (S("Id"), id00, (S("Refl"), S("zero")), (S("Refl"), S("zero"))),
         (S("Refl"), (S("Refl"), S("zero")))),
    ), f"NormsDirect mismatch: {data['NormsDirect']!r}")

    # 5. Bare dependent Pair, unseen IndG Nat family, and Dependent proof-article replay.
    check(data["BarePairChecks"] == (
        S("Checked"), S("Checked"), (S("Checked"), S("Dependent")), (S("Checked"), S("Dependent")),
    ), f"BarePairChecks mismatch: {data['BarePairChecks']!r}")
    check(data["UnseenFamily"] == (
        (S("Normal"), (S("Sort"), 0), S("Bool")),
        (S("Normal"), (S("Id"), S("Bool"), S("True"), S("True")), (S("Refl"), S("True"))),
    ), f"UnseenFamily mismatch: {data['UnseenFamily']!r}")
    check(data["ArticleReplay"] == (
        S("Derived"), (S("Checked"), S("Dependent")), (S("Rejected"), S("article")),
    ), f"ArticleReplay mismatch: {data['ArticleReplay']!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== LEVEL-READINGS EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  level_readings.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    self_test_python_oracle()
    verify_surface()
    verify_example(binary)
    verify_coupled_oracle(binary)
    print("PASS: level_readings example, coupled bidirectional Python checker (22x2 matrix), native vs Dependent & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
