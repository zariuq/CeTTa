#!/usr/bin/env python3
"""Independent oracle, open/ill-typed neighbour, and revise-and-replay checks
for the intrinsically typed System T evaluator in examples/relay/typed_evaluator.metta.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol as S, parse_sexprs  # noqa: E402

EXAMPLE = ROOT / "examples/relay/typed_evaluator.metta"
PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


# ============================================================================
# Independent Python System T AST, Type Checker, Renamer, Substituter, Evaluator
# ============================================================================

class PyTypeError(Exception):
    pass


class Ty:
    pass


@dataclass(frozen=True)
class TNat(Ty):
    pass


@dataclass(frozen=True)
class TBool(Ty):
    pass


@dataclass(frozen=True)
class TProd(Ty):
    left: Ty
    right: Ty


@dataclass(frozen=True)
class TArr(Ty):
    dom: Ty
    cod: Ty


NAT = TNat()
BOOL = TBool()


class Term:
    pass


@dataclass(frozen=True)
class TVar(Term):
    index: int


@dataclass(frozen=True)
class TLam(Term):
    dom: Ty
    body: Term


@dataclass(frozen=True)
class TApp(Term):
    fn: Term
    arg: Term


@dataclass(frozen=True)
class TZero(Term):
    pass


@dataclass(frozen=True)
class TSucc(Term):
    n: Term


@dataclass(frozen=True)
class TNatRec(Term):
    res_ty: Ty
    base: Term
    step: Term
    count: Term


@dataclass(frozen=True)
class TFalse(Term):
    pass


@dataclass(frozen=True)
class TTrue(Term):
    pass


@dataclass(frozen=True)
class TIf(Term):
    res_ty: Ty
    cond: Term
    thn: Term
    els: Term


@dataclass(frozen=True)
class TPair(Term):
    left: Term
    right: Term


@dataclass(frozen=True)
class TFst(Term):
    pair: Term


@dataclass(frozen=True)
class TSnd(Term):
    pair: Term


def py_num(n: int) -> Term:
    t: Term = TZero()
    for _ in range(n):
        t = TSucc(t)
    return t


def py_typecheck(ctx: tuple[Ty, ...], term: Term) -> Ty:
    if isinstance(term, TVar):
        if term.index < 0 or term.index >= len(ctx):
            raise PyTypeError(f"unbound variable index {term.index} in ctx len {len(ctx)}")
        return ctx[term.index]
    if isinstance(term, TLam):
        cod = py_typecheck((term.dom,) + ctx, term.body)
        return TArr(term.dom, cod)
    if isinstance(term, TApp):
        ft = py_typecheck(ctx, term.fn)
        if not isinstance(ft, TArr):
            raise PyTypeError(f"applying non-function of type {ft}")
        at = py_typecheck(ctx, term.arg)
        if at != ft.dom:
            raise PyTypeError(f"argument type mismatch: got {at}, expected {ft.dom}")
        return ft.cod
    if isinstance(term, TZero):
        return NAT
    if isinstance(term, TSucc):
        nt = py_typecheck(ctx, term.n)
        if nt != NAT:
            raise PyTypeError(f"succ expects Nat, got {nt}")
        return NAT
    if isinstance(term, TNatRec):
        zt = py_typecheck(ctx, term.base)
        if zt != term.res_ty:
            raise PyTypeError(f"natrec base type mismatch: got {zt}, expected {term.res_ty}")
        st = py_typecheck(ctx, term.step)
        want_step = TArr(NAT, TArr(term.res_ty, term.res_ty))
        if st != want_step:
            raise PyTypeError(f"natrec step type mismatch: got {st}, expected {want_step}")
        nt = py_typecheck(ctx, term.count)
        if nt != NAT:
            raise PyTypeError(f"natrec count expects Nat, got {nt}")
        return term.res_ty
    if isinstance(term, (TFalse, TTrue)):
        return BOOL
    if isinstance(term, TIf):
        ct = py_typecheck(ctx, term.cond)
        if ct != BOOL:
            raise PyTypeError(f"if condition expects Bool, got {ct}")
        tt = py_typecheck(ctx, term.thn)
        et = py_typecheck(ctx, term.els)
        if tt != term.res_ty or et != term.res_ty:
            raise PyTypeError(f"if branch mismatch: {tt} vs {et}, expected {term.res_ty}")
        return term.res_ty
    if isinstance(term, TPair):
        return TProd(py_typecheck(ctx, term.left), py_typecheck(ctx, term.right))
    if isinstance(term, TFst):
        pt = py_typecheck(ctx, term.pair)
        if not isinstance(pt, TProd):
            raise PyTypeError(f"fst expects Prod, got {pt}")
        return pt.left
    if isinstance(term, TSnd):
        pt = py_typecheck(ctx, term.pair)
        if not isinstance(pt, TProd):
            raise PyTypeError(f"snd expects Prod, got {pt}")
        return pt.right
    raise PyTypeError(f"unknown term {term!r}")


def py_ren(term: Term, ren_fn) -> Term:
    if isinstance(term, TVar):
        return TVar(ren_fn(term.index))
    if isinstance(term, TLam):
        return TLam(term.dom, py_ren(term.body, lambda i: 0 if i == 0 else ren_fn(i - 1) + 1))
    if isinstance(term, TApp):
        return TApp(py_ren(term.fn, ren_fn), py_ren(term.arg, ren_fn))
    if isinstance(term, TZero):
        return term
    if isinstance(term, TSucc):
        return TSucc(py_ren(term.n, ren_fn))
    if isinstance(term, TNatRec):
        return TNatRec(term.res_ty, py_ren(term.base, ren_fn), py_ren(term.step, ren_fn), py_ren(term.count, ren_fn))
    if isinstance(term, (TFalse, TTrue)):
        return term
    if isinstance(term, TIf):
        return TIf(term.res_ty, py_ren(term.cond, ren_fn), py_ren(term.thn, ren_fn), py_ren(term.els, ren_fn))
    if isinstance(term, TPair):
        return TPair(py_ren(term.left, ren_fn), py_ren(term.right, ren_fn))
    if isinstance(term, TFst):
        return TFst(py_ren(term.pair, ren_fn))
    if isinstance(term, TSnd):
        return TSnd(py_ren(term.pair, ren_fn))
    raise TypeError(term)


def py_sub(term: Term, sub_fn) -> Term:
    if isinstance(term, TVar):
        return sub_fn(term.index)
    if isinstance(term, TLam):
        def lifted(i: int) -> Term:
            if i == 0:
                return TVar(0)
            return py_ren(sub_fn(i - 1), lambda j: j + 1)
        return TLam(term.dom, py_sub(term.body, lifted))
    if isinstance(term, TApp):
        return TApp(py_sub(term.fn, sub_fn), py_sub(term.arg, sub_fn))
    if isinstance(term, TZero):
        return term
    if isinstance(term, TSucc):
        return TSucc(py_sub(term.n, sub_fn))
    if isinstance(term, TNatRec):
        return TNatRec(term.res_ty, py_sub(term.base, sub_fn), py_sub(term.step, sub_fn), py_sub(term.count, sub_fn))
    if isinstance(term, (TFalse, TTrue)):
        return term
    if isinstance(term, TIf):
        return TIf(term.res_ty, py_sub(term.cond, sub_fn), py_sub(term.thn, sub_fn), py_sub(term.els, sub_fn))
    if isinstance(term, TPair):
        return TPair(py_sub(term.left, sub_fn), py_sub(term.right, sub_fn))
    if isinstance(term, TFst):
        return TFst(py_sub(term.pair, sub_fn))
    if isinstance(term, TSnd):
        return TSnd(py_sub(term.pair, sub_fn))
    raise TypeError(term)


def py_sub1(body: Term, arg: Term) -> Term:
    return py_sub(body, lambda i: arg if i == 0 else TVar(i - 1))


def py_eval(term: Term, env: tuple[Any, ...] = ()) -> Any:
    if isinstance(term, TVar):
        return env[term.index]
    if isinstance(term, TLam):
        return lambda x: py_eval(term.body, (x,) + env)
    if isinstance(term, TApp):
        return py_eval(term.fn, env)(py_eval(term.arg, env))
    if isinstance(term, TZero):
        return 0
    if isinstance(term, TSucc):
        return py_eval(term.n, env) + 1
    if isinstance(term, TNatRec):
        acc = py_eval(term.base, env)
        step = py_eval(term.step, env)
        n = py_eval(term.count, env)
        for k in range(n):
            acc = step(k)(acc)
        return acc
    if isinstance(term, TFalse):
        return False
    if isinstance(term, TTrue):
        return True
    if isinstance(term, TIf):
        return py_eval(term.thn, env) if py_eval(term.cond, env) else py_eval(term.els, env)
    if isinstance(term, TPair):
        return (py_eval(term.left, env), py_eval(term.right, env))
    if isinstance(term, TFst):
        return py_eval(term.pair, env)[0]
    if isinstance(term, TSnd):
        return py_eval(term.pair, env)[1]
    raise TypeError(term)


# Independent Python versions of the example library programs
PY_ADD = TLam(NAT, TLam(NAT, TNatRec(NAT, TVar(0), TLam(NAT, TLam(NAT, TSucc(TVar(0)))), TVar(1))))
PY_MUL = TLam(NAT, TLam(NAT, TNatRec(NAT, TZero(), TLam(NAT, TLam(NAT, TApp(TApp(PY_ADD, TVar(2)), TVar(0)))), TVar(1))))
PY_ISZERO = TLam(NAT, TNatRec(BOOL, TTrue(), TLam(NAT, TLam(BOOL, TFalse())), TVar(0)))


def py_compose(a: Ty, b: Ty, c: Ty) -> Term:
    return TLam(TArr(a, b), TLam(TArr(c, a), TLam(c, TApp(TVar(2), TApp(TVar(1), TVar(0))))))


def py_twice(a: Ty) -> Term:
    return TLam(TArr(a, a), TLam(a, TApp(TVar(1), TApp(TVar(1), TVar(0)))))


PY_FIB = TLam(
    NAT,
    TFst(
        TNatRec(
            TProd(NAT, NAT),
            TPair(TZero(), TSucc(TZero())),
            TLam(NAT, TLam(TProd(NAT, NAT), TPair(TSnd(TVar(0)), TApp(TApp(PY_ADD, TFst(TVar(0))), TSnd(TVar(0)))))),
            TVar(0),
        )
    ),
)

PY_ACK = TLam(
    NAT,
    TNatRec(
        TArr(NAT, NAT),
        TLam(NAT, TSucc(TVar(0))),
        TLam(
            NAT,
            TLam(
                TArr(NAT, NAT),
                TLam(
                    NAT,
                    TNatRec(
                        NAT,
                        TApp(TVar(1), TSucc(TZero())),
                        TLam(NAT, TLam(NAT, TApp(TVar(3), TVar(0)))),
                        TVar(0),
                    ),
                ),
            ),
        ),
        TVar(0),
    ),
)

PY_BRANCH_FN = TLam(
    BOOL,
    TIf(
        TArr(NAT, NAT),
        TVar(0),
        TLam(NAT, TApp(TApp(PY_ADD, TVar(0)), TVar(0))),
        TLam(NAT, TSucc(TVar(0))),
    ),
)


# ============================================================================
# Relay Surface Emitters & Value Parsers
# ============================================================================

def emit_nat(n: int) -> str:
    s = "zero"
    for _ in range(n):
        s = f"(succ {s})"
    return s


def emit_ty(ty: Ty) -> str:
    if isinstance(ty, TNat):
        return "tNat"
    if isinstance(ty, TBool):
        return "tBool"
    if isinstance(ty, TProd):
        return f"(tProd {emit_ty(ty.left)} {emit_ty(ty.right)})"
    if isinstance(ty, TArr):
        return f"(tArr {emit_ty(ty.dom)} {emit_ty(ty.cod)})"
    raise TypeError(ty)


def emit_ctx(ctx: tuple[Ty, ...]) -> str:
    s = "(nil Ty)"
    for ty in reversed(ctx):
        s = f"(cons Ty {emit_ty(ty)} {s})"
    return s


def emit_var(ctx: tuple[Ty, ...], idx: int) -> str:
    if idx == 0:
        return f"(vz {emit_ctx(ctx[1:])} {emit_ty(ctx[0])})"
    return f"(vs {emit_ctx(ctx[1:])} {emit_ty(ctx[idx])} {emit_ty(ctx[0])} {emit_var(ctx[1:], idx - 1)})"


def emit_term(ctx: tuple[Ty, ...], term: Term) -> tuple[str, Ty]:
    g = emit_ctx(ctx)
    if isinstance(term, TVar):
        ty = ctx[term.index]
        return f"(tvar {g} {emit_ty(ty)} {emit_var(ctx, term.index)})", ty
    if isinstance(term, TLam):
        body_s, cod = emit_term((term.dom,) + ctx, term.body)
        return f"(tlam {g} {emit_ty(term.dom)} {emit_ty(cod)} {body_s})", TArr(term.dom, cod)
    if isinstance(term, TApp):
        fn_s, ft = emit_term(ctx, term.fn)
        check(isinstance(ft, TArr), f"emit_term non-arrow: {ft}")
        arg_s, at = emit_term(ctx, term.arg)
        check(at == ft.dom, f"emit_term arg mismatch: {at} != {ft.dom}")
        return f"(tapp {g} {emit_ty(ft.dom)} {emit_ty(ft.cod)} {fn_s} {arg_s})", ft.cod
    if isinstance(term, TZero):
        return f"(tzero {g})", NAT
    if isinstance(term, TSucc):
        ns, nt = emit_term(ctx, term.n)
        check(nt == NAT, f"emit_term succ mismatch: {nt}")
        return f"(tsucc {g} {ns})", NAT
    if isinstance(term, TNatRec):
        zs, zt = emit_term(ctx, term.base)
        ss, st = emit_term(ctx, term.step)
        ns, nt = emit_term(ctx, term.count)
        check(zt == term.res_ty and st == TArr(NAT, TArr(term.res_ty, term.res_ty)) and nt == NAT,
              "emit_term natrec mismatch")
        return f"(tnatrec {g} {emit_ty(term.res_ty)} {zs} {ss} {ns})", term.res_ty
    if isinstance(term, TFalse):
        return f"(tfalse {g})", BOOL
    if isinstance(term, TTrue):
        return f"(ttrue {g})", BOOL
    if isinstance(term, TIf):
        cs, ct = emit_term(ctx, term.cond)
        ts, tt = emit_term(ctx, term.thn)
        es, et = emit_term(ctx, term.els)
        check(ct == BOOL and tt == term.res_ty and et == term.res_ty, "emit_term if mismatch")
        return f"(tif {g} {emit_ty(term.res_ty)} {cs} {ts} {es})", term.res_ty
    if isinstance(term, TPair):
        ls, lt = emit_term(ctx, term.left)
        rs, rt = emit_term(ctx, term.right)
        return f"(tpair {g} {emit_ty(lt)} {emit_ty(rt)} {ls} {rs})", TProd(lt, rt)
    if isinstance(term, TFst):
        ps, pt = emit_term(ctx, term.pair)
        check(isinstance(pt, TProd), f"emit_term fst mismatch: {pt}")
        return f"(tfst {g} {emit_ty(pt.left)} {emit_ty(pt.right)} {ps})", pt.left
    if isinstance(term, TSnd):
        ps, pt = emit_term(ctx, term.pair)
        check(isinstance(pt, TProd), f"emit_term snd mismatch: {pt}")
        return f"(tsnd {g} {emit_ty(pt.left)} {emit_ty(pt.right)} {ps})", pt.right
    raise TypeError(term)


def parse_peano(node: Any) -> int:
    n = 0
    while isinstance(node, tuple) and len(node) == 2 and node[0] == S("succ"):
        n += 1
        node = node[1]
    check(node == S("zero"), f"expected Peano Nat, got {node!r}")
    return n


def expected_val_ty(ty: Ty) -> Any:
    if isinstance(ty, TNat):
        return S("Nat")
    if isinstance(ty, TBool):
        return S("Bit")
    if isinstance(ty, TProd):
        return (S("Sigma"), expected_val_ty(ty.left), expected_val_ty(ty.right))
    if isinstance(ty, TArr):
        return (S("Pi"), expected_val_ty(ty.dom), expected_val_ty(ty.cod))
    raise TypeError(ty)


def check_valeq_witness(ty: Ty, pf_ty: Any, witness: Any, want: Any, label: str) -> None:
    if isinstance(ty, TNat):
        check(isinstance(pf_ty, tuple) and len(pf_ty) == 4 and pf_ty[0] == S("Id") and pf_ty[1] == S("Nat"),
              f"{label}: expected Id Nat type, got {pf_ty}")
        check(parse_peano(pf_ty[2]) == want and parse_peano(pf_ty[3]) == want,
              f"{label}: Id Nat endpoints mismatch: {pf_ty}")
        check(isinstance(witness, tuple) and len(witness) == 2 and witness[0] == S("Refl")
              and parse_peano(witness[1]) == want,
              f"{label}: expected Refl {want}, got {witness}")
        return
    if isinstance(ty, TBool):
        want_bit = S("bt") if want else S("bf")
        check(isinstance(pf_ty, tuple) and len(pf_ty) == 4 and pf_ty[0] == S("Id") and pf_ty[1] == S("Bit")
              and pf_ty[2] == want_bit and pf_ty[3] == want_bit,
              f"{label}: expected Id Bit {want_bit} {want_bit}, got {pf_ty}")
        check(witness == (S("Refl"), want_bit), f"{label}: expected Refl {want_bit}, got {witness}")
        return
    if isinstance(ty, TProd):
        check(isinstance(pf_ty, tuple) and len(pf_ty) == 3 and pf_ty[0] == S("Sigma"),
              f"{label}: expected Sigma witness type, got {pf_ty}")
        check(isinstance(witness, tuple) and len(witness) == 3 and witness[0] == S("Pair"),
              f"{label}: expected Pair witness, got {witness}")
        check_valeq_witness(ty.left, pf_ty[1], witness[1], want[0], f"{label}.fst")
        check_valeq_witness(ty.right, pf_ty[2], witness[2], want[1], f"{label}.snd")
        return
    raise TypeError(f"cannot inspect non-observable ValEq witness at {ty}")


def parse_val(ty: Ty, node: Any) -> Any:
    if isinstance(ty, TNat):
        return parse_peano(node)
    if isinstance(ty, TBool):
        check(node in (S("bf"), S("bt")), f"expected Bit (bf/bt), got {node!r}")
        return node == S("bt")
    if isinstance(ty, TProd):
        check(isinstance(node, tuple) and len(node) == 3 and node[0] == S("Pair"),
              f"expected Pair, got {node!r}")
        return (parse_val(ty.left, node[1]), parse_val(ty.right, node[2]))
    raise TypeError(f"cannot read back non-observable value of type {ty}")


def parse_row(line: str) -> Any:
    check(line.startswith("[") and line.endswith("]"), f"unexpected output row: {line[:200]}")
    vals = parse_sexprs(line[1:-1])
    check(len(vals) == 1, f"expected single value in row, got {len(vals)}: {line[:200]}")
    return vals[0]


def defs_prefix() -> str:
    text = EXAMPLE.read_text()
    marker = "; === DEMO ==="
    check(marker in text, f"missing {marker!r} marker in {EXAMPLE.name}")
    return text.split(marker, 1)[0]


def run_relay_file(binary: Path, path: Path, *, cwd: Path = ROOT, timeout: int = 120) -> tuple[list[str], float]:
    t0 = time.monotonic()
    res = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(path)],
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    dt = time.monotonic() - t0
    check(
        res.returncode == 0 and not res.stderr,
        f"{path.name} (cwd={cwd}): rc={res.returncode} stderr={res.stderr[:400]} stdout={res.stdout[:400]}",
    )
    return res.stdout.splitlines(), dt


def run_relay_src(binary: Path, source: str, *, label: str, cwd: Path = ROOT, timeout: int = 120) -> tuple[list[str], float]:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / f"{label}.metta"
        prog.write_text(source)
        return run_relay_file(binary, prog, cwd=cwd, timeout=timeout)


# ============================================================================
# Suite 1: Standalone Example (In-Root & Out-of-Root) Cross-Checked with Oracle
# ============================================================================

def verify_standalone(binary: Path) -> float:
    # Compute every expected value independently via Python oracle.
    add_3_4 = py_eval(TApp(TApp(PY_ADD, py_num(3)), py_num(4)))
    mul_3_4 = py_eval(TApp(TApp(PY_MUL, py_num(3)), py_num(4)))
    iz0 = py_eval(TApp(PY_ISZERO, py_num(0)))
    iz2 = py_eval(TApp(PY_ISZERO, py_num(2)))
    comp = py_eval(
        TApp(
            TApp(
                TApp(py_compose(NAT, NAT, NAT), TApp(PY_ADD, py_num(2))),
                TApp(PY_MUL, py_num(3)),
            ),
            py_num(4),
        )
    )
    twice2 = py_eval(
        TApp(
            TApp(
                TApp(py_twice(TArr(NAT, NAT)), py_twice(NAT)),
                TLam(NAT, TSucc(TVar(0))),
            ),
            py_num(1),
        )
    )
    fib5 = py_eval(TApp(PY_FIB, py_num(5)))
    ack31 = py_eval(TApp(TApp(PY_ACK, py_num(3)), py_num(1)))
    br_t = py_eval(TApp(TApp(PY_BRANCH_FN, TTrue()), py_num(3)))
    br_f = py_eval(TApp(TApp(PY_BRANCH_FN, TFalse()), py_num(3)))

    capture_body = TLam(NAT, TApp(TApp(PY_ADD, TVar(1)), TVar(0)))
    capture_arg = TSucc(TVar(0))
    beta_lhs = py_eval(py_sub1(capture_body, capture_arg), (2,))(4)
    beta_rhs = py_eval(TApp(TLam(NAT, capture_body), capture_arg), (2,))(4)
    check(beta_lhs == beta_rhs == 7, f"oracle capture beta mismatch: {beta_lhs} vs {beta_rhs}")

    shifted_v3 = py_eval(TApp(TApp(PY_ADD, py_num(3)), py_num(2)))

    expected = [
        f"[(Programs (Add {add_3_4}) (Mul {mul_3_4}) "
        f"(IsZero {'bt' if iz0 else 'bf'} {'bt' if iz2 else 'bf'}) "
        f"(Compose {comp}) (TwiceOrder3 {twice2}) (Fib5 {fib5} {fib5}) "
        f"(Ack31 {ack31}) (BranchFn {br_t} {br_f}))]",
        f"[(Metatheory (NumWitness 3 3 3) (BetaWitness {beta_lhs} {beta_rhs} {beta_lhs}) "
        "(Normal (Pi (Sigma Nat Unit) Nat) (Lam (Sigma Nat Unit) (succ (succ (Fst (idx 0)))))))]",
        "[(Neighbours (Open OpenObligation OpenQuery) "
        "(IllTyped (Rejected type-mismatch) (Rejected type-mismatch) (Rejected type-mismatch) "
        "(Rejected type-mismatch) (Rejected type-mismatch) (Rejected type-mismatch) (Rejected endpoints)))]",
        "[(Revision (V1 Replayed ChangedAnswer) "
        "(V2 ChangedSignature Equal Equal (SourceRefused ChangedAnswer) OpenRecord) "
        f"(V3 Equal (Rejected not-convertible) (NormalNat {shifted_v3})) "
        "(V4 (Unadmitted type-mismatch)) "
        "(Uses (Uses (Val Env lookup natrec-val eval tN2N tN2N2N tPairNN tm-num tm-v0 tm-v1 tm-add tm-fib tm-fib-5)) "
        "(Uses (Val Env lookup natrec-val eval tN2N tN2N2N tm-num tm-v0 tm-v1 tm-add tm-offset tm-shifted))))]",
    ]

    lines_in, dt = run_relay_file(binary, EXAMPLE, cwd=ROOT)
    check(lines_in == expected, f"in-root mismatch:\ngot:  {lines_in}\nwant: {expected}")

    with tempfile.TemporaryDirectory() as td:
        lines_out, _ = run_relay_file(binary, EXAMPLE, cwd=Path(td))
        check(lines_out == expected, f"out-of-root mismatch:\ngot:  {lines_out}\nwant: {expected}")

    return dt


# ============================================================================
# Suite 2: Exhaustive Differential Matrix on Library Programs (Normal + Direct)
# ============================================================================

def verify_library_matrix(binary: Path) -> float:
    prelude = defs_prefix()
    queries: list[tuple[str, Ty, Any, str]] = []

    for m in range(5):
        for n in range(5):
            tm = f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(m)})) (Ref tm-num (nil Ty) {emit_nat(n)}))"
            queries.append((f"add({m},{n})", NAT, py_eval(TApp(TApp(PY_ADD, py_num(m)), py_num(n))), tm))

    for m in range(5):
        for n in range(5):
            tm = f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-mul (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(m)})) (Ref tm-num (nil Ty) {emit_nat(n)}))"
            queries.append((f"mul({m},{n})", NAT, py_eval(TApp(TApp(PY_MUL, py_num(m)), py_num(n))), tm))

    for n in range(5):
        tm = f"(tapp (nil Ty) tNat tBool (Ref tm-iszero (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(n)}))"
        queries.append((f"iszero({n})", BOOL, py_eval(TApp(PY_ISZERO, py_num(n))), tm))

    for n in range(8):
        tm = f"(tapp (nil Ty) tNat tNat (Ref tm-fib (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(n)}))"
        queries.append((f"fib({n})", NAT, py_eval(TApp(PY_FIB, py_num(n))), tm))

    ack_cases = [(0, n) for n in range(4)] + [(1, n) for n in range(4)] + [(2, n) for n in range(4)] + [(3, 0), (3, 1)]
    for m, n in ack_cases:
        tm = f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-ack (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(m)})) (Ref tm-num (nil Ty) {emit_nat(n)}))"
        queries.append((f"ack({m},{n})", NAT, py_eval(TApp(TApp(PY_ACK, py_num(m)), py_num(n))), tm))

    for b in (False, True):
        bt = "(ttrue (nil Ty))" if b else "(tfalse (nil Ty))"
        for n in range(5):
            tm = f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) tBool (Ref tN2N) (Ref tm-branch-fn (nil Ty)) {bt}) (Ref tm-num (nil Ty) {emit_nat(n)}))"
            queries.append((f"branch-fn({b},{n})", NAT, py_eval(TApp(TApp(PY_BRANCH_FN, TTrue() if b else TFalse()), py_num(n))), tm))

    # Direct (Ref tm-twice ...) across Bool, Prod, Nat, and order-3 (Nat -> Nat).
    not_tm = TLam(BOOL, TIf(BOOL, TVar(0), TFalse(), TTrue()))
    swap_tm = TLam(TProd(NAT, NAT), TPair(TSnd(TVar(0)), TFst(TVar(0))))
    inc_tm = TLam(NAT, TSucc(TVar(0)))
    not_s, _ = emit_term((), not_tm)
    swap_s, _ = emit_term((), swap_tm)
    inc_s, _ = emit_term((), inc_tm)
    for b in (False, True):
        bt_s = "(ttrue (nil Ty))" if b else "(tfalse (nil Ty))"
        ast = TApp(TApp(py_twice(BOOL), not_tm), TTrue() if b else TFalse())
        check(py_typecheck((), ast) == BOOL, "twice-not type")
        tm = f"(tapp (nil Ty) tBool tBool (tapp (nil Ty) (tArr tBool tBool) (tArr tBool tBool) (Ref tm-twice (nil Ty) tBool) {not_s}) {bt_s})"
        queries.append((f"tm-twice-bool({b})", BOOL, py_eval(ast), tm))
    for a_v, b_v in ((2, 5), (0, 3)):
        swap_ast = TApp(TApp(py_twice(TProd(NAT, NAT)), swap_tm), TPair(py_num(a_v), py_num(b_v)))
        check(py_typecheck((), swap_ast) == TProd(NAT, NAT), "twice-swap type")
        tm = (
            f"(tapp (nil Ty) (Ref tPairNN) (Ref tPairNN) "
            f"(tapp (nil Ty) (tArr (Ref tPairNN) (Ref tPairNN)) (tArr (Ref tPairNN) (Ref tPairNN)) "
            f"(Ref tm-twice (nil Ty) (Ref tPairNN)) {swap_s}) "
            f"(tpair (nil Ty) tNat tNat (Ref tm-num (nil Ty) {emit_nat(a_v)}) (Ref tm-num (nil Ty) {emit_nat(b_v)})))"
        )
        queries.append((f"tm-twice-swap({a_v},{b_v})", TProd(NAT, NAT), py_eval(swap_ast), tm))
    for n in range(4):
        tw1_ast = TApp(TApp(py_twice(NAT), inc_tm), py_num(n))
        tw1_tm = f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) (Ref tN2N) (Ref tN2N) (Ref tm-twice (nil Ty) tNat) {inc_s}) (Ref tm-num (nil Ty) {emit_nat(n)}))"
        queries.append((f"tm-twice-nat({n})", NAT, py_eval(tw1_ast), tw1_tm))
        tw2_ast = TApp(TApp(TApp(py_twice(TArr(NAT, NAT)), py_twice(NAT)), inc_tm), py_num(n))
        tw2_tm = (
            f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) (Ref tN2N) (Ref tN2N) "
            f"(tapp (nil Ty) (tArr (Ref tN2N) (Ref tN2N)) (tArr (Ref tN2N) (Ref tN2N)) "
            f"(Ref tm-twice (nil Ty) (Ref tN2N)) (Ref tm-twice (nil Ty) tNat)) {inc_s}) "
            f"(Ref tm-num (nil Ty) {emit_nat(n)}))"
        )
        queries.append((f"tm-twice-order3({n})", NAT, py_eval(tw2_ast), tw2_tm))

    # Direct (Ref tm-compose ...) across homogeneous and heterogeneous A, B, C!
    # 1. C=Nat, A=Nat, B=Nat: (+2) o (*3)
    for n in range(4):
        c1_ast = TApp(TApp(TApp(py_compose(NAT, NAT, NAT), TApp(PY_ADD, py_num(2))), TApp(PY_MUL, py_num(3))), py_num(n))
        c1_tm = (
            f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) (Ref tN2N) (Ref tN2N) "
            f"(tapp (nil Ty) (Ref tN2N) (tArr (Ref tN2N) (Ref tN2N)) "
            f"(Ref tm-compose (nil Ty) tNat tNat tNat) "
            f"(tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(2)}))) "
            f"(tapp (nil Ty) tNat (Ref tN2N) (Ref tm-mul (nil Ty)) (Ref tm-num (nil Ty) {emit_nat(3)}))) "
            f"(Ref tm-num (nil Ty) {emit_nat(n)}))"
        )
        queries.append((f"tm-compose-nat({n})", NAT, py_eval(c1_ast), c1_tm))
    # 2. C=Nat, A=Bool, B=Nat (heterogeneous): (\b. if b then 4 else 1) o iszero
    b2n_ast = TLam(BOOL, TIf(NAT, TVar(0), py_num(4), py_num(1)))
    b2n_s, _ = emit_term((), b2n_ast)
    for n in (0, 1, 3):
        c2_ast = TApp(TApp(TApp(py_compose(BOOL, NAT, NAT), b2n_ast), PY_ISZERO), py_num(n))
        check(py_typecheck((), c2_ast) == NAT, "compose hetero 1 type")
        c2_tm = (
            f"(tapp (nil Ty) tNat tNat (tapp (nil Ty) (tArr tNat tBool) (Ref tN2N) "
            f"(tapp (nil Ty) (tArr tBool tNat) (tArr (tArr tNat tBool) (Ref tN2N)) "
            f"(Ref tm-compose (nil Ty) tBool tNat tNat) {b2n_s}) "
            f"(Ref tm-iszero (nil Ty))) (Ref tm-num (nil Ty) {emit_nat(n)}))"
        )
        queries.append((f"tm-compose-nat-bool-nat({n})", NAT, py_eval(c2_ast), c2_tm))
    # 3. C=Prod(Nat,Nat), A=Nat, B=Bool (3 distinct types!): iszero o fst
    fst_nn_ast = TLam(TProd(NAT, NAT), TFst(TVar(0)))
    fst_nn_s, _ = emit_term((), fst_nn_ast)
    for a_v, b_v in ((0, 5), (2, 0)):
        c3_ast = TApp(TApp(TApp(py_compose(NAT, BOOL, TProd(NAT, NAT)), PY_ISZERO), fst_nn_ast), TPair(py_num(a_v), py_num(b_v)))
        check(py_typecheck((), c3_ast) == BOOL, "compose hetero 2 type")
        c3_tm = (
            f"(tapp (nil Ty) (Ref tPairNN) tBool (tapp (nil Ty) (tArr (Ref tPairNN) tNat) (tArr (Ref tPairNN) tBool) "
            f"(tapp (nil Ty) (tArr tNat tBool) (tArr (tArr (Ref tPairNN) tNat) (tArr (Ref tPairNN) tBool)) "
            f"(Ref tm-compose (nil Ty) tNat tBool (Ref tPairNN)) (Ref tm-iszero (nil Ty))) {fst_nn_s}) "
            f"(tpair (nil Ty) tNat tNat (Ref tm-num (nil Ty) {emit_nat(a_v)}) (Ref tm-num (nil Ty) {emit_nat(b_v)})))"
        )
        queries.append((f"tm-compose-prod-nat-bool({a_v},{b_v})", BOOL, py_eval(c3_ast), c3_tm))

    lines_src = [prelude]
    for _, ty, _, tm in queries:
        ty_s = emit_ty(ty)
        lines_src.append(
            f"!(Pair (type:normal (Ref eval (nil Ty) {ty_s} {tm} ())) "
            f"(Ref eval (nil Ty) {ty_s} {tm} ()))"
        )

    out, dt = run_relay_src(binary, "\n".join(lines_src) + "\n", label="library_matrix")
    check(len(out) == len(queries), f"matrix line count: got {len(out)}, want {len(queries)}")

    for (name, ty, want, _), line in zip(queries, out, strict=True):
        row = parse_row(line)
        check(isinstance(row, tuple) and len(row) == 3 and row[0] == S("Pair"), f"{name}: bad row {row}")
        norm, direct = row[1], row[2]
        check(isinstance(norm, tuple) and len(norm) == 3 and norm[0] == S("Normal"), f"{name}: not Normal: {norm}")
        check(norm[1] == expected_val_ty(ty), f"{name}: normalized type {norm[1]} != {expected_val_ty(ty)}")
        got_norm = parse_val(ty, norm[2])
        got_direct = parse_val(ty, direct)
        check(got_norm == want, f"{name} normal mismatch: got {got_norm}, want {want}")
        check(got_direct == want, f"{name} direct mismatch: got {got_direct}, want {want}")

    return dt


# ============================================================================
# Suite 3: Generated Higher-Order Corpus, Open Envs, Syntactic sub1 & eval-beta
# ============================================================================

def verify_generated_corpus_and_beta(binary: Path) -> float:
    prelude = defs_prefix()

    # 3a. Closed higher-order programs covering all 12 constructors, pairs of functions,
    # functions returning pairs, nested binders, higher-order natrec, and conditionals.
    even_tm = TLam(
        NAT,
        TNatRec(
            BOOL,
            TTrue(),
            TLam(NAT, TLam(BOOL, TIf(BOOL, TVar(0), TFalse(), TTrue()))),
            TVar(0),
        ),
    )
    pred_tm = TLam(
        NAT,
        TNatRec(NAT, TZero(), TLam(NAT, TLam(NAT, TVar(1))), TVar(0)),
    )
    sub_tm = TLam(
        NAT,
        TLam(NAT, TNatRec(NAT, TVar(1), TLam(NAT, TLam(NAT, TApp(pred_tm, TVar(0)))), TVar(0))),
    )
    fn_pair = TPair(
        TLam(NAT, TSucc(TSucc(TVar(0)))),
        TLam(NAT, TApp(TApp(PY_MUL, TVar(0)), py_num(3))),
    )
    apply_both = TLam(
        TProd(TArr(NAT, NAT), TArr(NAT, NAT)),
        TLam(
            NAT,
            TPair(
                TApp(TFst(TVar(1)), TVar(0)),
                TApp(TSnd(TVar(1)), TVar(0)),
            ),
        ),
    )
    # Church-style 3-fold iterator constructed via System T lambdas
    iter3 = TLam(TArr(NAT, NAT), TLam(NAT, TApp(TVar(1), TApp(TVar(1), TApp(TVar(1), TVar(0))))))
    # Higher-order conditional selecting between two pairs of functions
    cond_fn_pair = TLam(
        BOOL,
        TIf(
            TProd(TArr(NAT, NAT), TArr(NAT, NAT)),
            TVar(0),
            fn_pair,
            TPair(TLam(NAT, TApp(pred_tm, TVar(0))), TLam(NAT, TApp(TApp(PY_ADD, TVar(0)), py_num(5)))),
        ),
    )
    # Function returning a pair of (value, even?(value))
    parity_pack = TLam(NAT, TPair(TVar(0), TApp(even_tm, TVar(0))))
    # Higher-order natrec accumulating a function f_k(x) = x + (0 + 1 + ... + k-1)
    tri_fn = TLam(
        NAT,
        TNatRec(
            TArr(NAT, NAT),
            TLam(NAT, TVar(0)),
            TLam(NAT, TLam(TArr(NAT, NAT), TLam(NAT, TApp(TApp(PY_ADD, TVar(2)), TApp(TVar(1), TVar(0)))))),
            TVar(0),
        ),
    )

    closed_cases: list[tuple[str, Term]] = [
        ("even(0)", TApp(even_tm, py_num(0))),
        ("even(1)", TApp(even_tm, py_num(1))),
        ("even(4)", TApp(even_tm, py_num(4))),
        ("even(5)", TApp(even_tm, py_num(5))),
        ("pred(0)", TApp(pred_tm, py_num(0))),
        ("pred(4)", TApp(pred_tm, py_num(4))),
        ("sub(7,3)", TApp(TApp(sub_tm, py_num(7)), py_num(3))),
        ("sub(2,5)", TApp(TApp(sub_tm, py_num(2)), py_num(5))),
        ("apply-both(4)", TApp(TApp(apply_both, fn_pair), py_num(4))),
        ("iter3(+2, 1)", TApp(TApp(iter3, TApp(PY_ADD, py_num(2))), py_num(1))),
        ("cond-fn-pair(T,3)", TApp(TApp(apply_both, TApp(cond_fn_pair, TTrue())), py_num(3))),
        ("cond-fn-pair(F,3)", TApp(TApp(apply_both, TApp(cond_fn_pair, TFalse())), py_num(3))),
        ("parity-pack(6)", TApp(parity_pack, py_num(6))),
        ("parity-pack(7)", TApp(parity_pack, py_num(7))),
        ("tri-fn(5)(2)", TApp(TApp(tri_fn, py_num(5)), py_num(2))),
        ("compose-pair", TApp(TApp(TApp(py_compose(TProd(NAT, BOOL), BOOL, NAT), TLam(TProd(NAT, BOOL), TSnd(TVar(0)))), parity_pack), py_num(4))),
        ("nested-let-pair", TApp(TLam(TProd(NAT, NAT), TApp(TApp(PY_ADD, TFst(TVar(0))), TApp(TApp(PY_MUL, TSnd(TVar(0))), py_num(2)))), TPair(py_num(3), py_num(5)))),
    ]

    # 3b. Open-context terms evaluated under non-empty typed host environments!
    open_env_cases: list[tuple[str, tuple[Ty, ...], Term, tuple[Any, ...], str]] = [
        (
            "open-env-1-nat",
            (NAT,),
            TApp(TApp(PY_ADD, TVar(0)), py_num(3)),
            (4,),
            f"(Pair {emit_nat(4)} ())",
        ),
        (
            "open-env-2-fn-nat",
            (NAT, TArr(NAT, NAT)),
            TApp(TVar(1), TSucc(TVar(0))),
            (3, lambda k: k + 2),
            f"(Pair {emit_nat(3)} (Pair (fn k Nat (succ (succ k))) ()))",
        ),
        (
            "open-env-3-bool-pair-fn",
            (BOOL, TProd(NAT, NAT), TArr(NAT, NAT)),
            TIf(NAT, TVar(0), TApp(TVar(2), TFst(TVar(1))), TApp(TVar(2), TSnd(TVar(1)))),
            (True, (2, 5), lambda k: k + 1),
            f"(Pair bt (Pair (Pair {emit_nat(2)} {emit_nat(5)}) (Pair (fn k Nat (succ k)) ())))",
        ),
        (
            "open-env-3-bool-false",
            (BOOL, TProd(NAT, NAT), TArr(NAT, NAT)),
            TIf(NAT, TVar(0), TApp(TVar(2), TFst(TVar(1))), TApp(TVar(2), TSnd(TVar(1)))),
            (False, (2, 5), lambda k: k + 1),
            f"(Pair bf (Pair (Pair {emit_nat(2)} {emit_nat(5)}) (Pair (fn k Nat (succ k)) ())))",
        ),
    ]

    # 3c. Capture-sensitive beta redexes checked both syntactically (sub1 == py_sub1)
    # and semantically via the kernel theorem eval-beta!
    beta_cases: list[tuple[str, tuple[Ty, ...], Ty, Ty, Term, Term, tuple[Any, ...], str, str]] = [
        (
            "beta-closed-k",
            (),
            NAT,
            NAT,
            TApp(TApp(PY_ADD, TVar(0)), TVar(0)),
            py_num(4),
            (),
            "()",
            "(Ref emptyEnvSelfRel)",
        ),
        (
            "beta-under-binder-capture",
            (NAT,),
            NAT,
            NAT,
            TApp(TLam(NAT, TApp(TApp(PY_ADD, TVar(1)), TVar(0))), py_num(3)),
            TSucc(TVar(0)),
            (2,),
            f"(Pair {emit_nat(2)} ())",
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(2)} (Refl {emit_nat(2)}))",
        ),
        (
            "beta-deep-2-binders",
            (NAT,),
            NAT,
            NAT,
            TApp(
                TApp(
                    TLam(NAT, TLam(NAT, TApp(TApp(PY_ADD, TVar(2)), TApp(TApp(PY_ADD, TVar(1)), TVar(0))))),
                    py_num(2),
                ),
                py_num(3),
            ),
            TApp(TApp(PY_ADD, TVar(0)), py_num(1)),
            (4,),
            f"(Pair {emit_nat(4)} ())",
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(4)} (Refl {emit_nat(4)}))",
        ),
        (
            "beta-under-if-and-pair",
            (BOOL, NAT),
            NAT,
            NAT,
            TIf(
                NAT,
                TVar(1),
                TFst(TPair(TApp(TApp(PY_ADD, TVar(0)), TVar(2)), py_num(0))),
                TSnd(TPair(py_num(0), TSucc(TVar(0)))),
            ),
            TSucc(TVar(1)),
            (True, 3),
            f"(Pair bt (Pair {emit_nat(3)} ()))",
            f"(Ref liftEnvSelfRel (cons Ty tNat (nil Ty)) tBool (Pair {emit_nat(3)} ()) "
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(3)} (Refl {emit_nat(3)})) "
            "bt (Refl bt))",
        ),
        (
            "beta-under-natrec",
            (NAT,),
            NAT,
            NAT,
            TNatRec(
                NAT,
                TVar(0),
                TLam(NAT, TLam(NAT, TApp(TApp(PY_ADD, TVar(2)), TVar(0)))),
                py_num(3),
            ),
            TSucc(TVar(0)),
            (2,),
            f"(Pair {emit_nat(2)} ())",
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(2)} (Refl {emit_nat(2)}))",
        ),
        (
            "beta-bool-result",
            (NAT,),
            BOOL,
            BOOL,
            TIf(BOOL, TVar(0), TApp(PY_ISZERO, TVar(1)), TTrue()),
            TApp(PY_ISZERO, TVar(0)),
            (0,),
            f"(Pair {emit_nat(0)} ())",
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(0)} (Refl {emit_nat(0)}))",
        ),
        (
            "beta-prod-valeq",
            (NAT,),
            NAT,
            TProd(NAT, BOOL),
            TPair(TApp(TApp(PY_ADD, TVar(0)), TVar(1)), TApp(PY_ISZERO, TVar(0))),
            TSucc(TVar(0)),
            (2,),
            f"(Pair {emit_nat(2)} ())",
            f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(2)} (Refl {emit_nat(2)}))",
        ),
    ]

    # 3d. Direct non-identity renaming tests (wkRen and context-swapping swap2Var)
    # checking BOTH syntactic equality (Ref ren == py_ren) AND kernel (Ref eval-ren)!
    swap_defs = r'''
(: Swap2VarRes (Definition (Pi G (List Ty) (Pi X Ty (Sort 0)))
  (fn G (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Sort 0)))
    (Cases
      (Case nil (fn X Unit))
      (Case cons (fn A (fn rest (fn ih (fn X
        (IndG List (Params Ty) (fn ys (List Ty) (Sort 0))
          (Cases
            (Case nil Unit)
            (Case cons (fn B (fn tail (fn ih2 (Var (cons Ty B (cons Ty A tail)) X))))))
          (Indices) rest)))))))
    (Indices) G))))

(: swap2Var (Definition
  (Pi A Ty (Pi B Ty (Pi G (List Ty) (Ref Ren (cons Ty A (cons Ty B G)) (cons Ty B (cons Ty A G))))))
  (fn A (fn B (fn G (fn X (fn v
    (IndG Var (Params)
      (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref Swap2VarRes ctx T))))
      (Cases
        (Case vz (fn ctx (fn T
          (IndG List (Params Ty)
            (fn ys (List Ty)
              (IndG List (Params Ty) (fn zs (List Ty) (Sort 0))
                (Cases (Case nil Unit) (Case cons (fn B0 (fn tail (fn ih2 (Var (cons Ty B0 (cons Ty T tail)) T))))))
                (Indices) ys))
            (Cases
              (Case nil ())
              (Case cons (fn B0 (fn tail (fn ih (vs (cons Ty T tail) T B0 (vz tail T)))))))
            (Indices) ctx))))
        (Case vs (fn ctx (fn T (fn A0 (fn tail (fn ih
          (IndG Var (Params)
            (fn c2 (List Ty) (fn T2 Ty (fn u2 (Var c2 T2)
              (IndG List (Params Ty) (fn zs (List Ty) (Sort 0))
                (Cases (Case nil Unit) (Case cons (fn B0 (fn r2 (fn ih2 (Var (cons Ty B0 (cons Ty A0 r2)) T2))))))
                (Indices) c2))))
            (Cases
              (Case vz (fn r2 (fn B0 (vz (cons Ty A0 r2) B0))))
              (Case vs (fn r2 (fn T2 (fn B0 (fn deeper (fn ih2 (vs (cons Ty A0 r2) T2 B0 (vs r2 T2 A0 deeper)))))))))
            (Indices ctx T) tail))))))))
      (Indices (cons Ty A (cons Ty B G)) X) v))))))))

(: Swap2RelMotive (Definition (Pi G (List Ty) (Pi X Ty (Pi v (Var G X) (Sort 0))))
  (fn G (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Pi v (Var xs X) (Sort 0))))
    (Cases
      (Case nil (fn X (fn v Unit)))
      (Case cons (fn A (fn rest (fn ih (fn X
        (IndG List (Params Ty) (fn ys (List Ty) (Pi v (Var (cons Ty A ys) X) (Sort 0)))
          (Cases
            (Case nil (fn v Unit))
            (Case cons (fn B (fn tail (fn ih2 (fn v
              (Pi xA (Ref Val A) (Pi xB (Ref Val B) (Pi env (Ref Env tail)
                (Pi hA (Ref ValEq A xA xA) (Pi hB (Ref ValEq B xB xB) (Pi hE (Ref EnvSelfRel tail env)
                  (Ref ValEq X
                    (Ref lookup (cons Ty B (cons Ty A tail)) X (Ref swap2Var A B tail X v) (Pair xB (Pair xA env)))
                    (Ref lookup (cons Ty A (cons Ty B tail)) X v (Pair xA (Pair xB env))))))))))))))))
          (Indices) rest)))))))
    (Indices) G))))

(: swap2EnvRel (Definition
  (Pi A Ty (Pi B Ty (Pi G (List Ty)
    (Pi xA (Ref Val A) (Pi xB (Ref Val B) (Pi env (Ref Env G)
      (Pi hA (Ref ValEq A xA xA) (Pi hB (Ref ValEq B xB xB) (Pi hE (Ref EnvSelfRel G env)
        (Ref EnvRenRel (cons Ty A (cons Ty B G)) (cons Ty B (cons Ty A G))
          (Ref swap2Var A B G) (Pair xB (Pair xA env)) (Pair xA (Pair xB env))))))))))))
  (fn A (fn B (fn G (fn xA (fn xB (fn env (fn hA (fn hB (fn hE (fn X (fn v
    (App (App (App (App (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref Swap2RelMotive ctx T u))))
        (Cases
          (Case vz (fn ctx (fn T
            (IndG List (Params Ty)
              (fn ys (List Ty) (Ref Swap2RelMotive (cons Ty T ys) T (vz ys T)))
              (Cases
                (Case nil ())
                (Case cons (fn B0 (fn tail (fn ih (fn a0 (fn b0 (fn e0 (fn ha0 (fn hb0 (fn he0 ha0)))))))))))
              (Indices) ctx))))
          (Case vs (fn ctx (fn T (fn A0 (fn tail (fn ih
            (IndG Var (Params)
              (fn c2 (List Ty) (fn T2 Ty (fn u2 (Var c2 T2) (Ref Swap2RelMotive (cons Ty A0 c2) T2 (vs c2 T2 A0 u2)))))
              (Cases
                (Case vz (fn r2 (fn B0 (fn a0 (fn b0 (fn e0 (fn ha0 (fn hb0 (fn he0 hb0)))))))))
                (Case vs (fn r2 (fn T2 (fn B0 (fn deeper (fn ih2 (fn a0 (fn b0 (fn e0 (fn ha0 (fn hb0 (fn he0 (App (App he0 T2) deeper))))))))))))))
              (Indices ctx T) tail))))))))
        (Indices (cons Ty A (cons Ty B G)) X) v)
      xA) xB) env) hA) hB) hE))))))))))))))
'''

    lines_src = [prelude, swap_defs]
    closed_meta: list[tuple[str, Ty, Any]] = []
    for name, ast in closed_cases:
        ty = py_typecheck((), ast)
        want = py_eval(ast, ())
        s, emitted_ty = emit_term((), ast)
        check(emitted_ty == ty, f"{name}: emitted type mismatch")
        closed_meta.append((name, ty, want))
        lines_src.append(f"!(type:normal (Ref eval (nil Ty) {emit_ty(ty)} {s} ()))")

    open_meta: list[tuple[str, Ty, Any]] = []
    for name, ctx, ast, py_env, relay_env in open_env_cases:
        ty = py_typecheck(ctx, ast)
        want = py_eval(ast, py_env)
        s, emitted_ty = emit_term(ctx, ast)
        check(emitted_ty == ty, f"{name}: emitted type mismatch")
        open_meta.append((name, ty, want))
        lines_src.append(f"!(type:normal (Ref eval {emit_ctx(ctx)} {emit_ty(ty)} {s} {relay_env}))")

    beta_meta: list[tuple[str, Ty, Any]] = []
    for name, ctx, a_ty, b_ty, body, arg, py_env, relay_env, self_rel in beta_cases:
        check(py_typecheck((a_ty,) + ctx, body) == b_ty, f"{name}: body type")
        check(py_typecheck(ctx, arg) == a_ty, f"{name}: arg type")
        sub_ast = py_sub1(body, arg)
        check(py_typecheck(ctx, sub_ast) == b_ty, f"{name}: sub1 type")
        v_sub = py_eval(sub_ast, py_env)
        v_redex = py_eval(TApp(TLam(a_ty, body), arg), py_env)
        check(v_sub == v_redex, f"{name}: python beta mismatch {v_sub} != {v_redex}")
        body_s, _ = emit_term((a_ty,) + ctx, body)
        arg_s, _ = emit_term(ctx, arg)
        sub_s, _ = emit_term(ctx, sub_ast)
        g_s, a_s, b_s = emit_ctx(ctx), emit_ty(a_ty), emit_ty(b_ty)
        beta_meta.append((name, b_ty, v_sub))
        lines_src.append(
            f"!(Pair (type:equal (Term {g_s} {b_s}) (Ref sub1 {g_s} {a_s} {b_s} {body_s} {arg_s}) {sub_s}) "
            f"(type:normal (Ref eval-beta {g_s} {a_s} {b_s} {body_s} {arg_s} {relay_env} {self_rel})))"
        )

    # Non-identity renaming cases: wkRen AND swap2Var (including under binders so liftRen fires!)
    ren_meta: list[tuple[str, Ty, Any]] = []
    # Case R1: wkRen from [tNat] to [tBool, tNat] on a term with a lambda binder and natrec
    wk_ast = TApp(TLam(NAT, TApp(TApp(PY_ADD, TVar(1)), TVar(0))), TSucc(TVar(0)))
    check(py_typecheck((NAT,), wk_ast) == NAT, "wk_ast type")
    wk_ren_ast = py_ren(wk_ast, lambda i: i + 1)
    check(py_typecheck((BOOL, NAT), wk_ren_ast) == NAT, "wk_ren_ast type")
    wk_val = py_eval(wk_ast, (3,))
    check(wk_val == py_eval(wk_ren_ast, (True, 3)), "python wkRen semantics")
    wk_s, _ = emit_term((NAT,), wk_ast)
    wk_ren_s, _ = emit_term((BOOL, NAT), wk_ren_ast)
    ren_meta.append(("ren-wkRen-under-lam", NAT, wk_val))
    lines_src.append(
        f"!(Pair (type:equal (Term {emit_ctx((BOOL, NAT))} tNat) "
        f"(Ref ren {emit_ctx((NAT,))} tNat {wk_s} {emit_ctx((BOOL, NAT))} (Ref wkRen {emit_ctx((NAT,))} tBool)) {wk_ren_s}) "
        f"(type:normal (Ref eval-ren {emit_ctx((NAT,))} tNat {wk_s} {emit_ctx((BOOL, NAT))} (Ref wkRen {emit_ctx((NAT,))} tBool) "
        f"(Pair bt (Pair {emit_nat(3)} ())) (Pair {emit_nat(3)} ()) "
        f"(Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) {emit_nat(3)} (Refl {emit_nat(3)})))))"
    )

    # Case R2: swap2Var from [tNat, tBool] to [tBool, tNat] under a lambda binder + if + pair!
    swap_ast = TApp(
        TLam(NAT, TIf(TProd(NAT, BOOL), TVar(2), TPair(TApp(TApp(PY_ADD, TVar(1)), TVar(0)), TVar(2)), TPair(TVar(0), TFalse()))),
        py_num(2),
    )
    check(py_typecheck((NAT, BOOL), swap_ast) == TProd(NAT, BOOL), "swap_ast type")
    swap_ren_ast = py_ren(swap_ast, lambda i: 1 if i == 0 else (0 if i == 1 else i))
    check(py_typecheck((BOOL, NAT), swap_ren_ast) == TProd(NAT, BOOL), "swap_ren_ast type")
    swap_val = py_eval(swap_ast, (4, True))
    check(swap_val == py_eval(swap_ren_ast, (True, 4)), "python swap2Var semantics")
    swap_s, _ = emit_term((NAT, BOOL), swap_ast)
    swap_ren_s, _ = emit_term((BOOL, NAT), swap_ren_ast)
    ren_meta.append(("ren-swap2Var-under-lam-prod", TProd(NAT, BOOL), swap_val))
    lines_src.append(
        f"!(Pair (type:equal (Term {emit_ctx((BOOL, NAT))} (tProd tNat tBool)) "
        f"(Ref ren {emit_ctx((NAT, BOOL))} (tProd tNat tBool) {swap_s} {emit_ctx((BOOL, NAT))} (Ref swap2Var tNat tBool (nil Ty))) {swap_ren_s}) "
        f"(type:normal (Ref eval-ren {emit_ctx((NAT, BOOL))} (tProd tNat tBool) {swap_s} {emit_ctx((BOOL, NAT))} (Ref swap2Var tNat tBool (nil Ty)) "
        f"(Pair bt (Pair {emit_nat(4)} ())) (Pair {emit_nat(4)} (Pair bt ())) "
        f"(Ref swap2EnvRel tNat tBool (nil Ty) {emit_nat(4)} bt () (Refl {emit_nat(4)}) (Refl bt) (Ref emptyEnvSelfRel)))))"
    )

    # Case N: eval-tm-num matrix over empty and non-empty contexts!
    num_meta: list[tuple[str, int]] = []
    for k in range(5):
        num_meta.append((f"eval-tm-num-empty({k})", k))
        lines_src.append(f"!(type:normal (Ref eval-tm-num (nil Ty) {emit_nat(k)} ()))")
    num_meta.append(("eval-tm-num-open-env(3)", 3))
    lines_src.append(f"!(type:normal (Ref eval-tm-num (cons Ty tBool (nil Ty)) {emit_nat(3)} (Pair bt ())))")

    out, dt = run_relay_src(binary, "\n".join(lines_src) + "\n", label="generated_corpus")
    total_expected = len(closed_meta) + len(open_meta) + len(beta_meta) + len(ren_meta) + len(num_meta)
    check(len(out) == total_expected, f"corpus line count: got {len(out)}, want {total_expected}")

    idx = 0
    for name, ty, want in closed_meta:
        norm = parse_row(out[idx])
        idx += 1
        check(isinstance(norm, tuple) and len(norm) == 3 and norm[0] == S("Normal"), f"{name}: {norm}")
        check(norm[1] == expected_val_ty(ty), f"{name}: normalized type {norm[1]} != {expected_val_ty(ty)}")
        got = parse_val(ty, norm[2])
        check(got == want, f"{name}: got {got}, want {want}")

    for name, ty, want in open_meta:
        norm = parse_row(out[idx])
        idx += 1
        check(isinstance(norm, tuple) and len(norm) == 3 and norm[0] == S("Normal"), f"{name}: {norm}")
        check(norm[1] == expected_val_ty(ty), f"{name}: normalized type {norm[1]} != {expected_val_ty(ty)}")
        got = parse_val(ty, norm[2])
        check(got == want, f"{name}: got {got}, want {want}")

    for name, ty, want in beta_meta:
        pair = parse_row(out[idx])
        idx += 1
        check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Pair"), f"{name}: {pair}")
        eq_res, pf_res = pair[1], pair[2]
        check(isinstance(eq_res, tuple) and eq_res[0] == S("Equal"), f"{name}: sub1 syntactic mismatch: {eq_res}")
        check(isinstance(pf_res, tuple) and len(pf_res) == 3 and pf_res[0] == S("Normal"), f"{name}: bad beta pf: {pf_res}")
        check_valeq_witness(ty, pf_res[1], pf_res[2], want, name)

    for name, ty, want in ren_meta:
        pair = parse_row(out[idx])
        idx += 1
        check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Pair"), f"{name}: {pair}")
        eq_res, pf_res = pair[1], pair[2]
        check(isinstance(eq_res, tuple) and eq_res[0] == S("Equal"), f"{name}: ren syntactic mismatch: {eq_res}")
        check(isinstance(pf_res, tuple) and len(pf_res) == 3 and pf_res[0] == S("Normal"), f"{name}: bad ren pf: {pf_res}")
        check_valeq_witness(ty, pf_res[1], pf_res[2], want, name)

    for name, want_k in num_meta:
        pf_res = parse_row(out[idx])
        idx += 1
        check(isinstance(pf_res, tuple) and len(pf_res) == 3 and pf_res[0] == S("Normal"), f"{name}: {pf_res}")
        check_valeq_witness(NAT, pf_res[1], pf_res[2], want_k, name)

    return dt


# ============================================================================
# Suite 4: Open Neighbours & Partial Evaluation
# ============================================================================

def verify_open_neighbours(binary: Path) -> float:
    prelude = defs_prefix()
    src = prelude + r'''
!(bind! &m1 (math:freeze))
!(bind! &m2 (module:install (math:document
   (quote ((Record (: tm-note (Definition (Term (nil Ty) tNat) (tzero (nil Ty))))))))))

; 1. Open holes under type:check, tlam, and sub1 produce exact Equations obligations.
!(type:check $h1 (Term (nil Ty) tNat))
!(type:check $h2 (Var (cons Ty tNat (nil Ty)) tNat))
!(type:check $h3 (Ref Env (cons Ty tNat (nil Ty))))
!(type:infer (tlam (nil Ty) tNat tNat $h_body))
!(type:normal (Ref sub1 (nil Ty) tNat tNat $h_sub (tzero (nil Ty))))

; 2. Bare open hole stays Residual unknown; eval holes propagate dependent obligations.
!(type:infer $h4)
!(type:normal (Ref eval (nil Ty) tNat $h5 ()))
!(type:normal (Ref eval (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) $h6))

; 3. math:review and math:carry refuse open queries and open records without collapsing.
!(math:review &m1 (quote (type:normal (Ref eval (nil Ty) tNat $h7 ()))))
!(math:review &m1 (quote (type:normal (Ref eval (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) $h8))))
!(math:review &m1 (quote (type:check (tzero (nil Ty)) (Term (nil Ty) $h9))))
!(math:carry &m1 &m2 (quote (Judged "sig" (type:normal $h10) (Normal Nat zero))))

; 4. Partial evaluation over symbolic Nat, Bit, and higher-order function inputs.
!(type:normal (fn n Nat
   (Ref eval (cons Ty tNat (nil Ty)) tNat
     (tapp (cons Ty tNat (nil Ty)) tNat tNat
       (tapp (cons Ty tNat (nil Ty)) tNat (Ref tN2N) (Ref tm-add (cons Ty tNat (nil Ty)))
         (Ref tm-num (cons Ty tNat (nil Ty)) (succ (succ zero))))
       (Ref tm-v0 (nil Ty) tNat))
     (Pair n ()))))
!(type:normal (fn f (Pi k Nat Nat)
   (Ref eval (cons Ty (Ref tN2N) (nil Ty)) tNat
     (tapp (cons Ty (Ref tN2N) (nil Ty)) tNat tNat
       (tapp (cons Ty (Ref tN2N) (nil Ty)) (Ref tN2N) (Ref tN2N)
         (Ref tm-twice (cons Ty (Ref tN2N) (nil Ty)) tNat)
         (Ref tm-v0 (nil Ty) (Ref tN2N)))
       (tzero (cons Ty (Ref tN2N) (nil Ty))))
     (Pair f ()))))

; 5. Direct evaluation on an unknown symbol stays unresolved under nat:read.
!(nat:read (Ref eval (nil Ty) tNat unknown-term ()))
'''
    out, dt = run_relay_src(binary, src, label="open_neighbours")
    check(len(out) == 15, f"open suite line count: {len(out)}")

    nil_ty = (S("lists::nil"), S("Ty"))
    cons_nat_nil = (S("lists::cons"), S("Ty"), S("tNat"), nil_ty)
    expected_obligations = [
        (0, "h1 Term", (S("Term"), nil_ty, S("tNat"))),
        (1, "h2 Var", (S("Var"), cons_nat_nil, S("tNat"))),
        (2, "h3 Env", (S("App"), (S("Ref"), S("Env")), cons_nat_nil)),
        (3, "h_body under tlam", (S("Term"), cons_nat_nil, S("tNat"))),
        (4, "h_sub in sub1", (S("Term"), cons_nat_nil, S("tNat"))),
        (6, "h5 eval term", (S("Term"), nil_ty, S("tNat"))),
        (7, "h6 eval env", (S("App"), (S("Ref"), S("Env")), cons_nat_nil)),
    ]
    for pos, label, want_ty in expected_obligations:
        r = parse_row(out[pos])
        check(
            isinstance(r, tuple) and len(r) == 3 and r[0] == S("Residual")
            and isinstance(r[1], tuple) and len(r[1]) == 2 and r[1][0] == S("Equations")
            and isinstance(r[1][1], tuple) and len(r[1][1]) == 3 and r[1][1][0] == S("Has")
            and r[1][1][2] == want_ty,
            f"open obligation {label}: got {r}, want Has _ {want_ty}",
        )

    # Bare type:infer $h4 has no expected type -> Residual unknown
    r5 = parse_row(out[5])
    check(
        isinstance(r5, tuple) and len(r5) == 3 and r5[0] == S("Residual") and r5[1] == S("unknown"),
        f"open infer expected Residual unknown: {r5}",
    )
    for i in range(8, 11):
        check(parse_row(out[i]) == S("OpenQuery"), f"open review {i}: {out[i]}")
    check(parse_row(out[11]) == S("OpenRecord"), f"open carry: {out[11]}")

    check(
        out[12] == "[(Normal (Pi Nat Nat) (Lam Nat (succ (succ (idx 0)))))]",
        f"PE Nat mismatch: {out[12]}",
    )
    check(
        out[13] == "[(Normal (Pi (Pi Nat Nat) Nat) (Lam (Pi Nat Nat) (App (idx 0) (App (idx 0) zero))))]",
        f"PE HO fn mismatch: {out[13]}",
    )
    check(parse_row(out[14]) == S("Unresolved"), f"direct unknown term should stay Unresolved: {out[14]}")
    return dt


# ============================================================================
# Suite 5: Ill-Typed Neighbours (Cross-Checked with Python Type Checker)
# ============================================================================

def verify_ill_typed_neighbours(binary: Path) -> float:
    prelude = defs_prefix()

    # First verify our independent Python type checker rejects corresponding ill-typed ASTs!
    py_ill_typed: list[tuple[str, tuple[Ty, ...], Term]] = [
        ("unbound-empty", (), TVar(0)),
        ("unbound-past-end", (NAT,), TVar(1)),
        ("app-non-fn", (), TApp(TZero(), TZero())),
        ("app-pair-as-fn", (), TApp(TPair(TZero(), TTrue()), TZero())),
        ("app-arg-mismatch", (), TApp(PY_ADD, TTrue())),
        ("succ-bool", (), TSucc(TTrue())),
        ("succ-pair", (), TSucc(TPair(TZero(), TZero()))),
        ("if-nat-cond", (), TIf(NAT, TZero(), TZero(), TZero())),
        ("if-branch-mismatch", (), TIf(NAT, TTrue(), TZero(), TTrue())),
        ("if-ho-mismatch", (), TIf(TArr(NAT, NAT), TTrue(), TLam(NAT, TVar(0)), TZero())),
        ("fst-nat", (), TFst(TZero())),
        ("snd-fn", (), TSnd(TLam(NAT, TVar(0)))),
        ("natrec-bad-count", (), TNatRec(NAT, TZero(), TLam(NAT, TLam(NAT, TVar(0))), TTrue())),
        ("natrec-bad-step", (), TNatRec(NAT, TZero(), TLam(NAT, TVar(0)), TZero())),
        ("natrec-bad-base", (), TNatRec(NAT, TTrue(), TLam(NAT, TLam(NAT, TVar(0))), TZero())),
    ]
    for label, ctx, ast in py_ill_typed:
        failed = False
        try:
            py_typecheck(ctx, ast)
        except PyTypeError:
            failed = True
        check(failed, f"Python oracle failed to reject ill-typed AST {label}")

    # Now verify Relay's native dependent kernel rejects every ill-typed neighbour!
    relay_ill_typed: list[tuple[str, str, str]] = [
        ("scope-empty-vz", "(type:check (vz (nil Ty) tNat) (Var (nil Ty) tNat))", "type-mismatch"),
        ("scope-past-end-vs", "(type:check (vs (nil Ty) tNat tBool (vz (nil Ty) tNat)) (Var (cons Ty tBool (nil Ty)) tNat))", "type-mismatch"),
        ("var-ty-mismatch-vz", "(type:check (vz (nil Ty) tBool) (Var (cons Ty tBool (nil Ty)) tNat))", "type-mismatch"),
        ("var-ty-mismatch-vs", "(type:check (vs (cons Ty tBool (nil Ty)) tBool tNat (vz (nil Ty) tBool)) (Var (cons Ty tNat (cons Ty tBool (nil Ty))) tNat))", "type-mismatch"),
        ("app-non-fn-zero", "(type:infer (tapp (nil Ty) tNat tNat (tzero (nil Ty)) (tzero (nil Ty))))", "type-mismatch"),
        ("app-non-fn-pair", "(type:infer (tapp (nil Ty) tNat tNat (tpair (nil Ty) tNat tBool (tzero (nil Ty)) (ttrue (nil Ty))) (tzero (nil Ty))))", "type-mismatch"),
        ("app-arg-mismatch", "(type:infer (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) (ttrue (nil Ty))))", "type-mismatch"),
        ("app-ho-arg-mismatch", "(type:infer (tapp (nil Ty) (Ref tN2N) (Ref tN2N) (Ref tm-twice (nil Ty) tNat) (tzero (nil Ty))))", "type-mismatch"),
        ("succ-bool", "(type:infer (tsucc (nil Ty) (ttrue (nil Ty))))", "type-mismatch"),
        ("succ-pair", "(type:infer (tsucc (nil Ty) (tpair (nil Ty) tNat tNat (tzero (nil Ty)) (tzero (nil Ty)))))", "type-mismatch"),
        ("if-nat-cond", "(type:infer (tif (nil Ty) tNat (tzero (nil Ty)) (tzero (nil Ty)) (tzero (nil Ty))))", "type-mismatch"),
        ("if-branch-mismatch", "(type:infer (tif (nil Ty) tNat (ttrue (nil Ty)) (tzero (nil Ty)) (ttrue (nil Ty))))", "type-mismatch"),
        ("if-ho-mismatch", "(type:infer (tif (nil Ty) (Ref tN2N) (ttrue (nil Ty)) (tlam (nil Ty) tNat tNat (Ref tm-v0 (nil Ty) tNat)) (tzero (nil Ty))))", "type-mismatch"),
        ("fst-nat", "(type:infer (tfst (nil Ty) tNat tNat (tzero (nil Ty))))", "type-mismatch"),
        ("snd-fn", "(type:infer (tsnd (nil Ty) tNat tNat (tlam (nil Ty) tNat tNat (Ref tm-v0 (nil Ty) tNat))))", "type-mismatch"),
        ("natrec-bad-count", "(type:infer (tnatrec (nil Ty) tNat (tzero (nil Ty)) (tlam (nil Ty) tNat (Ref tN2N) (tlam (cons Ty tNat (nil Ty)) tNat tNat (Ref tm-v0 (cons Ty tNat (nil Ty)) tNat))) (ttrue (nil Ty))))", "type-mismatch"),
        ("natrec-bad-step", "(type:infer (tnatrec (nil Ty) tNat (tzero (nil Ty)) (tlam (nil Ty) tNat tNat (Ref tm-v0 (nil Ty) tNat)) (tzero (nil Ty))))", "type-mismatch"),
        ("natrec-bad-base", "(type:infer (tnatrec (nil Ty) tNat (ttrue (nil Ty)) (tlam (nil Ty) tNat (Ref tN2N) (tlam (cons Ty tNat (nil Ty)) tNat tNat (Ref tm-v0 (cons Ty tNat (nil Ty)) tNat))) (tzero (nil Ty))))", "type-mismatch"),
        ("lam-wrong-return", "(type:check (tlam (nil Ty) tNat tBool (ttrue (cons Ty tNat (nil Ty)))) (Term (nil Ty) (Ref tN2N)))", "type-mismatch"),
        ("env-empty-for-nonempty", "(type:infer (Ref eval (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) ()))", "type-mismatch"),
        ("env-wrong-elem-ty", "(type:infer (Ref eval (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) (Pair bt ())))", "type-mismatch"),
        ("env-short-length", "(type:infer (Ref eval (cons Ty tNat (cons Ty tBool (nil Ty))) tNat (Ref tm-v0 (cons Ty tBool (nil Ty)) tNat) (Pair zero ())))", "type-mismatch"),
        ("forged-id-proof", "(type:check (Refl (succ zero)) (Id Nat (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()) (succ zero)))", "endpoints"),
        ("forged-valeq-bit", "(type:check (Refl bt) (Ref ValEq tBool bf bt))", "endpoints"),
        ("eval-term-ty-mismatch", "(type:infer (Ref eval (nil Ty) tNat (ttrue (nil Ty)) ()))", "type-mismatch"),
        ("ren-target-ctx-mismatch", "(type:infer (Ref ren (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) (nil Ty) (Ref idRen (nil Ty))))", "type-mismatch"),
        ("sub1-arg-ty-mismatch", "(type:infer (Ref sub1 (nil Ty) tNat tNat (Ref tm-v0 (nil Ty) tNat) (ttrue (nil Ty))))", "type-mismatch"),
        ("natrec-ho-motive-mismatch", "(type:infer (tnatrec (nil Ty) (Ref tN2N) (tzero (nil Ty)) (tlam (nil Ty) tNat (tArr (Ref tN2N) (Ref tN2N)) (tlam (cons Ty tNat (nil Ty)) (Ref tN2N) (Ref tN2N) (Ref tm-v0 (cons Ty tNat (nil Ty)) (Ref tN2N)))) (tzero (nil Ty))))", "type-mismatch"),
        ("empty-selfrel-nonempty-ctx", "(type:check (Ref emptyEnvSelfRel) (Ref EnvSelfRel (cons Ty tNat (nil Ty)) (Pair zero ())))", "type-mismatch"),
    ]

    src = prelude + "\n" + "\n".join(f"!{q}" for _, q, _ in relay_ill_typed) + "\n"
    out, dt = run_relay_src(binary, src, label="ill_typed_neighbours")
    check(len(out) == len(relay_ill_typed), f"ill-typed count: got {len(out)}, want {len(relay_ill_typed)}")

    for (label, _, want_reason), line in zip(relay_ill_typed, out, strict=True):
        val = parse_row(line)
        check(
            isinstance(val, tuple) and len(val) == 3 and val[0] == S("Rejected") and val[1] == S(want_reason),
            f"{label}: expected (Rejected {want_reason} ...), got {val}",
        )

    return dt


# ============================================================================
# Suite 6: Revise-and-Replay Controls & Live Mutation Controls
# ============================================================================

def verify_revise_replay_and_mutations(binary: Path) -> float:
    prelude = defs_prefix()
    src = prelude + r'''
!(bind! &doc (math:document ()))
!(bind! &v1 (math:freeze))

; Positive controls: unchanged replace-record on if-val, natrec-val, and eval
; all admit cleanly (isolating exact semantic causality for M1, M3, and M4).
!(bind! &v-same-if (module:install (replace-record &doc if-val
   (quote (Record (: if-val (Definition
     (Pi A Ty (Pi c Bit (Pi th (Ref Val A) (Pi el (Ref Val A) (Ref Val A)))))
     (fn A (fn c (fn th (fn el
       (IndG Bit (Params) (fn b Bit (Ref Val A))
         (Cases (Case bf el) (Case bt th))
         (Indices) c))))))))))))

!(bind! &v-same-natrec (module:install (replace-record &doc natrec-val
   (quote (Record (: natrec-val (Definition
     (Pi A Ty (Pi z (Ref Val A) (Pi s (Pi k Nat (Pi acc (Ref Val A) (Ref Val A))) (Pi n Nat (Ref Val A)))))
     (fn A (fn z (fn s (fn n
       (IndG Nat (Params) (fn k Nat (Ref Val A))
         (Cases (Case zero z) (Case succ (fn k (fn acc (App (App s k) acc)))))
         (Indices) n))))))))))))

!(bind! &v-same-eval (module:install (replace-record &doc eval
   (quote (Record (: eval (Definition
     (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi env (Ref Env G) (Ref Val A)))))
     (fn G (fn A (fn t
       (IndG Term (Params)
         (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T) (Pi env (Ref Env ctx) (Ref Val T)))))
         (Cases
           (Case tvar (fn ctx (fn T (fn v (fn env (Ref lookup ctx T v env))))))
           (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn env (fn arg (App ih (Pair arg env))))))))))
           (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn env (App (App ihf env) (App iha env)))))))))))
           (Case tzero (fn ctx (fn env zero)))
           (Case tsucc (fn ctx (fn n (fn ihn (fn env (succ (App ihn env)))))))
           (Case tnatrec (fn ctx (fn T (fn z (fn s (fn n (fn ihz (fn ihs (fn ihn (fn env (Ref natrec-val T (App ihz env) (App ihs env) (App ihn env))))))))))))
           (Case tfalse (fn ctx (fn env bf)))
           (Case ttrue (fn ctx (fn env bt)))
           (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn env (Ref if-val T (App ihc env) (App iht env) (App ihe env))))))))))))
           (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r (fn ihl (fn ihr (fn env (Pair (App ihl env) (App ihr env)))))))))))
           (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Fst (App ihp env)))))))))
           (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Snd (App ihp env))))))))))
         (Indices G A) t)))))))))))

; v2: harmless extension adding a derived term.
!(bind! &v2 (module:install (math:document
   (quote ((Record (: tm-quad (Definition (Term (nil Ty) tNat)
     (tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-mul (nil Ty))
       (Ref tm-num (nil Ty) (succ (succ zero))))
       (Ref tm-num (nil Ty) (succ (succ zero))))))))))))

; v3a: semantic revision of tm-offset from 1 to 4 (independent of fib/ack/branch).
!(bind! &v3a (module:install (replace-record &doc tm-offset
   (quote (Record (: tm-offset (Definition (Term (nil Ty) tNat)
     (Ref tm-num (nil Ty) (succ (succ (succ (succ zero))))))))))))

; Mutation M1: swap if-val branches -> caught at admission by if-val-eq!
!(bind! &m-swap-if (module:install (replace-record &doc if-val
   (quote (Record (: if-val (Definition
     (Pi A Ty (Pi c Bit (Pi th (Ref Val A) (Pi el (Ref Val A) (Ref Val A)))))
     (fn A (fn c (fn th (fn el
       (IndG Bit (Params) (fn b Bit (Ref Val A))
         (Cases (Case bf th) (Case bt el))
         (Indices) c))))))))))))

; Mutation M2: change tm-offset to ttrue (ill-typed at Term (nil Ty) tNat) -> caught!
!(bind! &m-bad-offset (module:install (replace-record &doc tm-offset
   (quote (Record (: tm-offset (Definition (Term (nil Ty) tNat) (ttrue (nil Ty)))))))))

; Mutation M3: break eval's tsucc case (drop succ) -> caught at admission by eval-ren / eval-tm-num!
!(bind! &m-bad-succ (module:install (replace-record &doc eval
   (quote (Record (: eval (Definition
     (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi env (Ref Env G) (Ref Val A)))))
     (fn G (fn A (fn t
       (IndG Term (Params)
         (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T) (Pi env (Ref Env ctx) (Ref Val T)))))
         (Cases
           (Case tvar (fn ctx (fn T (fn v (fn env (Ref lookup ctx T v env))))))
           (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn env (fn arg (App ih (Pair arg env))))))))))
           (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn env (App (App ihf env) (App iha env)))))))))))
           (Case tzero (fn ctx (fn env zero)))
           (Case tsucc (fn ctx (fn n (fn ihn (fn env (App ihn env))))))
           (Case tnatrec (fn ctx (fn T (fn z (fn s (fn n (fn ihz (fn ihs (fn ihn (fn env (Ref natrec-val T (App ihz env) (App ihs env) (App ihn env))))))))))))
           (Case tfalse (fn ctx (fn env bf)))
           (Case ttrue (fn ctx (fn env bt)))
           (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn env (Ref if-val T (App ihc env) (App iht env) (App ihe env))))))))))))
           (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r (fn ihl (fn ihr (fn env (Pair (App ihl env) (App ihr env)))))))))))
           (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Fst (App ihp env)))))))))
           (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Snd (App ihp env))))))))))
         (Indices G A) t)))))))))))

; Mutation M4: break natrec-val (ignore step, always return z) -> caught at admission by natrec-val-eq!
!(bind! &m-bad-natrec (module:install (replace-record &doc natrec-val
   (quote (Record (: natrec-val (Definition
     (Pi A Ty (Pi z (Ref Val A) (Pi s (Pi k Nat (Pi acc (Ref Val A) (Ref Val A))) (Pi n Nat (Ref Val A)))))
     (fn A (fn z (fn s (fn n
       (IndG Nat (Params) (fn k Nat (Ref Val A))
         (Cases (Case zero z) (Case succ (fn k (fn acc z))))
         (Indices) n))))))))))))

!(bind! &r-fib (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-fib-5) ())))))
!(bind! &r-shift (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-shifted) ())))))
!(bind! &r-branch (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat
   (tapp (nil Ty) tNat tNat (tapp (nil Ty) tBool (Ref tN2N) (Ref tm-branch-fn (nil Ty)) (ttrue (nil Ty)))
     (Ref tm-num (nil Ty) (succ (succ (succ zero))))) ())))))
!(bind! &r-check (math:review &v1 (quote (type:check (Ref tm-fib-5) (Term (nil Ty) tNat)))))

!(let* (((Judged $k1 $q1 $a1) &r-fib)
        ($bad-ans (Judged $k1 $q1 (Normal Nat zero)))
        ($bad-sig (Judged "0000" $q1 $a1))
        ($bad-q (Judged $k1 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-shifted) ()))) $a1))
        (($c2-fib $c2-shift $c2-br) (math:carry-all &v1 &v2 (&r-fib &r-shift &r-branch)))
        (($c3-fib $c3-shift $c3-br) (math:carry-all &v1 &v3a (&r-fib &r-shift &r-branch)))
        ($same-if-val (verdict-tag (math:review &v-same-if (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()))))))
        ($same-nr-val (verdict-tag (math:review &v-same-natrec (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()))))))
        ($same-ev-val (verdict-tag (math:review &v-same-eval (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()))))))
        ($v2-quad (verdict-tag (math:review &v2 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-quad) ()))))))
        ($v3a-shift (verdict-tag (math:review &v3a (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-shifted) ())))))))
   (ReviseReport
     (PositiveControls $same-if-val $same-nr-val $same-ev-val)
     (Tamper (math:recheck &v1 &r-fib)
             (math:recheck &v1 $bad-ans)
             (math:recheck &v1 $bad-sig)
             (math:recheck &v1 $bad-q))
     (CarryV2 (verdict-tag $c2-fib) (verdict-tag $c2-shift) (verdict-tag $c2-br)
              $v2-quad
              (math:carry &v1 &v2 $bad-ans)
              (math:carry &v1 &v2 &r-check))
     (CarryV3a (verdict-tag $c3-fib) (verdict-tag $c3-shift) (verdict-tag $c3-br) $v3a-shift)
     (Mutations &m-swap-if &m-bad-offset &m-bad-succ &m-bad-natrec)))
'''
    out, dt = run_relay_src(binary, src, label="revise_replay_mutations")
    check(len(out) == 1, f"revise suite expected 1 row, got {len(out)}: {out}")

    want_v3a_shift = py_eval(TApp(TApp(PY_ADD, py_num(3)), py_num(4)))
    want_v2_quad = py_eval(TApp(TApp(PY_MUL, py_num(2)), py_num(2)))
    expected = (
        "[(ReviseReport "
        "(PositiveControls (NormalNat 5) (NormalNat 5) (NormalNat 5)) "
        "(Tamper Replayed ChangedAnswer ChangedSignature ChangedAnswer) "
        f"(CarryV2 Equal Equal Equal (NormalNat {want_v2_quad}) (SourceRefused ChangedAnswer) NotANormalResult) "
        f"(CarryV3a Equal (Rejected not-convertible) Equal (NormalNat {want_v3a_shift})) "
        "(Mutations (Unadmitted type-mismatch) (Unadmitted type-mismatch) "
        "(Unadmitted type-mismatch) (Unadmitted type-mismatch)))]"
    )
    check(out[0] == expected, f"revise/mutation mismatch:\ngot:  {out[0]}\nwant: {expected}")
    return dt


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify Relay intrinsically typed System T evaluator.")
    parser.add_argument("--binary", default=str(ROOT / "cetta"), help="Path to cetta binary")
    args = parser.parse_args()
    binary = Path(args.binary).resolve()
    check(binary.is_file(), f"cetta binary not found: {binary}")

    t_stand = verify_standalone(binary)
    t_mat = verify_library_matrix(binary)
    t_gen = verify_generated_corpus_and_beta(binary)
    t_open = verify_open_neighbours(binary)
    t_ill = verify_ill_typed_neighbours(binary)
    t_rev = verify_revise_replay_and_mutations(binary)

    print(
        f"PASS: typed_evaluator ({PASSED} checks; "
        f"standalone={t_stand:.2f}s matrix={t_mat:.2f}s corpus={t_gen:.2f}s "
        f"open={t_open:.2f}s ill={t_ill:.2f}s revise={t_rev:.2f}s)"
    )


if __name__ == "__main__":
    main()
