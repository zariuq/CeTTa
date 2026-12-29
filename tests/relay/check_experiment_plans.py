#!/usr/bin/env python3
"""Verify the typed ExperimentPlans guest language against an independent oracle.

Compiles examples/relay/ExperimentPlans.module via guest:open and guest:book,
checks the exact single-rule policy diff (SenseBorder), verifies the standalone
example examples/relay/experiment_plans.metta, tests a finite matrix of typed,
ill-typed, aborting, branching, convergent, and shadowed plans against an
independent Python type-checker and evaluator, and exercises capture-avoiding
rewrites, alpha-equivalence, route survival, and boundary refusals.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from transport_support import ROOT, check


MODULE_PATH = ROOT / "examples/relay/ExperimentPlans.module"
EXAMPLE_PATH = ROOT / "examples/relay/experiment_plans.metta"


# ---------------------------------------------------------------------------
# Independent Python reference semantics (AST, type-checker, evaluator, step)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Ty:
    kind: str  # "TBit", "TCount", "TPair"
    left: Ty | None = None
    right: Ty | None = None


TBIT = Ty("TBit")
TCOUNT = Ty("TCount")


def tpair(a: Ty, b: Ty) -> Ty:
    return Ty("TPair", a, b)


@dataclass(frozen=True)
class Val:
    kind: str  # "Var", "Zero", "Succ", "Fail", "Pass", "Pair"
    args: tuple = ()


def vvar(name: str) -> Val:
    return Val("Var", (name,))


VZERO = Val("Zero")
VFAIL = Val("Fail")
VPASS = Val("Pass")


def vsucc(n: Val) -> Val:
    return Val("Succ", (n,))


def vnat(k: int) -> Val:
    v = VZERO
    for _ in range(k):
        v = vsucc(v)
    return v


def vpair(a: Val, b: Val) -> Val:
    return Val("Pair", (a, b))


@dataclass(frozen=True)
class Plan:
    kind: str  # "Return", "Abort", "Let", "Measure", "Seq", "Decide"
    args: tuple


def preturn(v: Val) -> Plan:
    return Plan("Return", (v,))


def pabort(t: Ty) -> Plan:
    return Plan("Abort", (t,))


def plet(v: Val, var: str, body: Plan) -> Plan:
    return Plan("Let", (v, var, body))


def pmeasure(d: Val, var: str, body: Plan) -> Plan:
    return Plan("Measure", (d, var, body))


def pseq(p: Plan, var: str, body: Plan) -> Plan:
    return Plan("Seq", (p, var, body))


def pdecide(c: Val, on_pass: Plan, on_fail: Plan) -> Plan:
    return Plan("Decide", (c, on_pass, on_fail))


def ty_to_metta(t: Ty) -> str:
    if t.kind == "TPair":
        check(t.left is not None and t.right is not None, "incomplete TPair")
        return f"(TPair {ty_to_metta(t.left)} {ty_to_metta(t.right)})"
    return t.kind


def val_to_metta(v: Val) -> str:
    if v.kind == "Var":
        return v.args[0]
    if v.kind == "Zero":
        return "zero"
    if v.kind == "Succ":
        return f"(succ {val_to_metta(v.args[0])})"
    if v.kind in ("Fail", "Pass"):
        return v.kind
    if v.kind == "Pair":
        return f"(Pair {val_to_metta(v.args[0])} {val_to_metta(v.args[1])})"
    raise AssertionError(f"unknown val kind: {v.kind}")


def plan_to_metta(p: Plan) -> str:
    if p.kind == "Return":
        return f"(Return {val_to_metta(p.args[0])})"
    if p.kind == "Abort":
        return f"(Abort {ty_to_metta(p.args[0])})"
    if p.kind == "Let":
        v, x, k = p.args
        return f"(Let {val_to_metta(v)} (fn {x} {plan_to_metta(k)}))"
    if p.kind == "Measure":
        d, r, k = p.args
        return f"(Measure {val_to_metta(d)} (fn {r} {plan_to_metta(k)}))"
    if p.kind == "Seq":
        q, x, k = p.args
        return f"(Seq {plan_to_metta(q)} (fn {x} {plan_to_metta(k)}))"
    if p.kind == "Decide":
        c, t, e = p.args
        return f"(Decide {val_to_metta(c)} {plan_to_metta(t)} {plan_to_metta(e)})"
    raise AssertionError(f"unknown plan kind: {p.kind}")


def py_type_ty(t: Ty) -> bool:
    if t.kind in ("TBit", "TCount"):
        return True
    if t.kind == "TPair" and t.left is not None and t.right is not None:
        return py_type_ty(t.left) and py_type_ty(t.right)
    return False


def py_type_val(v: Val, env: dict[str, Ty]) -> Ty | None:
    if v.kind == "Var":
        return env.get(v.args[0])
    if v.kind == "Zero":
        return TCOUNT
    if v.kind == "Succ":
        return TCOUNT if py_type_val(v.args[0], env) == TCOUNT else None
    if v.kind in ("Fail", "Pass"):
        return TBIT
    if v.kind == "Pair":
        ta = py_type_val(v.args[0], env)
        tb = py_type_val(v.args[1], env)
        return tpair(ta, tb) if (ta is not None and tb is not None) else None
    return None


def py_type_plan(p: Plan, env: dict[str, Ty]) -> Ty | None:
    if p.kind == "Return":
        return py_type_val(p.args[0], env)
    if p.kind == "Abort":
        t = p.args[0]
        return t if py_type_ty(t) else None
    if p.kind == "Let":
        v, x, k = p.args
        tv = py_type_val(v, env)
        if tv is None:
            return None
        return py_type_plan(k, {**env, x: tv})
    if p.kind == "Measure":
        d, r, k = p.args
        if py_type_val(d, env) != TCOUNT:
            return None
        return py_type_plan(k, {**env, r: TBIT})
    if p.kind == "Seq":
        q, x, k = p.args
        tq = py_type_plan(q, env)
        if tq is None:
            return None
        return py_type_plan(k, {**env, x: tq})
    if p.kind == "Decide":
        c, t, e = p.args
        if py_type_val(c, env) != TBIT:
            return None
        tt = py_type_plan(t, env)
        te = py_type_plan(e, env)
        return tt if (tt is not None and tt == te) else None
    return None


def py_eval_val(v: Val, env: dict[str, Val]) -> Val | None:
    if v.kind == "Var":
        return env.get(v.args[0])
    if v.kind in ("Zero", "Fail", "Pass"):
        return v
    if v.kind == "Succ":
        inner = py_eval_val(v.args[0], env)
        return vsucc(inner) if inner is not None else None
    if v.kind == "Pair":
        a = py_eval_val(v.args[0], env)
        b = py_eval_val(v.args[1], env)
        return vpair(a, b) if (a is not None and b is not None) else None
    return None


def py_sense(v: Val, policy: str) -> tuple[Val | None, bool]:
    if v == VZERO:
        return VFAIL, False
    if v == vsucc(VZERO):
        return (VFAIL if policy == "StrictLab" else VPASS), True
    if v.kind == "Succ" and v.args[0].kind == "Succ" and py_type_val(v.args[0].args[0], {}) == TCOUNT:
        return VPASS, False
    return None, False


def py_eval_plan(p: Plan, policy: str, env: dict[str, Val],
                 readings: list[tuple[Val, Val]] | None = None) -> tuple[Val | None, bool]:
    """Return (result_or_None, used_SenseBorder); optionally record all requests in order."""
    if p.kind == "Return":
        v = py_eval_val(p.args[0], env)
        if v is None or py_type_val(v, {}) is None:
            return None, False
        return v, False
    if p.kind == "Abort":
        return None, False
    if p.kind == "Let":
        v_expr, x, k = p.args
        v = py_eval_val(v_expr, env)
        if v is None or py_type_val(v, {}) is None:
            return None, False
        return py_eval_plan(k, policy, {**env, x: v}, readings)
    if p.kind == "Measure":
        d_expr, r, k = p.args
        d = py_eval_val(d_expr, env)
        if d is None:
            return None, False
        reply, hit1 = py_sense(d, policy)
        if reply is None:
            return None, False
        if readings is not None:
            readings.append((d, reply))
        out, hit2 = py_eval_plan(k, policy, {**env, r: reply}, readings)
        return out, (hit1 or hit2)
    if p.kind == "Seq":
        q, x, k = p.args
        a, hit1 = py_eval_plan(q, policy, env, readings)
        if a is None:
            return None, hit1
        out, hit2 = py_eval_plan(k, policy, {**env, x: a}, readings)
        return out, (hit1 or hit2)
    if p.kind == "Decide":
        c_expr, t, e = p.args
        c = py_eval_val(c_expr, env)
        if c == VPASS:
            return py_eval_plan(t, policy, env, readings)
        if c == VFAIL:
            return py_eval_plan(e, policy, env, readings)
        return None, False
    return None, False


def free_vars_val(v: Val) -> set[str]:
    if v.kind == "Var":
        return {v.args[0]}
    if v.kind == "Succ":
        return free_vars_val(v.args[0])
    if v.kind == "Pair":
        return free_vars_val(v.args[0]) | free_vars_val(v.args[1])
    return set()


def free_vars_plan(p: Plan) -> set[str]:
    if p.kind == "Return":
        return free_vars_val(p.args[0])
    if p.kind == "Abort":
        return set()
    if p.kind in ("Let", "Measure"):
        v, x, k = p.args
        return free_vars_val(v) | (free_vars_plan(k) - {x})
    if p.kind == "Seq":
        q, x, k = p.args
        return free_vars_plan(q) | (free_vars_plan(k) - {x})
    if p.kind == "Decide":
        c, t, e = p.args
        return free_vars_val(c) | free_vars_plan(t) | free_vars_plan(e)
    return set()


def subst_val(v: Val, name: str, repl: Val) -> Val:
    if v.kind == "Var":
        return repl if v.args[0] == name else v
    if v.kind == "Succ":
        return vsucc(subst_val(v.args[0], name, repl))
    if v.kind == "Pair":
        return vpair(subst_val(v.args[0], name, repl), subst_val(v.args[1], name, repl))
    return v


def fresh_name(base: str, avoid: set[str]) -> str:
    cand = base
    i = 0
    while cand in avoid:
        cand = f"{base}{i}"
        i += 1
    return cand


def subst_plan(p: Plan, name: str, repl: Val) -> Plan:
    """Capture-avoiding substitution of Val variable `name` -> `repl`."""
    rfv = free_vars_val(repl)
    if p.kind == "Return":
        return preturn(subst_val(p.args[0], name, repl))
    if p.kind == "Abort":
        return p
    if p.kind in ("Let", "Measure"):
        v, x, k = p.args
        v2 = subst_val(v, name, repl)
        if x == name:
            return Plan(p.kind, (v2, x, k))
        if x in rfv:
            x2 = fresh_name(x, rfv | free_vars_plan(k) | {name})
            k = subst_plan(k, x, vvar(x2))
            x = x2
        return Plan(p.kind, (v2, x, subst_plan(k, name, repl)))
    if p.kind == "Seq":
        q, x, k = p.args
        q2 = subst_plan(q, name, repl)
        if x == name:
            return pseq(q2, x, k)
        if x in rfv:
            x2 = fresh_name(x, rfv | free_vars_plan(k) | {name})
            k = subst_plan(k, x, vvar(x2))
            x = x2
        return pseq(q2, x, subst_plan(k, name, repl))
    if p.kind == "Decide":
        c, t, e = p.args
        return pdecide(subst_val(c, name, repl), subst_plan(t, name, repl), subst_plan(e, name, repl))
    return p


def py_all_steps_one(p: Plan) -> set[Plan]:
    """All single-step capture-avoiding ~> targets under the 6 congruence + 4 beta rules."""
    out: set[Plan] = set()
    if p.kind == "Let":
        v, x, k = p.args
        out.add(subst_plan(k, x, v))
        for k2 in py_all_steps_one(k):
            out.add(plet(v, x, k2))
    elif p.kind == "Measure":
        d, r, k = p.args
        for k2 in py_all_steps_one(k):
            out.add(pmeasure(d, r, k2))
    elif p.kind == "Seq":
        q, x, k = p.args
        if q.kind == "Return":
            out.add(subst_plan(k, x, q.args[0]))
        for q2 in py_all_steps_one(q):
            out.add(pseq(q2, x, k))
        for k2 in py_all_steps_one(k):
            out.add(pseq(q, x, k2))
    elif p.kind == "Decide":
        c, t, e = p.args
        if c == VPASS:
            out.add(t)
        if c == VFAIL:
            out.add(e)
        for t2 in py_all_steps_one(t):
            out.add(pdecide(c, t2, e))
        for e2 in py_all_steps_one(e):
            out.add(pdecide(c, t, e2))
    return out


def py_step_one(p: Plan) -> Plan | None:
    """Leftmost-outermost single capture-avoiding rewrite step."""
    if p.kind == "Let":
        v, x, k = p.args
        return subst_plan(k, x, v)
    if p.kind == "Seq":
        q, x, k = p.args
        if q.kind == "Return":
            return subst_plan(k, x, q.args[0])
        q2 = py_step_one(q)
        if q2 is not None:
            return pseq(q2, x, k)
        k2 = py_step_one(k)
        return pseq(q, x, k2) if k2 is not None else None
    if p.kind == "Measure":
        d, r, k = p.args
        k2 = py_step_one(k)
        return pmeasure(d, r, k2) if k2 is not None else None
    if p.kind == "Decide":
        c, t, e = p.args
        if c == VPASS:
            return t
        if c == VFAIL:
            return e
        t2 = py_step_one(t)
        if t2 is not None:
            return pdecide(c, t2, e)
        e2 = py_step_one(e)
        return pdecide(c, t, e2) if e2 is not None else None
    return None


def py_normalize_steps(p: Plan) -> Plan:
    cur = p
    for _ in range(32):
        nxt = py_step_one(cur)
        if nxt is None:
            return cur
        cur = nxt
    raise AssertionError("normalization did not terminate")


# ---------------------------------------------------------------------------
# Subprocess runner helper (always grants ExperimentPlans.module via --relay-text)
# ---------------------------------------------------------------------------

def run_with_module(binary: Path, source: str | Path) -> list[str]:
    if isinstance(source, Path):
        cmd = [str(binary), "--quiet", "--lang", "relay",
               "--relay-text", "source", str(MODULE_PATH), str(source)]
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
    else:
        with tempfile.TemporaryDirectory() as td:
            script = Path(td) / "probe.metta"
            script.write_text(source)
            cmd = [str(binary), "--quiet", "--lang", "relay",
                   "--relay-text", "source", str(MODULE_PATH), str(script)]
            proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
    check(proc.returncode == 0 and not proc.stderr,
          f"rc={proc.returncode} stderr={proc.stderr[:300]} stdout={proc.stdout[:400]}")
    return proc.stdout.splitlines()


# ---------------------------------------------------------------------------
# Phase 1: Compiled single-rule diff and signature verification
# ---------------------------------------------------------------------------

def verify_compiled_single_rule_diff(binary: Path) -> None:
    lines = run_with_module(binary, """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
(= (compile-entry $name)
   (let (Book $pick) &book
     (let (Declarations $n $f $code) ($pick (quote (Declarations $name))) $code)))
!(compile-entry "PlanCore")
!(compile-entry "StrictLab")
!(compile-entry "LenientLab")
(= (instructions $name)
   (let (Book $pick) &book
     (let (Compiled $n $f $code) ($pick (quote (Compile $name))) $code)))
!(instructions "StrictLab")
!(instructions "LenientLab")
!(let* (((Book $pick) &book)
        ((Guest $a $va $_fa) ($pick (quote (Open "StrictLab"))))
        ((Guest $b $vb $_fb) ($pick (quote (Open "LenientLab")))))
   (GuestDiff (== $a $b) (== $va $vb)))
""")
    check(len(lines) == 6, f"expected 6 lines, got {len(lines)}")
    core_code, = json.loads(lines[0])
    strict_code, = json.loads(lines[1])
    lenient_code, = json.loads(lines[2])
    strict_program, = json.loads(lines[3])
    lenient_program, = json.loads(lines[4])
    check(lines[5] == "[(GuestDiff False True)]", f"unexpected GuestDiff: {lines[5]}")

    core_lines = core_code.splitlines()
    strict_lines = strict_code.splitlines()
    lenient_lines = lenient_code.splitlines()
    check(strict_lines[:-1] == core_lines, "StrictLab must extend PlanCore prefix identically")
    check(lenient_lines[:-1] == core_lines, "LenientLab must extend PlanCore prefix identically")
    check(len(strict_lines) == len(lenient_lines), "StrictLab and LenientLab line count mismatch")
    diffs = [(i, a, b) for i, (a, b) in enumerate(zip(strict_lines, lenient_lines)) if a != b]
    check(
        len(diffs) == 1
        and all(site.startswith("(rule-site SenseBorder ") for site in diffs[0][1:]),
        f"Expected a single changed source site for SenseBorder, got: {diffs}",
    )
    changes = [(a, b) for a, b in zip(strict_program.splitlines(), lenient_program.splitlines(), strict=True)
               if a != b]
    check(len(changes) == 1 and changes[0][0].startswith('(transform "SenseBorder" ')
          and '"Fail"' in changes[0][0] and changes[0][0].replace('"Fail"', '"Pass"') == changes[0][1],
          f"Expected only the SenseBorder result to change, got: {changes}")

    sorts = set()
    ctors = set()
    modes = []
    for line in strict_lines:
        m = re.match(r'\(result-sort "([^"]+)" "([^"]+)"\)', line)
        if m:
            ctors.add(m.group(1))
            sorts.add(m.group(2))
        if line.startswith("(ports "):
            modes.append(line)
    check(sorts == {"Ty", "Val", "Plan", "Outcome", "Front"}, f"unexpected sorts: {sorts}")
    check(
        ctors == {"TBit", "TCount", "TPair", "Zero", "Succ", "Fail", "Pass", "Pair",
                  "Return", "Abort", "Let", "Measure", "Seq", "Decide", "Yielded", "Halted",
                  "EndPlan", "AwaitReply"},
        f"unexpected constructors: {ctors}",
    )
    check(
        modes == [
            '(ports ty (in 0) (out) (sorts "Ty"))',
            '(ports hasType (in 0) (out 1) (sorts "Val" "Ty"))',
            '(ports planType (in 0) (out 1) (sorts "Plan" "Ty"))',
            '(ports sense (in 0) (out 1) (sorts "Val" "Val"))',
            '(ports settle (in 0) (out 1) (sorts "Plan" "Outcome"))',
            '(ports run (in 0) (out 1) (sorts "Plan" "Val"))',
            '(ports front (in 0) (out 1) (sorts "Plan" "Front"))',
            '(ports resume (in 0 1) (out 2) (sorts "Front" "Val" "Plan"))',
        ],
        f"unexpected modes: {modes}",
    )


# ---------------------------------------------------------------------------
# Phase 2: Standalone example verification against independent oracle
# ---------------------------------------------------------------------------

def outcome(v: Val | None) -> str:
    """Only for plans whose typing has already been established."""
    return "Halted" if v is None else f"(Yielded {val_to_metta(v)})"


def oracle_review_line(p: Plan) -> str:
    ty = py_type_plan(p, {})
    if ty is None:
        return "[(TypeUnproved NotDerived)]"
    v1, hit1 = py_eval_plan(p, "StrictLab", {})
    v2, _ = py_eval_plan(p, "LenientLab", {})
    replay = "Accepted" if not hit1 else "(Rejected article)"
    return (f"[(Review (SameRules False) (SameFields True) "
            f"(Ty {ty_to_metta(ty)} True) (Before {outcome(v1)}) "
            f"(Replay {replay}) (After {outcome(v2)}))]")


def verify_example_script(binary: Path) -> None:
    p_safe = plet(vnat(1), "d",
                  pmeasure(vsucc(vvar("d")), "r",
                           pdecide(vvar("r"), preturn(vpair(vvar("d"), vvar("r"))),
                                   preturn(vpair(VZERO, VFAIL)))))
    p_untaken = pmeasure(vnat(2), "r",
                         pdecide(vvar("r"), preturn(vnat(1)),
                                 pmeasure(vnat(1), "s", preturn(VZERO))))
    p_stage2 = pseq(pmeasure(vnat(1), "r", pdecide(vvar("r"), preturn(vnat(2)), preturn(VZERO))),
                    "d", pmeasure(vvar("d"), "v", preturn(vpair(vvar("d"), vvar("v")))))
    p_conv = pmeasure(vnat(1), "r",
                      pdecide(vvar("r"), preturn(vnat(2)),
                              pmeasure(vnat(2), "r2",
                                       pdecide(vvar("r2"), preturn(vnat(2)), preturn(VZERO)))))
    p_ill = pdecide(VPASS, preturn(VZERO), preturn(VFAIL))
    p_abort = pdecide(VFAIL, preturn(VZERO), pabort(TCOUNT))
    p_border_abort = pmeasure(vnat(1), "r", pdecide(vvar("r"), preturn(vnat(1)), pabort(TCOUNT)))

    cap_src = pmeasure(vnat(1), "r",
                       pseq(preturn(vvar("r")), "x",
                            pmeasure(vnat(2), "r", preturn(vpair(vvar("x"), vvar("r"))))))
    cap_ok = py_step_one(cap_src)
    check(cap_ok is not None and cap_ok.args[2].args[1] != "r",
          f"oracle must alpha-rename colliding inner binder r, got {cap_ok}")
    cap_ty = py_type_plan(cap_src, {})
    check(cap_ty == py_type_plan(cap_ok, {}) == tpair(TBIT, TBIT), "oracle type preservation failed")
    s1, _ = py_eval_plan(cap_src, "StrictLab", {})
    s2, _ = py_eval_plan(cap_ok, "StrictLab", {})
    l1, _ = py_eval_plan(cap_src, "LenientLab", {})
    l2, _ = py_eval_plan(cap_ok, "LenientLab", {})
    check(s1 == s2 and s1 is not None and l1 == l2 and l1 is not None, "oracle eval preservation failed")

    expected = [
        oracle_review_line(p_safe),
        oracle_review_line(p_untaken),
        oracle_review_line(p_stage2),
        oracle_review_line(p_conv),
        oracle_review_line(p_ill),
        oracle_review_line(p_abort),
        oracle_review_line(p_border_abort),
        oracle_review_line(pseq(pmeasure(vnat(1), "x", pabort(TCOUNT)), "v", preturn(VZERO))),
        (f"[(Capture (ProofOk True) (CaptureReplay (Rejected witness)) (CaptureFind NotDerived) "
         f"(PreservesTy True {ty_to_metta(cap_ty)}) "
         f"(PreservesRun True {val_to_metta(s1)} True {val_to_metta(l1)}))]"),
        '[(RouteSurvives "Plan")]',
    ]
    actual = run_with_module(binary, EXAMPLE_PATH)
    check(actual == expected, f"example output mismatch:\nactual={actual}\nexpected={expected}")


# ---------------------------------------------------------------------------
# Phase 3: Independent finite oracle matrix (typed + ill-typed)
# ---------------------------------------------------------------------------

def build_finite_matrix() -> list[tuple[str, Plan]]:
    return [
        # Well-typed plans surviving cross-policy replay
        ("pure_return", preturn(vpair(vnat(1), VPASS))),
        ("pure_let_decide", plet(VPASS, "b", pdecide(vvar("b"), preturn(vnat(1)), preturn(VZERO)))),
        ("measure_zero", pmeasure(VZERO, "r", pdecide(vvar("r"), preturn(vnat(1)), preturn(VZERO)))),
        ("measure_two", pmeasure(vnat(2), "r", preturn(vpair(vnat(2), vvar("r"))))),
        ("measure_three", pmeasure(vnat(3), "r", preturn(vvar("r")))),
        ("untaken_border", pmeasure(vnat(2), "r",
                                    pdecide(vvar("r"), preturn(vnat(1)),
                                            pmeasure(vnat(1), "s", preturn(VZERO))))),
        ("shadow_measure", pmeasure(VZERO, "r", pmeasure(vnat(2), "r", preturn(vvar("r"))))),
        ("shadow_let", plet(vnat(1), "x", plet(VZERO, "x", preturn(vvar("x"))))),
        ("shadow_count_by_bit", plet(VZERO, "x",
                                     pmeasure(VZERO, "x", pdecide(vvar("x"), preturn(VZERO), preturn(vnat(1)))))),
        ("shadow_bit_by_count", pmeasure(VZERO, "x",
                                         plet(VZERO, "x", pmeasure(vvar("x"), "r", preturn(vvar("r")))))),
        ("abort_dead", pdecide(VPASS, preturn(VZERO), pabort(TCOUNT))),
        # Well-typed plans changing result across policies (old proof fails both ways)
        ("border_direct", pmeasure(vnat(1), "r", preturn(vvar("r")))),
        ("stage2_adaptive", pseq(pmeasure(vnat(1), "r", pdecide(vvar("r"), preturn(vnat(2)), preturn(VZERO))),
                                 "d", pmeasure(vvar("d"), "v", preturn(vpair(vvar("d"), vvar("v")))))),
        ("cap3_nested", plet(vnat(1), "x",
                             pmeasure(vnat(1), "r",
                                      pseq(preturn(vpair(vvar("x"), vvar("r"))), "p",
                                           preturn(vpair(vvar("p"), vvar("x"))))))),
        # Well-typed plans keeping the SAME result while the old proof fails both ways
        ("converge_branch", pmeasure(vnat(1), "r",
                                     pdecide(vvar("r"), preturn(vnat(2)),
                                             pmeasure(vnat(2), "r2",
                                                      pdecide(vvar("r2"), preturn(vnat(2)), preturn(VZERO)))))),
        ("dead_border_seq", pseq(pmeasure(vnat(1), "r", preturn(vvar("r"))), "u", preturn(VZERO))),
        ("dead_border_direct", pmeasure(vnat(1), "r", preturn(VZERO))),
        # Well-typed plans with dynamic Abort (both abort; StrictLab aborts; LenientLab aborts; TPair/Seq)
        ("abort_live", pdecide(VFAIL, preturn(VZERO), pabort(TCOUNT))),
        ("abort_pair", pabort(tpair(TCOUNT, TBIT))),
        ("measured_then_abort", pseq(pmeasure(vnat(1), "x", pabort(TCOUNT)), "v", preturn(VZERO))),
        ("seq_abort_unused", pseq(pabort(TCOUNT), "x", preturn(VZERO))),
        ("abort_on_border", pmeasure(vnat(1), "r", pdecide(vvar("r"), preturn(vnat(1)), pabort(TCOUNT)))),
        ("abort_on_lenient", pmeasure(vnat(1), "r", pdecide(vvar("r"), pabort(TCOUNT), preturn(vnat(1))))),
        # Ill-typed plans (must all be rejected by planType in both policies; also guards SenseHigh & RunLet)
        ("ill_decide_count", pdecide(VZERO, preturn(VPASS), preturn(VFAIL))),
        ("ill_decide_pair", pdecide(vpair(VPASS, VFAIL), preturn(VZERO), preturn(VZERO))),
        ("ill_branch_mismatch", pdecide(VPASS, preturn(VZERO), preturn(VFAIL))),
        ("ill_measure_bit", pmeasure(VPASS, "r", preturn(vvar("r")))),
        ("ill_measure_high_bit", pmeasure(vsucc(vsucc(VFAIL)), "r", preturn(VZERO))),
        ("ill_let_unused_bad", plet(vsucc(VPASS), "x", preturn(VZERO))),
        ("ill_succ_bit", preturn(vsucc(VPASS))),
        ("ill_bound_let_cond", plet(VZERO, "x", pdecide(vvar("x"), preturn(VPASS), preturn(VFAIL)))),
        ("ill_bound_reply_dose", pmeasure(VZERO, "r", pmeasure(vvar("r"), "s", preturn(vvar("s"))))),
        ("ill_bound_seq_succ", pseq(preturn(VPASS), "b", preturn(vsucc(vvar("b"))))),
        ("ill_shadow_count_by_bit", plet(VZERO, "x", pmeasure(VZERO, "x", preturn(vsucc(vvar("x")))))),
    ]


def verify_finite_oracle_matrix(binary: Path) -> int:
    cases = build_finite_matrix()
    progs = []
    expected = []
    for name, plan in cases:
        pm = plan_to_metta(plan)
        ty = py_type_plan(plan, {})
        vs, hit_s = py_eval_plan(plan, "StrictLab", {})
        vl, hit_l = py_eval_plan(plan, "LenientLab", {})

        # Verify expected cross-policy survival invariants on the oracle itself.
        if ty is not None and vs is not None:
            check(py_type_val(vs, {}) == ty, f"type soundness violated in StrictLab for {name}")
        if ty is not None and vl is not None:
            check(py_type_val(vl, {}) == ty, f"type soundness violated in LenientLab for {name}")

        progs.append(f"!(check-case {name} (quote {pm}))")
        ty_s = f"(Typed {ty_to_metta(ty)} True True)" if ty is not None else "IllTyped"
        run_s = (f"(Ran {val_to_metta(vs)} {'Survives' if not hit_s else 'Fails'})"
                 if vs is not None else "NoRun")
        run_l = (f"(Ran {val_to_metta(vl)} {'Survives' if not hit_l else 'Fails'})"
                 if vl is not None else "NoRun")
        expected.append(f"[(Case {name} {ty_s} {run_s} {run_l})]")
        if ty is not None:
            progs.append(f"!(check-outcomes {name} (quote {pm}))")
            expected.append(f"[(Outcomes {name} (Settled {outcome(vs)} {'Fails' if hit_s else 'Survives'}) "
                            f"(Settled {outcome(vl)} {'Fails' if hit_l else 'Survives'}))]")

    source = """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &strict  (let (Book $pick) &book ($pick (quote (Open "StrictLab")))))
!(bind! &lenient (let (Book $pick) &book ($pick (quote (Open "LenientLab")))))

(= (check-run $from $to $p)
   (let* (((Guest $a $_va $f1) $from)
          ((Guest $b $_vb $f2) $to))
     (case ($f1 (quote (Query Infer (run $p) 60000)))
       (((Inferred $k (run $q $v) $pf)
         (let $rep ($f2 (quote (Query (Replay $pf) (run $q $v) 60000)))
           (Ran $v (case $rep (((Checked $id) (if (== $id $b) Survives WrongStamp))
                               ((Rejected article) Fails)
                               ($other $other))))))
        ((NotDerived $id) NoRun)
        ($other $other)))))

(= (check-settle (Guest $a $_left $ask) (Guest $b $_right $send) $p)
   (let* (((Inferred $id (settle $q $out) $pf) ($ask (quote (Query Infer (settle $p) 60000))))
          ($replay ($send (quote (Query (Replay $pf) (settle $q $out) 60000)))))
     (Settled $out (case $replay
       (((Checked $stamp) (if (== $stamp $b) Survives WrongStamp))
        ((Rejected article) Fails)
        ($other $other))))))

(= (check-outcomes $name $p)
   (Outcomes $name (check-settle &strict &lenient $p) (check-settle &lenient &strict $p)))

(= (check-case $name $p)
   (let* (((Guest $a $_va $fs) &strict)
          ((Guest $b $_vb $fl) &lenient)
          ($ts ($fs (quote (Query Infer (planType $p) 60000))))
          ($tl ($fl (quote (Query Infer (planType $p) 60000))))
          ($ty-obs
            (case ($ts $tl)
              ((((Inferred $_1 (planType $p1 $t1) $pf1) (Inferred $_2 (planType $p2 $t2) $pf2))
                (let* (($r1 ($fl (quote (Query (Replay $pf1) (planType $p1 $t1) 60000))))
                       ($r2 ($fs (quote (Query (Replay $pf2) (planType $p2 $t2) 60000)))))
                  (Typed $t1 (and (== $t1 $t2) (== $r1 (Checked $b))) (== $r2 (Checked $a)))))
               (((NotDerived $_3) (NotDerived $_4)) IllTyped)
               ($other $other)))))
     (Case $name $ty-obs (check-run &strict &lenient $p) (check-run &lenient &strict $p))))
!(let* (((Guest $id $items $ask) &strict)
        ($p (quote (Abort TCount)))
        ((Inferred $k $q $proof) ($ask (quote (Query Infer (settle $p) 60000)))))
   (Boundary
     ($ask (quote (Query Infer (settle $p) 0)))
     ($ask (quote (Query Infer (settle $p) 1)))
     ($ask (quote (Query (Replay $proof) (settle $p (Yielded zero)) 60000)))
     ($ask (quote (Query (Replay $proof) (settle (Return zero) Halted) 60000)))
     ($ask (quote (Query (Replay $proof) (settle $p Halted) 1)))
     (== ($ask (quote (Query (Replay $proof) (settle $p Halted) 60000))) (Checked $id))))
""" + "\n".join(progs) + "\n"
    expected.insert(0, "[(Boundary (Pending budget) (Pending search) (Rejected article) "
                       "(Rejected article) (Pending replay) True)]")

    actual = run_with_module(binary, source)
    check(actual == expected, f"oracle matrix mismatch:\nactual={actual}\nexpected={expected}")
    return len(cases)


# ---------------------------------------------------------------------------
# Phase 4: Capture-avoiding rewrites, shadowing, and alpha-equivalence
# ---------------------------------------------------------------------------

def verify_capture_alpha_and_rewrites(binary: Path) -> None:
    # 1. Colliding same-name SeqReturn under Measure (outer r vs inner r -> exercises fresh_name!)
    r1_src = pmeasure(vnat(1), "r",
                      pseq(preturn(vvar("r")), "x",
                           pmeasure(vnat(2), "r", preturn(vpair(vvar("x"), vvar("r"))))))
    r1_ok = py_step_one(r1_src)
    r1_cap = pmeasure(vnat(1), "r", pmeasure(vnat(2), "r", preturn(vpair(vvar("r"), vvar("r")))))
    check(r1_ok is not None and r1_ok.args[2].args[1] == "r0",
          f"r1_src must alpha-rename colliding inner r to r0, got {r1_ok}")

    # 2. Colliding same-name LetBeta under Measure (outer r vs inner r -> exercises fresh_name!)
    r2_src = pmeasure(vnat(1), "r",
                      plet(vvar("r"), "x",
                           pmeasure(vnat(2), "r", preturn(vpair(vvar("x"), vvar("r"))))))
    r2_ok = py_step_one(r2_src)
    r2_cap = pmeasure(vnat(1), "r", pmeasure(vnat(2), "r", preturn(vpair(vvar("r"), vvar("r")))))
    check(r2_ok is not None and r2_ok.args[2].args[1] == "r0",
          f"r2_src must alpha-rename colliding inner r to r0, got {r2_ok}")

    # 3. Double collision (outer r + r0 + inner r -> exercises fresh_name loop to r1!)
    r2d_src = pmeasure(vnat(1), "r",
                       pmeasure(VZERO, "r0",
                                pseq(preturn(vvar("r")), "x",
                                     pmeasure(vnat(2), "r",
                                              preturn(vpair(vvar("x"), vpair(vvar("r0"), vvar("r"))))))))
    r2d_ok = py_step_one(r2d_src)
    r2d_cap = pmeasure(vnat(1), "r",
                       pmeasure(VZERO, "r0",
                                pmeasure(vnat(2), "r",
                                         preturn(vpair(vvar("r"), vpair(vvar("r0"), vvar("r")))))))
    check(r2d_ok is not None and r2d_ok.args[2].args[2].args[1] == "r1",
          f"r2d_src must alpha-rename colliding inner r past r0 to r1, got {r2d_ok}")

    # 4. Shadowing under substitution (exercises `if x == name:` in subst_plan for both Let and Seq!)
    r_sh_let = pseq(preturn(vnat(2)), "x", plet(VZERO, "x", preturn(vvar("x"))))
    r_sh_let_ok = py_step_one(r_sh_let)
    r_sh_let_bad = plet(VZERO, "x", preturn(vnat(2)))
    check(r_sh_let_ok == plet(VZERO, "x", preturn(vvar("x"))), f"unexpected r_sh_let_ok: {r_sh_let_ok}")

    r_sh_seq = plet(vnat(2), "x", pseq(preturn(VZERO), "x", preturn(vvar("x"))))
    r_sh_seq_ok = py_step_one(r_sh_seq)
    r_sh_seq_bad = pseq(preturn(VZERO), "x", preturn(vnat(2)))
    check(r_sh_seq_ok == pseq(preturn(VZERO), "x", preturn(vvar("x"))), f"unexpected r_sh_seq_ok: {r_sh_seq_ok}")

    # 5. Multi-step ~>* combining DecidePass, DecideFail, SeqReturn, and LetBeta under colliding Measure
    r3_src = pmeasure(vnat(1), "r",
                      pdecide(VPASS,
                              pseq(pdecide(VFAIL, pabort(TBIT), preturn(vvar("r"))), "x",
                                   plet(vnat(2), "d",
                                        pmeasure(vvar("d"), "r", preturn(vpair(vvar("x"), vvar("r")))))),
                              pabort(tpair(TBIT, TBIT))))
    r3_nf = py_normalize_steps(r3_src)
    r3_cap = pmeasure(vnat(1), "r", pmeasure(vnat(2), "r", preturn(vpair(vvar("r"), vvar("r")))))
    check(py_type_plan(r3_src, {}) == py_type_plan(r3_nf, {}) == tpair(TBIT, TBIT), "r3 type mismatch")
    check(py_eval_plan(r3_src, "StrictLab", {})[0] == py_eval_plan(r3_nf, "StrictLab", {})[0], "r3 strict eval")
    check(py_eval_plan(r3_src, "LenientLab", {})[0] == py_eval_plan(r3_nf, "LenientLab", {})[0], "r3 lenient eval")

    # 6. Explicit 1-step congruence checks covering UnderLet, UnderSeqHead, UnderSeqBody,
    #    UnderDecidePass, and UnderDecideFail (UnderMeasure already covered above).
    c_let_src = plet(VZERO, "x", pdecide(VPASS, preturn(vvar("x")), preturn(vnat(1))))
    c_let_dst = plet(VZERO, "x", preturn(vvar("x")))
    c_sh_src = pseq(pdecide(VPASS, preturn(VZERO), preturn(vnat(1))), "x", preturn(vvar("x")))
    c_sh_dst = pseq(preturn(VZERO), "x", preturn(vvar("x")))
    c_sb_src = pseq(pmeasure(VZERO, "r", preturn(vvar("r"))), "x",
                    pdecide(VFAIL, preturn(VPASS), preturn(vvar("x"))))
    c_sb_dst = pseq(pmeasure(VZERO, "r", preturn(vvar("r"))), "x", preturn(vvar("x")))
    c_dp_src = pmeasure(VZERO, "r",
                        pdecide(vvar("r"), plet(VZERO, "x", preturn(vvar("x"))), preturn(vnat(1))))
    c_dp_dst = pmeasure(VZERO, "r", pdecide(vvar("r"), preturn(VZERO), preturn(vnat(1))))
    c_df_src = pmeasure(VZERO, "r",
                        pdecide(vvar("r"), preturn(VZERO), plet(vnat(1), "x", preturn(vvar("x")))))
    c_df_dst = pmeasure(VZERO, "r", pdecide(vvar("r"), preturn(VZERO), preturn(vnat(1))))
    for s, d in ((c_let_src, c_let_dst), (c_sh_src, c_sh_dst), (c_sb_src, c_sb_dst),
                 (c_dp_src, c_dp_dst), (c_df_src, c_df_dst)):
        check(d in py_all_steps_one(s), f"congruence oracle mismatch: {d} not in 1-step targets of {s}")

    def goal(q):
        return json.dumps(f"(goal {q} (@ (answer yes)))")

    def single_step(start, end):
        # A closed observer can reply only when the actual focus result
        # matches the independently supplied endpoint under its binders.
        return json.dumps(f'(transform "ReadEndpoint" (take (observed {end})) (make (answer yes)))\n'
                          f'(focus "Plan" (e. {start}) (r. (@ (observed (@apply r unit)))))')

    raw_sh_ok = goal(
        '(planType ("Let" ("Zero") (x. ("Measure" ("Zero") '
        '(x. ("Decide" x ("Return" ("Zero")) ("Return" ("Succ" ("Zero")))))))) ("TCount"))'
    )
    raw_sh_bad = goal(
        '(planType ("Let" ("Zero") (x. ("Measure" ("Zero") '
        '(x. ("Return" ("Succ" x)))))) ("TCount"))'
    )
    start = ('("Measure" ("Succ" ("Zero")) (r. ("Seq" ("Return" r) '
             '(x. ("Measure" ("Succ" ("Succ" ("Zero"))) (r. ("Return" ("Pair" x r))))))))')
    raw_cap_ok = single_step(start,
        '("Measure" ("Succ" ("Zero")) (r. ("Measure" ("Succ" ("Succ" ("Zero"))) '
        '(y. ("Return" ("Pair" r y))))))')
    raw_cap_ng = single_step(start,
        '("Measure" ("Succ" ("Zero")) (r. ("Measure" ("Succ" ("Succ" ("Zero"))) '
        '(r. ("Return" ("Pair" r r))))))')

    src = f"""
!(import! &self guest)
!(bind! &strict  (guest:open (document:text &source) "StrictLab"))
!(bind! &lenient (guest:open (document:text &source) "LenientLab"))

(= (check-rewrite $rel $from $ok $cap)
   (let* (((Guest $a $_va $fs) &strict)
          ((Guest $b $_vb $fl) &lenient)
          ((Proved $pid $w) ($fs (quote (Proof Find "Plan" $from $rel $ok 60000))))
          ($rep-ok  ($fs (quote (Proof (Replay $w) "Plan" $from $rel $ok 60000))))
          ($rep-len ($fl (quote (Proof (Replay $w) "Plan" $from $rel $ok 60000))))
          ($rep-cap ($fs (quote (Proof (Replay $w) "Plan" $from $rel $cap 60000))))
          ($fnd-cap ($fs (quote (Proof Find "Plan" $from $rel $cap 60000))))
          ((Inferred $_1 (planType $_p1 $t1) $_a1) ($fs (quote (Query Infer (planType $from) 60000))))
          ((Inferred $_2 (planType $_p2 $t2) $_a2) ($fs (quote (Query Infer (planType $ok)   60000))))
          ((Inferred $_3 (run $_r1 $s1) $_b1) ($fs (quote (Query Infer (run $from) 60000))))
          ((Inferred $_4 (run $_r2 $s2) $_b2) ($fs (quote (Query Infer (run $ok)   60000))))
          ((Inferred $_5 (run $_r3 $l1) $_c1) ($fl (quote (Query Infer (run $from) 60000))))
          ((Inferred $_6 (run $_r4 $l2) $_c2) ($fl (quote (Query Infer (run $ok)   60000)))))
     (Rewrite (== $rep-ok (Checked $a)) (== $rep-len (Checked $b))
              $rep-cap (car-atom $fnd-cap)
              (== $t1 $t2) (== $s1 $s2) (== $l1 $l2))))

(= (check-step-1 $from $to)
   (let* (((Guest $a $_va $fs) &strict)
          ((Proved $_k $w) ($fs (quote (Proof Find "Plan" $from ~> $to 60000)))))
     (== ($fs (quote (Proof (Replay $w) "Plan" $from ~> $to 60000))) (Checked $a))))

!(check-rewrite ~>  (quote {plan_to_metta(r1_src)})   (quote {plan_to_metta(r1_ok)})       (quote {plan_to_metta(r1_cap)}))
!(check-rewrite ~>  (quote {plan_to_metta(r2_src)})   (quote {plan_to_metta(r2_ok)})       (quote {plan_to_metta(r2_cap)}))
!(check-rewrite ~>  (quote {plan_to_metta(r2d_src)})  (quote {plan_to_metta(r2d_ok)})      (quote {plan_to_metta(r2d_cap)}))
!(check-rewrite ~>  (quote {plan_to_metta(r_sh_let)}) (quote {plan_to_metta(r_sh_let_ok)}) (quote {plan_to_metta(r_sh_let_bad)}))
!(check-rewrite ~>  (quote {plan_to_metta(r_sh_seq)}) (quote {plan_to_metta(r_sh_seq_ok)}) (quote {plan_to_metta(r_sh_seq_bad)}))
!(check-rewrite ~>* (quote {plan_to_metta(r3_src)})   (quote {plan_to_metta(r3_nf)})       (quote {plan_to_metta(r3_cap)}))

!(Congruences
   (check-step-1 (quote {plan_to_metta(c_let_src)}) (quote {plan_to_metta(c_let_dst)}))
   (check-step-1 (quote {plan_to_metta(c_sh_src)})  (quote {plan_to_metta(c_sh_dst)}))
   (check-step-1 (quote {plan_to_metta(c_sb_src)})  (quote {plan_to_metta(c_sb_dst)}))
   (check-step-1 (quote {plan_to_metta(c_dp_src)})  (quote {plan_to_metta(c_dp_dst)}))
   (check-step-1 (quote {plan_to_metta(c_df_src)})  (quote {plan_to_metta(c_df_dst)})))

; Alpha-equivalence positive vs capture-changing renaming negative on both planType and run.
!(let* (((Guest $a $_va $fs) &strict)
        ($orig  (quote (Measure (succ zero) (fn x (Measure (succ (succ zero)) (fn y (Return (Pair x y))))))))
        ($alpha (quote (Measure (succ zero) (fn a (Measure (succ (succ zero)) (fn b (Return (Pair a b))))))))
        ($clash (quote (Measure (succ zero) (fn x (Measure (succ (succ zero)) (fn x (Return (Pair x x))))))))
        ((Inferred $_1 (planType $_p1 $ty) $tp) ($fs (quote (Query Infer (planType $orig) 60000))))
        ((Inferred $_2 (run $_r1 $val)     $rp) ($fs (quote (Query Infer (run $orig)      60000)))))
   (Alpha
     (== ($fs (quote (Query (Replay $tp) (planType $alpha $ty) 60000))) (Checked $a))
     (== ($fs (quote (Query (Replay $rp) (run $alpha $val)     60000))) (Checked $a))
     ($fs (quote (Query (Replay $tp) (planType $clash $ty) 60000)))
     ($fs (quote (Query (Replay $rp) (run $clash $val)     60000)))))

; Preserve literal binder shadowing in a direct native Transform question.
!(import! &self theory)
(= (ask-raw $img $q)
   (theory:answer Raw (transform:outcomes (str:concat $img $q) "budget=60000,first=answer")))
!(let (Compiled $_n $_f $img) (guest:compile (document:text &source) "StrictLab")
   (RawShadow (ask-raw $img {raw_sh_ok}) (ask-raw $img {raw_sh_bad})
              (ask-raw $img {raw_cap_ok}) (ask-raw $img {raw_cap_ng})))
"""
    expected = [
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Rewrite True True (Rejected witness) NotDerived True True True)]",
        "[(Congruences True True True True True)]",
        "[(Alpha True True (Rejected article) (Rejected article))]",
        "[(RawShadow (Found (yes)) (NotDerived Raw) (Found (yes)) (NotDerived Raw))]",
    ]
    actual = run_with_module(binary, src)
    check(actual == expected, f"capture/alpha mismatch:\nactual={actual}\nexpected={expected}")


# ---------------------------------------------------------------------------
# Phase 5: guest:open / guest:book Prepare / routes / derive / negative gates
# ---------------------------------------------------------------------------

def verify_guest_interfaces_and_negatives(binary: Path) -> None:
    source = """
!(import! &self guest)
!(import! &self mathematics)
!(import! &self routes)
!(import! &self derive)

!(bind! &m (mathematics:freeze))
!(bind! &book (guest:book (document:text &source)))

; 1. guest:open, guest:book Open, and guest:book Prepare produce identical stamps & answers.
!(let* (((Book $pick) &book)
        ((Guest $s1 $v1 $f1) (guest:open (document:text &source) "StrictLab"))
        ((Guest $s2 $v2 $f2) ($pick (quote (Open "StrictLab"))))
        ((Prepared $sel) ($pick (quote (Prepare "StrictLab"))))
        ((Guest $s3 $v3 $f3) ($sel Open))
        ($p (quote (Measure (succ zero) (fn r (Return r)))))
        ((Inferred $_1 $a1 $pf1) ($f1 (quote (Query Infer (run $p) 60000))))
        ((Inferred $_2 $a2 $pf2) ($f2 (quote (Query Infer (run $p) 60000))))
        ((Inferred $_3 $a3 $pf3) ($f3 (quote (Query Infer (run $p) 60000)))))
   (Handles (== $s1 $s2) (== $s2 $s3) (== $v1 $v2) (== $v2 $v3)
            (== $a1 $a2) (== $a2 $a3)
            (== ($f3 (quote (Query (Replay $pf1) $a1 60000))) (Checked $s3))))

; 2. routes:directions + derive:check (14 reachable constructors across Plan/Val/Ty) + derive:prove/replay across policies.
!(let* (((Book $pick) &book)
        ((Guest $a $va $_fa) ($pick (quote (Open "StrictLab"))))
        ((Guest $b $vb $_fb) ($pick (quote (Open "LenientLab"))))
        ((Directions $model $first $last) (routes:directions $va () "Plan"))
        ((CheckedMethods $label $sort $count) (derive:check &m $va () "Plan" $model $last))
        ($p1 (quote (Seq (Measure (succ zero) (fn r (Decide r (Return (succ (succ zero))) (Return zero))))
                         (fn d (Measure d (fn v (Return (Pair d v))))))))
        ($p2 (quote (Measure (succ zero) (fn r
                       (Decide r (Return (succ (succ zero)))
                                 (Measure (succ (succ zero)) (fn r2
                                   (Decide r2 (Return (succ (succ zero))) (Return zero)))))))))
        ($i1 (derive:prove &m $va () "Plan" $model $last $p1 120000))
        ($i2 (derive:prove &m $va () "Plan" $model $last $p2 120000)))
   (Routes $sort $count
           (== (derive:replay &m $vb () "Plan" $model $p1 $i1 120000) (CheckedInstance $label $sort))
           (== (derive:replay &m $vb () "Plan" $model $p2 $i2 120000) (CheckedInstance $label $sort))))

; 3. Negative and malformed query boundaries.
!(let* (((Guest $s $v $ask) (guest:open (document:text &source) "StrictLab"))
        ($p (quote (Measure (succ zero) (fn r (Return r)))))
        ((Inferred $_1 (planType $_p1 $ty) $tp) ($ask (quote (Query Infer (planType $p) 60000))))
        ((Inferred $_2 (run $_p2 $val)     $rp) ($ask (quote (Query Infer (run $p)      60000))))
        ($src (quote (Let zero (fn x (Return x)))))
        ($dst (quote (Return zero)))
        ((Proved $_3 $w) ($ask (quote (Proof Find "Plan" $src ~> $dst 60000)))))
   (Negatives
     ($ask (quote (Query (Replay $tp) (planType $p TCount) 60000)))
     ($ask (quote (Query (Replay $rp) (run $p Pass) 60000)))
     ($ask (quote (Query (Replay bogus) (run $p Fail) 60000)))
     ($ask (quote (Query Infer (planType $open) 60000)))
     ($ask (quote (Query Infer (run $open) 60000)))
     ($ask (quote (Query Check (run $p) 60000)))
     ($ask (quote (Query Infer (run $p Fail) 60000)))
     ($ask (quote (Query Check (unknown $p) 60000)))
     ($ask (quote (Query Infer (run $p) 0)))
     ($ask (quote (Query Infer (run $p) 1)))
     ($ask (quote (Query (Replay $rp) (run $p Fail) 1)))
     ($ask (quote (Proof Find "Plan" $src bogus $dst 60000)))
     ($ask (quote (Proof (Replay bogus) "Plan" $src ~> $dst 60000)))
     ($ask (quote (Proof (Replay $w) "Plan" $src = $dst 60000)))
     (car-atom (guest:open (document:text &source) "MissingLab"))))
"""
    expected = [
        "[(Handles True True True True True True True)]",
        '[(Routes "Plan" 14 True True)]',
        "[(Negatives (Rejected article) (Rejected article) (Rejected article) "
        "(Outside open) (Outside open) (Outside judgment) (Outside judgment) (Outside judgment) "
        "(Pending budget) (Pending search) (Pending replay) "
        "(Outside relation) (Outside witness) (Rejected witness) Refused)]",
    ]
    actual = run_with_module(binary, source)
    check(actual == expected, f"guest interface / negative mismatch:\nactual={actual}\nexpected={expected}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    verify_compiled_single_rule_diff(binary)
    verify_example_script(binary)
    matrix_count = verify_finite_oracle_matrix(binary)
    verify_capture_alpha_and_rewrites(binary)
    verify_guest_interfaces_and_negatives(binary)
    print(f"PASS: ExperimentPlans single-rule diff, standalone example, {matrix_count}-plan independent oracle, "
          "capture/alpha rewrites, routes, and boundary refusals")


if __name__ == "__main__":
    main()
