"""Positive and negative controls for neutral elimination obstructions and
proposition-argument spine congruence (`compute_prop_args` / `lean_mk_spine_prop_irrel`).

Verifies:
1. Arrested neutral elimination spines against non-eta data constructors / numerals
   refuse explicitly (rc=1) while preserving exact local-variable diagnoses,
   derivability/eta/K acceptances (rc=0), and stock-builtin declines (rc=2).
2. Proposition-argument spine hints handle dependent families, universe-polymorphic
   families/parameters, identity wrappers under full/partial/over-application, and
   deep binder contexts (>64 binders, READ_LIST) soundly with both positive and
   negative separating controls.
"""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

import inductive_blocks as b
from check_kernel import encode
from lean_test_support import ROOT, command, result


def make_310(doc, release=None):
    rows = [json.loads(line) for line in doc.lines]
    if release is not None:
        rows[0]["meta"]["lean"] = {"version": release, "githash": "0" * 40}
    return encode(rows)


def make_320(doc):
    """Rewrite a 3.1.0 inductive_blocks Document into genuine Lean 4.38 (3.2.0)
    declared-feature metadata derived structurally from type sorts, constructor
    field domains, and recursor levelParams (no hardcoded family names)."""
    rows = [json.loads(line) for line in doc.lines]
    rows[0]["meta"]["format"]["version"] = "3.2.0"
    exprs = {}
    for row in rows:
        if "ie" in row:
            exprs[row["ie"]] = row

    def is_prop_sort(ie):
        cur = exprs.get(ie)
        return bool(cur and cur.get("sort") == 0)

    def result_is_prop(ie):
        cur = exprs.get(ie)
        while cur and "forallE" in cur:
            cur = exprs.get(cur["forallE"]["body"])
        return bool(cur and cur.get("sort") == 0)

    def ctor_needs_impredicative(ctor, param_sorts):
        cur = exprs.get(ctor["type"])
        for _ in range(ctor["numParams"]):
            cur = exprs.get(cur["forallE"]["body"])
        # Walk field domains: a field whose type is a parameter of non-Prop sort
        # (e.g. a : α where α : Sort u) or a non-Prop sort needs impredicativity.
        nparams = ctor["numParams"]
        for fidx in range(ctor["numFields"]):
            dom = exprs.get(cur["forallE"]["type"])
            if dom and "bvar" in dom:
                pidx = nparams + fidx - 1 - dom["bvar"]
                if 0 <= pidx < len(param_sorts) and not param_sorts[pidx]:
                    return True
            elif dom and "sort" in dom and dom["sort"] != 0:
                return True
            cur = exprs.get(cur["forallE"]["body"])
        return False

    for row in rows:
        if "inductive" not in row:
            continue
        block = row["inductive"]
        ctors_by_name = {c["name"]: c for c in block["ctors"]}
        for t, rec in zip(block["types"], block["recs"], strict=True):
            del t["isReflexive"]
            n_ctors = len(t["ctors"])
            n_indices = t["numIndices"]
            is_rec = t["isRec"]
            has_large = len(rec["levelParams"]) > len(t["levelParams"])
            # A 3.2 recursor confined to Prop has no computation rules.
            if not has_large:
                rec["rules"] = []
            is_prop = result_is_prop(t["type"])
            param_sorts = []
            cur = exprs.get(t["type"])
            for _ in range(t["numParams"]):
                param_sorts.append(is_prop_sort(cur["forallE"]["type"]))
                cur = exprs.get(cur["forallE"]["body"])
            is_impred = (
                is_prop and not has_large and
                any(ctor_needs_impredicative(ctors_by_name[cn], param_sorts) for cn in t["ctors"])
            )
            has_proj = (n_ctors == 1 and n_indices == 0 and not is_impred and has_large)
            has_eta = (has_proj and not is_rec)
            t.update(
                isImpredicative=is_impred,
                isK=rec["k"],
                hasProjections=has_proj,
                hasEta=has_eta,
                hasLargeElim=has_large,
            )
    return encode(rows)


def run_cetta(cetta, data, extra=()):
    with tempfile.NamedTemporaryFile("wb", suffix=".ndjson", delete=False) as f:
        f.write(data)
        path = Path(f.name)
    try:
        cp = subprocess.run(
            [cetta, "--quiet", "--lang", "lean", "--profile", "open", "--explain", *extra, str(path)],
            capture_output=True, text=True, timeout=60,
        )
        return cp.returncode, json.loads(cp.stdout) if cp.stdout.strip().startswith("{") else cp.stdout
    finally:
        path.unlink(missing_ok=True)


def eq_type(u, ty, lhs, rhs):
    return b.call(b.const("Eq", u), ty, lhs, rhs)


def eq_refl(u, ty, x):
    return b.call(b.const("Eq.refl", u), ty, x)


def check_case(cetta, label, data, expected_rc, reason_substr=None, lcf_audit=None):
    rc, info = run_cetta(cetta, data)
    if (rc != expected_rc or not isinstance(info, dict)
            or info.get("verdict") != ("accepted", "rejected", "declined")[expected_rc]
            or info.get("line") != len(data.splitlines())):
        raise AssertionError((label, f"expected rc={expected_rc}, got rc={rc}", info))
    if reason_substr is not None:
        got_reason = info.get("reason", "") if isinstance(info, dict) else str(info)
        if reason_substr not in got_reason:
            raise AssertionError((label, f"expected reason containing {reason_substr!r}, got {got_reason!r}", info))
    if lcf_audit is not None:
        arc, ainfo = run_cetta(lcf_audit, data)
        if arc != expected_rc or ainfo.get("line") != info["line"] or ainfo.get("verdict") != info["verdict"]:
            raise AssertionError((label, "LCF audit rc mismatch", expected_rc, arc, ainfo))


def check_transform(cetta, program, label, data, expected_rc):
    with tempfile.NamedTemporaryFile("wb", suffix=".ndjson") as f:
        f.write(data)
        f.flush()
        cmd = command(cetta, program, f.name, 4_500_000, reader="json", policy="open")
        cp = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=60)
    verdict = result(cp.returncode, cp.stdout, cp.stderr)
    # The synthetic opaque Nat.add has no authorized arithmetic equation.
    # Native declines that stock-builtin discrepancy. The generated logic
    # treats the declaration as opaque and can exhibit the mismatch.
    expected = ("accepted", "refused", "refused")[expected_rc]
    if (verdict.status != expected
            or (expected_rc and verdict.line != len(data.splitlines()))
            or (expected_rc == 2 and verdict.reason != "TypeMismatch")):
        raise AssertionError((label, expected, verdict))


def build_neutral_controls():
    cases = []

    # 1. Negative: local variable vs Bool.true must keep the precise local-variable diagnosis.
    doc = b.Library().need("Bool", "Eq")
    goal = b.every(b.BOOL, body=lambda x: eq_type(b.ONE, b.BOOL, x, b.const("Bool.true")))
    proof = b.fun(b.BOOL, body=lambda x: eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    doc.theorem("local_var_vs_true", goal, proof)
    cases.append(("neutral: local variable vs Bool.true", make_320(doc), 1, "local variable does not reduce to constructor"))

    # 2. Negative: projection of an axiom (Classical.choice style) vs Bool.true.
    doc = b.Library().need("Bool", "Eq")
    doc.family("Box", b.TYPE, [("mk", [b.BOOL])])
    doc.axiom("axBox", b.const("Box"))
    lhs = b.project("Box", 0, b.const("axBox"))
    doc.theorem("proj_axiom_vs_true",
                eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: proj of axiom vs Bool.true", make_320(doc), 1, "neutral elimination does not reduce to constructor"))

    # 3. Negative: projection of stuck Nat.rec on opaque vs Bool.true (opaque numeral comparison).
    doc = b.Library().need("Nat", "Bool", "Eq")
    doc.family("Box", b.TYPE, [("mk", [b.BOOL])])
    doc.opaque("opN", b.NAT, b.const("Nat.zero"))
    motive = b.fun(b.NAT, body=lambda _: b.const("Box"))
    base = b.call(b.const("Box.mk"), b.const("Bool.true"))
    step = b.fun(b.NAT, b.const("Box"), body=lambda _, acc: acc)
    rec_call = b.call(b.const("Nat.rec", b.ONE), motive, base, step, b.const("opN"))
    lhs = b.project("Box", 0, rec_call)
    doc.theorem("proj_rec_opaque_vs_true",
                eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: proj of stuck Nat.rec on opaque vs Bool.true", make_320(doc), 1, "neutral elimination does not reduce to constructor"))

    # 4. Negative: over-applied Bool.rec (arity 5 > 4) on opaque Bool vs Bool.true (ite with equal branches).
    doc = b.Library().need("Bool", "Eq")
    doc.opaque("opB", b.BOOL, b.const("Bool.true"))
    motive = b.fun(b.BOOL, body=lambda _: b.arrow(b.BOOL, b.BOOL))
    branch = b.fun(b.BOOL, body=lambda _: b.const("Bool.true"))
    over_rec = b.call(b.const("Bool.rec", b.ONE), motive, branch, branch, b.const("opB"), b.const("Bool.false"))
    doc.theorem("overapplied_bool_rec_opaque",
                eq_type(b.ONE, b.BOOL, over_rec, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: over-applied Bool.rec on opaque vs Bool.true", make_320(doc), 1, "neutral elimination does not reduce to constructor"))

    # 5. Positive: over-applied Bool.rec on concrete Bool.true reduces and accepts.
    doc = b.Library().need("Bool", "Eq")
    motive = b.fun(b.BOOL, body=lambda _: b.arrow(b.BOOL, b.BOOL))
    branch = b.fun(b.BOOL, body=lambda _: b.const("Bool.true"))
    over_rec = b.call(b.const("Bool.rec", b.ONE), motive, branch, branch, b.const("Bool.true"), b.const("Bool.false"))
    doc.theorem("overapplied_bool_rec_concrete",
                eq_type(b.ONE, b.BOOL, over_rec, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: over-applied Bool.rec on concrete Bool.true", make_320(doc), 0, None))

    # 6. Positive: empty eta structure axiom equals constructor (preserves eta/unit).
    doc = b.Library().need("Eq")
    doc.family("Emp", b.TYPE, [("mk", [])])
    doc.axiom("aEmp", b.const("Emp"))
    doc.theorem("eta_emp_axiom",
                eq_type(b.ONE, b.const("Emp"), b.const("aEmp"), b.const("Emp.mk")),
                eq_refl(b.ONE, b.const("Emp"), b.const("Emp.mk")))
    cases.append(("neutral: empty eta structure axiom = mk", make_320(doc), 0, None))

    # 7. Positive: K-rule Eq.rec on axiom proof with matching indices accepts.
    doc = b.Library().need("Bool", "Eq")
    doc.axiom("hTT", eq_type(b.ONE, b.BOOL, b.const("Bool.true"), b.const("Bool.true")))
    motive = b.fun(b.BOOL, lambda y: eq_type(b.ONE, b.BOOL, b.const("Bool.true"), y), body=lambda _y, _h: b.BOOL)
    lhs = b.call(b.const("Eq.rec", b.ONE, b.ONE), b.BOOL, b.const("Bool.true"), motive,
                 b.const("Bool.true"), b.const("Bool.true"), b.const("hTT"))
    doc.theorem("k_rule_axiom",
                eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: K-rule Eq.rec matching indices", make_320(doc), 0, None))

    # 8. Positive: Prop-structure And.rec on axiom major accepts (preserves eta/derivability).
    doc = b.Library().need("Bool", "True", "And", "Eq")
    doc.axiom("hAnd", b.call(b.const("And"), b.TRUE, b.TRUE))
    motive = b.fun(b.call(b.const("And"), b.TRUE, b.TRUE), body=lambda _: b.BOOL)
    minor = b.fun(b.TRUE, b.TRUE, body=lambda _a, _b: b.const("Bool.true"))
    lhs = b.call(b.const("And.rec", b.ONE), b.TRUE, b.TRUE, motive, minor, b.const("hAnd"))
    doc.theorem("and_rec_axiom",
                eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: And.rec on axiom major", make_320(doc), 0, None))

    # 9. Positive decline preservation: opaque stock_literal_builtin Nat.add inside Nat.rec -> decline (rc=2).
    doc = b.Library().need("Nat", "Bool", "Eq")
    doc.opaque("Nat.add", b.arrow(b.NAT, b.arrow(b.NAT, b.NAT)),
               b.fun(b.NAT, b.NAT, body=lambda x, _y: x))
    doc.family("Box", b.TYPE, [("mk", [b.BOOL])])
    motive = b.fun(b.NAT, body=lambda _: b.const("Box"))
    base = b.call(b.const("Box.mk"), b.const("Bool.true"))
    step = b.fun(b.NAT, b.const("Box"), body=lambda _, acc: acc)
    rec_call = b.call(b.const("Nat.rec", b.ONE), motive, base, step,
                      b.call(b.const("Nat.add"), b.const("Nat.zero"), b.const("Nat.zero")))
    lhs = b.project("Box", 0, rec_call)
    doc.theorem("stock_builtin_nat_add_declines",
                eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")),
                eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("neutral: opaque Nat.add in Nat.rec stays declined", make_320(doc), 2, "value typing"))

    return cases


def build_prop_args_controls():
    cases = []

    # 1. Positive: dependent Prop family (DepProp Nat x) -> distinct proofs h1, h2 agree under same non-Prop arg.
    doc = b.Library().need("Nat", "Eq")
    doc.family("DepProp", b.PROP, [("mk", [], lambda a: [b.const("Nat.zero")])], [b.TYPE], [b.NAT])
    doc.axiom("useDep", b.every(b.NAT, lambda x: b.call(b.const("DepProp"), b.NAT, x), body=lambda *_: b.NAT))
    doc.axiom("h1", b.call(b.const("DepProp"), b.NAT, b.const("Nat.zero")))
    doc.axiom("h2", b.call(b.const("DepProp"), b.NAT, b.const("Nat.zero")))
    lhs = b.call(b.const("useDep"), b.const("Nat.zero"), b.const("h1"))
    rhs = b.call(b.const("useDep"), b.const("Nat.zero"), b.const("h2"))
    doc.theorem("dep_prop_pos", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: dependent Prop family (pos)", make_320(doc), 0, None))

    # 2. Negative: dependent Prop family with differing non-Prop arg MUST refuse.
    doc = b.Library().need("Nat", "Eq")
    doc.family("DepProp", b.PROP, [("mk", [], lambda a: [b.const("Nat.zero")])], [b.TYPE], [b.NAT])
    doc.axiom("useDep", b.every(b.NAT, lambda x: b.call(b.const("DepProp"), b.NAT, x), body=lambda *_: b.NAT))
    doc.axiom("h0", b.call(b.const("DepProp"), b.NAT, b.const("Nat.zero")))
    one = b.call(b.const("Nat.succ"), b.const("Nat.zero"))
    doc.axiom("h1", b.call(b.const("DepProp"), b.NAT, one))
    lhs = b.call(b.const("useDep"), b.const("Nat.zero"), b.const("h0"))
    rhs = b.call(b.const("useDep"), one, b.const("h1"))
    doc.theorem("dep_prop_neg", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: dependent Prop family differing index (neg)", make_320(doc), 1, None))

    # 3. Negative: dependent DATA family (Vec) MUST NOT treat values as proof-irrelevant.
    doc = b.Library().need("Nat", "Bool", "Vec", "Eq")
    doc.axiom("useVec", b.every(b.NAT, lambda n: b.call(b.const("Vec"), b.BOOL, n), body=lambda *_: b.NAT))
    v_t = b.call(b.const("Vec.cons"), b.BOOL, b.const("Nat.zero"), b.const("Bool.true"), b.call(b.const("Vec.nil"), b.BOOL))
    v_f = b.call(b.const("Vec.cons"), b.BOOL, b.const("Nat.zero"), b.const("Bool.false"), b.call(b.const("Vec.nil"), b.BOOL))
    one = b.call(b.const("Nat.succ"), b.const("Nat.zero"))
    lhs = b.call(b.const("useVec"), one, v_t)
    rhs = b.call(b.const("useVec"), one, v_f)
    doc.theorem("dep_data_vec_neg", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: dependent data family Vec (neg)", make_320(doc), 1, None))

    # 4. Negative: universe-polymorphic Sort u family (PolyBox.{u} : Sort u -> Sort u) at u=1 MUST NOT be marked Prop.
    # Lean 4.38 exports this structure with eta and large elimination.
    # Also exercise a declaration that grants neither permission.
    for large in (True, False):
        for different in (True, False):
            doc = b.Library().need("Bool", "Nat", "Eq")
            doc.family("PolyBox", b.sort(b.U), [("mk", [lambda a: a])], [b.sort(b.U)], levels=["u"], large=large)
            doc.declare("axiom", "usePoly", b.every(b.sort(b.U), lambda a: b.call(b.const("PolyBox", b.U), a), body=lambda *_: b.NAT), levels=["u"], isUnsafe=False)
            def use(value):
                box = b.call(b.const("PolyBox.mk", b.ONE), b.BOOL, b.const("Bool." + value))
                return b.call(b.const("usePoly", b.ONE), b.BOOL, box)
            lhs, rhs = use("true" if different else "false"), use("false")
            doc.theorem("poly_box_u1", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
            label = f"prop_args: PolyBox.{{1}} large={large} different={different}"
            cases.append((label, make_320(doc), int(different), "different data constructors" if different else None))

    # 5. Positive: universe-polymorphic Prop family Eq.{u} instantiated at u=1 accepts distinct proofs.
    doc = b.Library().need("Bool", "Nat", "Eq")
    doc.declare("axiom", "useEq", b.every(b.sort(b.U), lambda a: a, lambda a, x: eq_type(b.U, a, x, x), body=lambda *_: b.NAT), levels=["u"], isUnsafe=False)
    doc.axiom("e1", eq_type(b.ONE, b.BOOL, b.const("Bool.true"), b.const("Bool.true")))
    doc.axiom("e2", eq_type(b.ONE, b.BOOL, b.const("Bool.true"), b.const("Bool.true")))
    lhs = b.call(b.const("useEq", b.ONE), b.BOOL, b.const("Bool.true"), b.const("e1"))
    rhs = b.call(b.const("useEq", b.ONE), b.BOOL, b.const("Bool.true"), b.const("e2"))
    doc.theorem("poly_eq_prop_pos", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: universe-polymorphic Eq.{1} (pos)", make_320(doc), 0, None))

    # 6. Positive: identity wrapper (autoParam style) wrapping a Prop accepts distinct proofs.
    doc = b.Library().need("Bool", "Nat", "True", "Eq")
    doc.define("myAuto", b.every(b.sort(b.U), b.BOOL, body=lambda *_: b.sort(b.U)),
               b.fun(b.sort(b.U), b.BOOL, body=lambda a, _: a), levels=["u"])
    doc.axiom("useAuto", b.every(b.PROP, lambda p: b.call(b.const("myAuto", b.ZERO), p, b.const("Bool.true")), body=lambda *_: b.NAT))
    doc.axiom("p1", b.TRUE)
    doc.axiom("p2", b.TRUE)
    lhs = b.call(b.const("useAuto"), b.TRUE, b.const("p1"))
    rhs = b.call(b.const("useAuto"), b.TRUE, b.const("p2"))
    doc.theorem("id_wrap_prop_pos", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: identity wrapper over Prop (pos)", make_320(doc), 0, None))

    # 7. Negative: identity wrapper applied to Prop itself (id Type Prop) takes a TYPE, NOT a proof!
    doc = b.Library().need("Nat", "True", "False", "Eq")
    doc.define("myId", b.every(b.sort(b.U), lambda a: a, body=lambda a, _: a),
               b.fun(b.sort(b.U), lambda a: a, body=lambda _, x: x), levels=["u"])
    doc.axiom("useIdProp", b.every(b.call(b.const("myId", b.up(b.ONE)), b.TYPE, b.PROP), body=lambda _: b.NAT))
    lhs = b.call(b.const("useIdProp"), b.TRUE)
    rhs = b.call(b.const("useIdProp"), b.FALSE)
    doc.theorem("id_wrap_type_prop_neg", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: id Type Prop argument True vs False (neg)", make_320(doc), 1, None))

    # 8. Negative: identity wrapper applied to predicate (Nat -> Prop) takes a predicate, NOT a proof!
    doc = b.Library().need("Nat", "True", "False", "Eq")
    doc.define("myId", b.every(b.sort(b.U), lambda a: a, body=lambda a, _: a),
               b.fun(b.sort(b.U), lambda a: a, body=lambda _, x: x), levels=["u"])
    pred_ty = b.arrow(b.NAT, b.PROP)
    doc.axiom("useIdPred", b.every(b.call(b.const("myId", b.up(b.ONE)), b.TYPE, pred_ty), body=lambda _: b.NAT))
    g1 = b.fun(b.NAT, body=lambda _: b.TRUE)
    g2 = b.fun(b.NAT, body=lambda _: b.FALSE)
    lhs = b.call(b.const("useIdPred"), g1)
    rhs = b.call(b.const("useIdPred"), g2)
    doc.theorem("id_wrap_partial_pred_neg", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: id Type (Nat -> Prop) predicate (neg)", make_320(doc), 1, None))

    # 9. Negative: over-applied identity wrapper returning Bool ((myId (Nat -> Type) (fun _ => Bool)) 0) MUST NOT be marked Prop.
    doc = b.Library().need("Nat", "Bool", "Eq")
    doc.define("myId", b.every(b.sort(b.U), lambda a: a, body=lambda a, _: a),
               b.fun(b.sort(b.U), lambda a: a, body=lambda _, x: x), levels=["u"])
    fn_ty = b.arrow(b.NAT, b.TYPE)
    dom = b.call(b.call(b.const("myId", b.up(b.ONE)), fn_ty, b.fun(b.NAT, body=lambda _: b.BOOL)), b.const("Nat.zero"))
    doc.axiom("useOverId", b.every(dom, body=lambda _: b.NAT))
    lhs = b.call(b.const("useOverId"), b.const("Bool.true"))
    rhs = b.call(b.const("useOverId"), b.const("Bool.false"))
    doc.theorem("id_wrap_overapplied_neg", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
    cases.append(("prop_args: over-applied id returning Bool (neg)", make_320(doc), 1, None))

    # 10. Positive: deep binder context (>64 binders, exercising READ_LIST full_ctx_support + shift_support_up).
    doc = b.Library().need("Nat", "True", "Eq")
    doc.axiom("useDeep", b.every(b.NAT, b.TRUE, body=lambda *_: b.NAT))
    doc.axiom("h1", b.TRUE)
    doc.axiom("h2", b.TRUE)
    depth = 68
    def wrap_ty(d, x0):
        if d == 0:
            lhs = b.call(b.const("useDeep"), x0, b.const("h1"))
            rhs = b.call(b.const("useDeep"), x0, b.const("h2"))
            return eq_type(b.ONE, b.NAT, lhs, rhs)
        return b.bind("pi", f"v{d}", b.NAT, lambda x: wrap_ty(d - 1, x0 if x0 is not None else x))
    def wrap_val(d, x0):
        if d == 0:
            rhs = b.call(b.const("useDeep"), x0, b.const("h2"))
            return eq_refl(b.ONE, b.NAT, rhs)
        return b.bind("lam", f"v{d}", b.NAT, lambda x: wrap_val(d - 1, x0 if x0 is not None else x))
    doc.theorem("deep_context_prop_irrel", wrap_ty(depth, None), wrap_val(depth, None))
    cases.append(("prop_args: deep binder context >64 binders READ_LIST (pos)", make_320(doc), 0, None))

    return cases


def add_acc(doc):
    acc = b.const("Acc", b.U)
    doc.family(
        "Acc", b.PROP,
        [("intro", [
            lambda a, r: a,
            lambda a, r, x: b.every(a, lambda y: b.call(r, y, x), body=lambda y, _: b.call(acc, a, r, y)),
        ], lambda a, r, x, h: [x])],
        [b.sort(b.U), lambda a: b.arrow(a, a, b.PROP)],
        [lambda a, r: a],
        levels=["u"],
    )


def acc_rec_bool(rel, minor_body, idx, major):
    acc = b.const("Acc", b.ONE)
    motive = b.fun(b.NAT, lambda x: b.call(acc, b.NAT, rel, x), body=lambda _x, _h: b.BOOL)
    minor = b.fun(
        b.NAT,
        lambda x: b.every(b.NAT, lambda y: b.call(rel, y, x), body=lambda y, _: b.call(acc, b.NAT, rel, y)),
        lambda x, _h: b.every(b.NAT, lambda y: b.call(rel, y, x), body=lambda _y, _: b.BOOL),
        body=minor_body,
    )
    return b.call(b.const("Acc.rec", b.ONE, b.ONE), b.NAT, rel, motive, minor, idx, major)


def build_recursive_prop_and_feature_controls():
    """Positive and negative separating controls for recursive vs index-determined
    single-constructor Prop elimination and 3.2.0 declared-feature validation.

    Enforces strong normalization and official Lean 4 semantics:
    - Recursive Prop eliminators (Acc.rec on axioms or open variables, including
      non-well-founded relations like Up y x := y = x + 1) MUST stay stuck and
      refuse explicitly (rc=1, never rc=4 work exhaustion).
    - Explicit Acc.intro constructors reduce cleanly (rc=0) and reject wrong
      branches (rc=1).
    - Non-recursive index-determined singleton Props (PointAt i) reduce by
      fibre-determined eta (rc=0) and reject wrong branches (rc=1).
    """
    cases = []
    z = b.const("Nat.zero")
    one = b.call(b.const("Nat.succ"), z)

    # 1. Negative (strong normalization): non-well-founded Acc.rec on a local variable
    #    (Up y x := y = x + 1, viaUp n a := Acc.rec (fun x _ ih => ih (x+1) rfl) n a)
    #    MUST refuse cleanly (rc=1), never diverge to rc=4 work limit.
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.define(
        "Up",
        b.arrow(b.NAT, b.NAT, b.PROP),
        b.fun(b.NAT, b.NAT, body=lambda y, x: eq_type(b.ONE, b.NAT, y, b.call(b.const("Nat.succ"), x))),
    )
    via_body = lambda x, _h, ih: b.call(
        ih, b.call(b.const("Nat.succ"), x), eq_refl(b.ONE, b.NAT, b.call(b.const("Nat.succ"), x))
    )
    goal = b.every(
        b.call(b.const("Acc", b.ONE), b.NAT, b.const("Up"), z),
        body=lambda a: eq_type(b.ONE, b.BOOL, acc_rec_bool(b.const("Up"), via_body, z, a), b.const("Bool.true")),
    )
    proof = b.fun(
        b.call(b.const("Acc", b.ONE), b.NAT, b.const("Up"), z),
        body=lambda _a: eq_refl(b.ONE, b.BOOL, b.const("Bool.true")),
    )
    doc.theorem("acc_endless_up_var_refused", goal, proof)
    cases.append(("rec_prop: endless Acc Up 0 variable refuses cleanly (neg)", make_310(doc, "4.37.1"), 1, "recursor blocked"))

    # 2 & 3. Negative (official Lean 4 parity): Acc.rec on an axiom major stays stuck (4.36 & 4.37.1).
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("aAcc", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), z))
    lhs = acc_rec_bool(b.const("rel"), lambda _x, _h, _ih: b.const("Bool.true"), z, b.const("aAcc"))
    doc.theorem("acc_axiom_stuck", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("rec_prop: Acc.rec axiom major stays stuck (4.36, neg)", make_310(doc, "4.36.0"), 1, "recursor blocked"))
    cases.append(("rec_prop: Acc.rec axiom major stays stuck (4.37.1, neg)", make_310(doc, "4.37.1"), 1, "recursor blocked"))

    # 4 & 5. Positive & negative pair: Acc.rec on an explicit Acc.intro constructor reduces cleanly.
    for label, rhs, expected_rc, reason in [
        ("rec_prop: Acc.rec on explicit Acc.intro reduces to Bool.true (pos)", b.const("Bool.true"), 0, None),
        ("rec_prop: Acc.rec on explicit Acc.intro rejects Bool.false (neg)", b.const("Bool.false"), 1, "different data constructors"),
    ]:
        doc = b.Library().need("Nat", "Bool", "Eq")
        add_acc(doc)
        doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
        doc.axiom(
            "hStep",
            b.every(b.NAT, lambda y: b.call(b.const("rel"), y, z),
                    body=lambda y, _: b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), y)),
        )
        ctor_major = b.call(b.const("Acc.intro", b.ONE), b.NAT, b.const("rel"), z, b.const("hStep"))
        lhs = acc_rec_bool(b.const("rel"), lambda _x, _h, _ih: b.const("Bool.true"), z, ctor_major)
        doc.theorem("acc_intro_check", eq_type(b.ONE, b.BOOL, lhs, rhs), eq_refl(b.ONE, b.BOOL, rhs))
        cases.append((label, make_310(doc, "4.37.1"), expected_rc, reason))

    # 6 & 7. Positive & negative pair: non-recursive index-determined singleton Prop PointAt i.
    for label, rhs, expected_rc, reason in [
        ("rec_prop: non-recursive index-determined PointAt axiom reduces (pos)", z, 0, None),
        ("rec_prop: non-recursive index-determined PointAt rejects wrong value (neg)", one, 1, "different data constructors"),
    ]:
        doc = b.Library().need("Nat", "Eq")
        doc.family("PointAt", b.PROP, [("at", [b.NAT], lambda i: [i])], [], [b.NAT])
        doc.axiom("hPA", b.call(b.const("PointAt"), z))
        motive = b.fun(b.NAT, lambda x: b.call(b.const("PointAt"), x), body=lambda _x, _h: b.NAT)
        minor = b.fun(b.NAT, body=lambda i: i)
        lhs = b.call(b.const("PointAt.rec", b.ONE), motive, minor, z, b.const("hPA"))
        doc.theorem("point_at_check", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
        cases.append((label, make_310(doc, "4.37.1"), expected_rc, reason))

    # 8. Negative (non-Prop recursive single-ctor Type): RecBox : Type | mk (f : Nat -> RecBox) : RecBox.
    doc = b.Library().need("Nat", "Bool", "Eq")
    doc.family("RecBox", b.TYPE, [("mk", [b.arrow(b.NAT, b.const("RecBox"))])])
    doc.axiom("aBox", b.const("RecBox"))
    motive = b.fun(b.const("RecBox"), body=lambda _: b.BOOL)
    minor = b.fun(b.arrow(b.NAT, b.const("RecBox")), b.arrow(b.NAT, b.BOOL), body=lambda _f, _ih: b.const("Bool.true"))
    lhs = b.call(b.const("RecBox.rec", b.ONE), motive, minor, b.const("aBox"))
    doc.theorem("nonprop_recbox_neg", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("rec_prop: non-Prop recursive single-ctor RecBox : Type (neg)", make_310(doc, "4.37.1"), 1, "recursor blocked"))

    # 9. Negative (wrong domain: mismatched parameter relation r1 vs r2).
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("r1", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("r2", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("aR1", b.call(b.const("Acc", b.ONE), b.NAT, b.const("r1"), z))
    lhs = acc_rec_bool(b.const("r2"), lambda _x, _h, _ih: b.const("Bool.true"), z, b.const("aR1"))
    doc.theorem("acc_wrong_rel_domain", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("rec_prop: Acc.rec wrong relation domain r1 vs r2 (neg)", make_310(doc, "4.37.1"), 1, None))

    # 10. Negative (wrong domain: mismatched index 1 vs 0).
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("aOne", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), one))
    lhs = acc_rec_bool(b.const("rel"), lambda _x, _h, _ih: b.const("Bool.true"), z, b.const("aOne"))
    doc.theorem("acc_wrong_index_domain", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("rec_prop: Acc.rec wrong index domain 1 vs 0 (neg)", make_310(doc, "4.37.1"), 1, None))

    # 11. Negative (2-constructor family with equal branches).
    doc = b.Library().need("Nat", "Bool", "True", "Eq")
    doc.family("TwoChoice", b.TYPE, [("a", [b.TRUE]), ("b", [b.TRUE])])
    doc.axiom("tc", b.const("TwoChoice"))
    motive = b.fun(b.const("TwoChoice"), body=lambda _: b.BOOL)
    br = b.fun(b.TRUE, body=lambda _: b.const("Bool.true"))
    lhs = b.call(b.const("TwoChoice.rec", b.ONE), motive, br, br, b.const("tc"))
    doc.theorem("two_ctor_neg", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("rec_prop: 2-constructor family with equal branches (neg)", make_310(doc, "4.37.1"), 1, "recursor blocked"))

    # 12. Negative (3.2.0 declared features): isImpredicative=true AND hasLargeElim=true MUST be refused explicitly.
    doc = b.Library().need("Eq")
    rows = [json.loads(l) for l in make_320(doc).decode().splitlines()]
    for row in rows:
        if "inductive" in row:
            for t in row["inductive"]["types"]:
                if t["name"] == doc.name("Eq"):
                    t["isImpredicative"] = True
                    t["hasLargeElim"] = True
    cases.append(("rec_prop: 3.2.0 isImpredicative && hasLargeElim refused (neg)", encode(rows), 1, "declared features"))

    return cases


def reconstruction_cases():
    """Each entry is blocked under ordinary reduction. The last field
    gives the reconstruction result with a checked field projection."""
    cases = []
    z = b.const("Nat.zero")
    one = b.call(b.const("Nat.succ"), z)

    # Positive (4.36 & 4.37.1): Acc.rec on an axiom major with constant Bool.true branch.
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("aAcc", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), z))
    lhs = acc_rec_bool(b.const("rel"), lambda _x, _h, _ih: b.const("Bool.true"), z, b.const("aAcc"))
    doc.theorem("acc_axiom_true", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("projected: Acc.rec axiom major -> Bool.true (4.36, pos)", make_310(doc, "4.36.0"), 0))
    cases.append(("projected: Acc.rec axiom major -> Bool.true (4.37.1, pos)", make_310(doc, "4.37.1"), 0))

    # Positive: Acc.rec on a local variable major inside binders (non-empty context g).
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    goal = b.every(b.NAT, lambda x: b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), x),
                   body=lambda x, a: eq_type(b.ONE, b.BOOL, acc_rec_bool(b.const("rel"), lambda *_: b.const("Bool.true"), x, a), b.const("Bool.true")))
    proof = b.fun(b.NAT, lambda x: b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), x),
                  body=lambda _x, _a: eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    doc.theorem("acc_local_var_true", goal, proof)
    cases.append(("projected: Acc.rec local variable under binders (pos)", make_310(doc, "4.37.1"), 0))

    # Positive: Two-step well-founded Acc.rec invoking ih on projected premise (1 -> 0 -> Bool.true).
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("hlt", b.every(b.NAT, body=lambda n: b.call(b.const("rel"), n, b.call(b.const("Nat.succ"), n))))
    doc.axiom("a1", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), one))
    ih_ty = lambda k: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, k), body=lambda _y, _: b.BOOL)
    nat_motive = b.fun(b.NAT, body=lambda k: b.arrow(ih_ty(k), b.BOOL))
    nat_zero_br = b.fun(ih_ty(z), body=lambda _f: b.const("Bool.true"))
    nat_succ_br = b.fun(
        b.NAT,
        lambda n: b.arrow(ih_ty(n), b.BOOL),
        lambda n, _acc: ih_ty(b.call(b.const("Nat.succ"), n)),
        body=lambda n, _acc, f: b.call(f, n, b.call(b.const("hlt"), n)),
    )
    lhs = acc_rec_bool(
        b.const("rel"),
        lambda x, _h, ih: b.call(b.const("Nat.rec", b.ONE), nat_motive, nat_zero_br, nat_succ_br, x, ih),
        one, b.const("a1"),
    )
    doc.theorem("acc_two_step_wf", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("projected: Acc.rec 2-step well-founded via projected ih (pos)", make_310(doc, "4.37.1"), 0))

    # Negative (wrong branch): Acc.rec returning Bool.false MUST refuse against Bool.true.
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("aAcc", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), z))
    lhs = acc_rec_bool(b.const("rel"), lambda _x, _h, _ih: b.const("Bool.false"), z, b.const("aAcc"))
    doc.theorem("acc_wrong_branch", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("projected: Acc.rec wrong branch Bool.false vs Bool.true (neg)", make_310(doc, "4.37.1"), 1))

    # Negative (stuck branch): Acc.rec returning rigid axiom f x MUST refuse against Bool.true.
    doc = b.Library().need("Nat", "Bool", "Eq")
    add_acc(doc)
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    doc.axiom("f", b.arrow(b.NAT, b.BOOL))
    doc.axiom("aAcc", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), z))
    lhs = acc_rec_bool(b.const("rel"), lambda x, _h, _ih: b.call(b.const("f"), x), z, b.const("aAcc"))
    doc.theorem("acc_stuck_branch", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("projected: Acc.rec stuck axiom branch f 0 vs Bool.true (neg)", make_310(doc, "4.37.1"), 1))

    # Same-proposition separating pair: IsZero : Nat -> Prop | mk (h : True) : IsZero 0.
    #    - Matching index (a0 : IsZero 0) -> candidate IsZero.mk proj : IsZero 0 agrees -> ACCEPTS!
    #    - Mismatched index (an : IsZero n for axiom n) -> IsZero 0 != IsZero n -> REFUSES!
    for label, idx_term, expected_rc in [
        ("projected: IsZero matching proposition IsZero 0 (pos)", z, 0),
        ("projected: IsZero mismatched proposition IsZero n vs IsZero 0 (neg)", b.const("nAx"), 1),
    ]:
        doc = b.Library().need("Nat", "Bool", "True", "Eq")
        doc.family("IsZero", b.PROP, [("mk", [b.TRUE], lambda _h: [z])], [], [b.NAT])
        doc.axiom("nAx", b.NAT)
        doc.axiom("hIZ", b.call(b.const("IsZero"), idx_term))
        motive = b.fun(b.NAT, lambda x: b.call(b.const("IsZero"), x), body=lambda _x, _h: b.BOOL)
        minor = b.fun(b.TRUE, body=lambda _h: b.const("Bool.true"))
        lhs = b.call(b.const("IsZero.rec", b.ONE), motive, minor, idx_term, b.const("hIZ"))
        doc.theorem("iszero_check", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
        cases.append((label, make_310(doc, "4.37.1"), expected_rc))

    # Index-computing positive & negative pair: Acc.rec returning Nat.succ x at x = 0 gives 1 (pos), NOT 0 (neg).
    for label, rhs, expected_rc in [
        ("projected: Acc.rec computes Nat.succ x at 0 = 1 (pos)", one, 0),
        ("projected: Acc.rec computes Nat.succ x at 0 != 0 (neg)", z, 1),
    ]:
        doc = b.Library().need("Nat", "Eq")
        add_acc(doc)
        doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
        doc.axiom("aAcc", b.call(b.const("Acc", b.ONE), b.NAT, b.const("rel"), z))
        acc = b.const("Acc", b.ONE)
        motive = b.fun(b.NAT, lambda x: b.call(acc, b.NAT, b.const("rel"), x), body=lambda _x, _h: b.NAT)
        minor = b.fun(
            b.NAT,
            lambda x: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, x), body=lambda y, _: b.call(acc, b.NAT, b.const("rel"), y)),
            lambda x, _h: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, x), body=lambda _y, _: b.NAT),
            body=lambda x, _h, _ih: b.call(b.const("Nat.succ"), x),
        )
        lhs = b.call(b.const("Acc.rec", b.ONE, b.ONE), b.NAT, b.const("rel"), motive, minor, z, b.const("aAcc"))
        doc.theorem("acc_index_val", eq_type(b.ONE, b.NAT, lhs, rhs), eq_refl(b.ONE, b.NAT, rhs))
        cases.append((label, make_310(doc, "4.37.1"), expected_rc))

    # Positive (multi-field Prop): recursive Prop with 2 Prop fields (one non-recursive + one recursive).
    doc = b.Library().need("Nat", "Bool", "True", "Eq")
    doc.axiom("rel", b.arrow(b.NAT, b.NAT, b.PROP))
    acc2 = b.const("Acc2")
    doc.family(
        "Acc2", b.PROP,
        [("intro", [
            b.NAT,
            b.TRUE,
            lambda x, _t: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, x), body=lambda y, _: b.call(acc2, y)),
        ], lambda x, _t, _h: [x])],
        [], [b.NAT],
    )
    doc.axiom("aAcc2", b.call(acc2, z))
    motive = b.fun(b.NAT, lambda x: b.call(acc2, x), body=lambda _x, _h: b.BOOL)
    minor = b.fun(
        b.NAT, b.TRUE,
        lambda x, _t: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, x), body=lambda y, _: b.call(acc2, y)),
        lambda x, _t, _h: b.every(b.NAT, lambda y: b.call(b.const("rel"), y, x), body=lambda _y, _: b.BOOL),
        body=lambda _x, _t, _h, _ih: b.const("Bool.true"),
    )
    lhs = b.call(b.const("Acc2.rec", b.ONE), motive, minor, z, b.const("aAcc2"))
    doc.theorem("acc2_multi_prop_fields", eq_type(b.ONE, b.BOOL, lhs, b.const("Bool.true")), eq_refl(b.ONE, b.BOOL, b.const("Bool.true")))
    cases.append(("projected: Acc2 multi-field Prop inductive (pos)", make_310(doc, "4.37.1"), 0))

    return cases


def let_assignment_controls():
    """A definition can be ill typed even when its value is erased by reduction."""
    zero, one = b.number(0), b.number(1)
    identity = b.fun(b.NAT, body=lambda k: k)
    proof = eq_refl(b.ONE, b.NAT, zero)

    def assignment(k, result):
        ty = eq_type(b.ONE, b.NAT, k, zero)
        return b.let(ty, proof, lambda _: result)

    for correct, index in ((True, zero), (False, one)):
        for position, term in (
            ('value', b.call(identity, assignment(index, zero))),
            ('annotation', b.let(assignment(index, b.NAT), zero, lambda x: x)),
            ('body', b.let(b.NAT, index, lambda x: assignment(x, zero))),
        ):
            for in_statement in (True, False):
                doc = b.Library().need('Nat', 'Eq')
                goal = eq_type(b.ONE, b.NAT, term if in_statement else zero, zero)
                witness = proof if in_statement else eq_refl(b.ONE, b.NAT, term)
                doc.theorem('nested', goal, witness)
                source = 'statement' if in_statement else 'witness'
                yield f'let in {source}, {position}, valid={correct}', make_310(doc, '4.37.1'), int(not correct), None


def nested_proposition_controls():
    """An older small recursor may copy And's constructors, without gaining K or large elimination."""
    for container in ('And', 'Or'):
        for sides in ((True, False), (False, True), (True, True)):
            for leaf in (False, True):
                doc = b.Library().need(container, 'True')
                field = b.call(b.const(container), *(b.const('T') if rec else b.TRUE for rec in sides))
                constructors = [('leaf', [])] if leaf else []
                doc.family('T', b.PROP, constructors + [('node', [field])])
                data = doc.encode()
                label = f'nested {container} {sides} with leaf {leaf}'
                yield label, data, 0, None
                if (container, sides, leaf) != ('And', (True, False), False):
                    continue
                for fault in ('K', 'minor count', 'equation', 'recursor type'):
                    rows = list(map(json.loads, data.splitlines()))
                    block = rows[-1]['inductive']
                    main, auxiliary = block['recs']
                    if fault == 'K':
                        main['k'] = True
                    elif fault == 'minor count':
                        auxiliary['numMinors'] += 1
                    elif fault == 'equation':
                        auxiliary['rules'][0]['rhs'] = block['ctors'][0]['type']
                    else:
                        auxiliary['type'] = block['types'][0]['type']
                    yield f'{label}, altered {fault}', encode(rows), 1, None


def product_endpoint_controls():
    """Issue a false witness for a true equation, then change the statement alone.

    A natural product can be zero or equal its first factor. A declaration
    named Nat.mul may also have an entirely different definition. Each case
    is asked directly so that ordinary admission cannot hide a false alarm.
    """
    def iterate(initial, step, n):
        return b.call(b.const('Nat.rec', b.ONE), b.fun(b.NAT, body=lambda _: b.NAT),
                      initial, b.fun(b.NAT, b.NAT, body=step), n)

    def multiply(x, y):
        return iterate(b.const('Nat.zero'), lambda _, p: b.call(b.const('Nat.add'), p, x), y)

    for name, initial, a, n, result, changed_mul, valid in (
            ('base', 1, 0, 1, 1, False, True),
            ('zero-product', 0, 2, 7, 0, False, True),
            ('positive-factor', 1, 3, 7, 6, False, False),
            ('theorem', 1, 6, 6, 720, False, True),
            ('equal-bound', 1, 2, 2, 2, False, True),
            ('other-product', 1, 1, 7, 1, True, True),
            ('large-factor', 1, 6, 2**64 + 6, 720, False, False),
            ('large-statement', 1, 2**64 + 6, 6, 720, False, False),
    ):
        d = b.Library().need('Nat', 'Eq')
        binary = b.arrow(b.NAT, b.NAT, b.NAT)
        d.define('Nat.add', binary, b.fun(b.NAT, b.NAT, body=lambda x, y: iterate(
            x, lambda _, z: b.call(b.const('Nat.succ'), z), y)))
        d.define('Nat.mul', binary, b.fun(b.NAT, b.NAT, body=(lambda _, y: y) if changed_mul else multiply))

        def f(k):
            return iterate(b.numeral(initial), lambda i, p: b.call(
                b.const('Nat.mul'), b.call(b.const('Nat.succ'), i), p), b.numeral(k))

        d.theorem('example', b.call(b.const('Eq', b.ONE), b.NAT, f(a), b.numeral(result)),
                  b.call(b.const('Eq.refl', b.ONE), b.NAT, f(n)))
        yield name, d.encode(), valid


def check_product_endpoints(cetta, program):
    root = ROOT / 'tests/lean/computed_kernel'
    controls = list(product_endpoint_controls())
    with tempfile.TemporaryDirectory() as temp:
        for label, data, valid in controls:
            path = Path(temp) / (label + '.ndjson')
            path.write_bytes(data)
            probe = subprocess.run(
                [cetta, '--no-results', '--lang', 'petta', 'check_diagnosis.metta',
                 program, cetta, path, 'endpoints'],
                cwd=root, capture_output=True, timeout=60, text=True, check=True)
            goal = '(Stated 5)' if valid else f'(Refused 4 {len(data.splitlines())} WitnessMismatch)'
            if probe.stdout.strip() != f'(Probed 5 (deferred 0) {goal})':
                raise AssertionError((label, goal, probe.stdout, probe.stderr))
            check_transform(cetta, program, label, data, int(not valid))
    print(f'PASS: {len(controls)} direct and ordinary product comparisons')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("lcf_audit", type=Path, nargs="?")
    parser.add_argument("--gslt", type=Path, metavar="PROGRAM")
    parser.add_argument("--reconstruct", type=Path, metavar="PROGRAM")
    args = parser.parse_args()
    cetta = args.cetta.resolve()
    if args.gslt:
        check_product_endpoints(cetta, args.gslt.resolve())
    cases = build_neutral_controls() + build_prop_args_controls() + build_recursive_prop_and_feature_controls()
    cases.extend(nested_proposition_controls())
    cases.extend(let_assignment_controls())
    projected = reconstruction_cases()
    cases.extend((label, data, 1, "recursor blocked") for label, data, _ in projected)
    if len({data for _, data, _, _ in cases}) != len(cases):
        raise AssertionError("duplicate export")
    for label, data, rc, reason in cases:
        check_case(cetta, label, data, rc, reason, lcf_audit=args.lcf_audit)
        if args.gslt:
            check_transform(cetta, args.gslt.resolve(), label, data, rc)
    if args.reconstruct:
        for label, data, expected in projected:
            check_transform(cetta, args.reconstruct.resolve(), label, data, expected)
        print(f"PASS: {len(projected)} optional proof reconstruction controls")
    print(f"PASS: {len(cases)} neutral-obstruction, prop_args, and recursive-prop controls" +
          (" (+ LCF audit)" if args.lcf_audit else "") + (" (+ Transform)" if args.gslt else ""))


if __name__ == "__main__":
    main()
