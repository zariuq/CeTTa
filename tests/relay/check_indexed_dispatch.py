"""Verify examples/relay/indexed_dispatch.metta, inline-IndG pair contract, and negative controls."""
import argparse
from pathlib import Path
from transport_support import (ROOT, S, check, explicit_j_lift, measure_cmd, parse_row,
                               parse_sexprs, run, subst_free)

EXAMPLE = ROOT / "examples/relay/indexed_dispatch.metta"

RESERVED_BINDERS = frozenset({
    "Has", "Pi", "Sigma", "Id", "Refl", "fn", "Nat", "zero", "succ",
    "Sort", "Bool", "True", "False", "Dispatch", "done", "step",
    "IndG", "Params", "Cases", "Case", "Indices", "App", "J",
    "Ref", "Ann", "Code", "Unquote", "CodeApp", "quote", "Lam", "idx",
})

DISALLOWED_CLIENT_FORMS = frozenset({
    "import!", "import-as!", "add-atom", "Definition", "Opaque", "Ref",
})


def example_header():
    marker = "; 1. Family induction shape"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)[0]


def contains_any_symbol(expr, disallowed):
    if isinstance(expr, S):
        return expr.text if expr.text in disallowed else None
    if isinstance(expr, tuple):
        for part in expr:
            hit = contains_any_symbol(part, disallowed)
            if hit is not None:
                return hit
    return None


def unwrap_bare_lambdas(expr, count, context, forbidden):
    names = []
    seen = set(forbidden)
    cur = expr
    for i in range(count):
        check(isinstance(cur, tuple) and len(cur) == 3 and cur[0] == S("fn") and isinstance(cur[1], S),
              f"{context}: binder #{i + 1} must be a bare lambda (fn x body), got {cur!r}")
        name = cur[1].text
        check(name not in RESERVED_BINDERS,
              f"{context}: binder {name!r} must not shadow reserved keyword")
        check(name not in seen, f"{context}: binder {name!r} shadows outer/duplicate name")
        names.append(name)
        seen.add(name)
        cur = cur[2]
    return names, cur


def audit_method_body(expr, allowed):
    """Audit a first-order Nat method body and return the set of referenced bound names."""
    if isinstance(expr, S):
        if expr.text == "zero":
            return set()
        check(expr.text in allowed,
              f"disallowed symbol {expr.text!r} in method body (allowed={sorted(allowed)})")
        return {expr.text}
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S),
          f"unexpected node {expr!r} in method body")
    head = expr[0].text
    if head == "succ":
        check(len(expr) == 2, f"unexpected succ arity: {expr!r}")
        return audit_method_body(expr[1], allowed)
    if head == "App":
        check(len(expr) == 3, f"unexpected App arity: {expr!r}")
        return audit_method_body(expr[1], allowed) | audit_method_body(expr[2], allowed)
    raise AssertionError(f"disallowed form {head!r} in method body: {expr!r}")


def audit_nat_expr(expr, nat_bound):
    if isinstance(expr, S):
        check(expr.text == "zero" or expr.text in nat_bound,
              f"disallowed Nat term symbol {expr.text!r} (nat_bound={sorted(nat_bound)})")
        return
    check(isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"),
          f"unexpected Nat expression in scrutinee: {expr!r}")
    audit_nat_expr(expr[1], nat_bound)


def audit_scrutinee(expr, nat_bound, param_sym, index_sym):
    """Verify every constructor in scrutinee uses exact param/index and returns step depth count."""
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S),
          f"expected Dispatch constructor in scrutinee, got {expr!r}")
    head = expr[0].text
    if head == "done":
        check(len(expr) == 4, f"done arity mismatch: {expr!r}")
        check(expr[1] == param_sym, f"done param must be {param_sym!r}, got {expr[1]!r}")
        check(expr[2] == index_sym, f"done index must be {index_sym!r}, got {expr[2]!r}")
        audit_nat_expr(expr[3], nat_bound)
        return 0
    if head == "step":
        check(len(expr) == 5, f"step arity mismatch: {expr!r}")
        check(expr[1] == param_sym, f"step param must be {param_sym!r}, got {expr[1]!r}")
        check(expr[2] == index_sym, f"step index must be {index_sym!r}, got {expr[2]!r}")
        audit_nat_expr(expr[3], nat_bound)
        child = expr[4]
        check(isinstance(child, tuple) and len(child) == 4 and child[0] == S("fn")
              and isinstance(child[1], S) and child[2] == S("Nat"),
              f"step child must be explicit (fn x Nat body), got {child!r}")
        binder = child[1].text
        check(binder not in RESERVED_BINDERS, f"step binder {binder!r} shadows reserved keyword")
        check(binder not in nat_bound and binder != index_sym.text,
              f"step binder {binder!r} shadows outer binder")
        return 1 + audit_scrutinee(child[3], nat_bound | {binder}, param_sym, index_sym)
    raise AssertionError(f"disallowed constructor {head!r} in scrutinee: {expr!r}")


def verify_surface_contract():
    forms = parse_sexprs(EXAMPLE.read_text(), source=str(EXAMPLE))

    # 1. Confirm client purity: only Dispatch (Inductive 1 ...) declared, no extra names/imports/Refs.
    for form in forms:
        hit = contains_any_symbol(form, DISALLOWED_CLIENT_FORMS)
        check(hit is None, f"disallowed client form {hit!r} in {EXAMPLE}")
    math_decls = [
        form for form in forms
        if isinstance(form, tuple) and len(form) == 3 and form[0] == S(":") and isinstance(form[1], S)
    ]
    check(len(math_decls) == 1 and math_decls[0][1] == S("Dispatch"),
          f"client must declare only Dispatch (no extra names), got {[d[1].text for d in math_decls]}")
    decl_body = math_decls[0][2]
    check(isinstance(decl_body, tuple) and len(decl_body) >= 4
          and decl_body[0] == S("Inductive") and decl_body[1] == 1,
          f"Dispatch must be declared with (Inductive 1 ...), got {decl_body!r}")

    # 2. Extract exact &src and &dst quoted Has pairs.
    pairs = {}
    for form in forms:
        if not (isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S)):
            continue
        name = form[1].text
        if name not in ("&src", "&dst"):
            continue
        quoted = form[2]
        check(isinstance(quoted, tuple) and len(quoted) == 2 and quoted[0] == S("quote"),
              f"{name} must bind a quoted (Has term type) pair")
        pair = quoted[1]
        check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Has"),
              f"{name} must bind (Has term type), got {pair!r}")
        check(name not in pairs, f"duplicate binding {name}")
        pairs[name] = pair
    check(set(pairs) == {"&src", "&dst"}, f"expected &src and &dst bindings, got {sorted(pairs)}")

    id0 = (S("Id"), (S("Sort"), 0), S("Nat"), S("Nat"))
    _hs, src_term, src_ty = pairs["&src"]
    _hd, dst_term, dst_ty = pairs["&dst"]

    # 3. Audit &src: typed binder p : Id (Sort 0) Nat Nat, inline IndG, bare motive & methods, Nat result.
    check(isinstance(src_term, tuple) and len(src_term) == 4 and src_term[0] == S("fn")
          and isinstance(src_term[1], S) and src_term[2] == id0,
          f"&src term must abstract p : Id (Sort 0) Nat Nat, got {src_term!r}")
    p_sym = src_term[1]
    check(p_sym.text not in RESERVED_BINDERS, f"outer binder {p_sym.text!r} must not shadow reserved keyword")
    check(src_ty == (S("Pi"), p_sym, id0, S("Nat")),
          f"&src type must be (Pi {p_sym.text} (Id (Sort 0) Nat Nat) Nat), got {src_ty!r}")

    indg = src_term[3]
    check(isinstance(indg, tuple) and len(indg) == 7 and indg[0] == S("IndG") and indg[1] == S("Dispatch"),
          f"&src body must be inline (IndG Dispatch ...), got {indg!r}")
    params, motive, cases, indices, scrutinee = indg[2], indg[3], indg[4], indg[5], indg[6]
    check(params == (S("Params"), S("Nat")), f"expected (Params Nat), got {params!r}")

    # Small constant motive returning Nat with simple bare lambdas (not shadowing p).
    _m_vars, m_body = unwrap_bare_lambdas(motive, 2, "motive", {p_sym.text})
    check(m_body == S("Nat"), f"motive must be constant Nat, got {m_body!r}")

    # Simple bare method lambdas for done and step, genuinely using payload and recursive ih/key.
    check(isinstance(cases, tuple) and len(cases) == 3 and cases[0] == S("Cases"),
          f"expected (Cases done step), got {cases!r}")
    c_done, c_step = cases[1], cases[2]
    check(isinstance(c_done, tuple) and len(c_done) == 3 and c_done[0] == S("Case") and c_done[1] == S("done"),
          f"expected Case done, got {c_done!r}")
    done_vars, done_body = unwrap_bare_lambdas(c_done[2], 2, "Case done", {p_sym.text})
    done_used = audit_method_body(done_body, frozenset({done_vars[1]}))
    check(done_vars[1] in done_used, f"Case done must use result payload {done_vars[1]!r}")

    check(isinstance(c_step, tuple) and len(c_step) == 3 and c_step[0] == S("Case") and c_step[1] == S("step"),
          f"expected Case step, got {c_step!r}")
    step_vars, step_body = unwrap_bare_lambdas(c_step[2], 4, "Case step", {p_sym.text})
    step_used = audit_method_body(step_body, frozenset({step_vars[1], step_vars[3]}))
    check(step_vars[3] in step_used and step_vars[1] in step_used,
          f"Case step must apply recursive ih {step_vars[3]!r} to key {step_vars[1]!r}")

    # Index consumed at w=p, every scrutinee constructor built at (Nat, p), and at least one step layer.
    check(indices == (S("Indices"), p_sym), f"inline IndG must consume at (Indices {p_sym.text}), got {indices!r}")
    steps = audit_scrutinee(scrutinee, frozenset(), S("Nat"), p_sym)
    check(steps >= 1, f"scrutinee must contain at least one recursive step node, got {steps}")

    # 4. Audit &dst matches the exact explicit-J lift of &src (with capture check).
    expected_dst_term = (S("fn"), p_sym, id0, subst_free(indg, p_sym.text, explicit_j_lift(p_sym)))
    check(dst_term == expected_dst_term, "&dst term does not match exact explicit-J lift of &src")
    check(dst_ty == src_ty, f"&dst type must match &src type, got {dst_ty!r}")


def verify_example(binary):
    rows = run(binary, EXAMPLE)
    records = [parse_row(r) for r in rows]
    check(len(records) == 3, f"expected 3 summary rows, got {len(records)}: {records}")

    four = (S("succ"), (S("succ"), (S("succ"), (S("succ"), S("zero")))))
    pairs_row, refl_row, negatives_row = records

    check(pairs_row == (
        S("DispatchPairs"),
        (S("InductionHead"), S("Induction")),
        (S("CheckSrc"), S("Checked")),
        (S("CheckDst"), S("Checked")),
        (S("OpenSrcNorm"), 4),
        (S("OpenDstNorm"), 4),
        (S("OpenDefEq"), S("Equal")),
    ), f"unexpected DispatchPairs row: {pairs_row}")

    check(refl_row == (
        S("ReflReduction"),
        (S("KernelSrc"), four),
        (S("KernelDst"), four),
        (S("KernelDefEq"), S("Equal")),
        (S("LiveAgree"), S("True"), four),
    ), f"unexpected ReflReduction row: {refl_row}")

    check(negatives_row == (
        S("Negatives"),
        (S("ShiftedChildImplicit"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedChildExact"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedIndexImplicit"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongChildDomain"), (S("Rejected"), S("domain"))),
        (S("WrongParamScrutinee"), (S("Rejected"), S("type-mismatch"))),
        (S("LargeIndexRefused"), (S("Rejected"), S("type-mismatch"))),
    ), f"unexpected Negatives row: {negatives_row}")


def verify_adversarial(binary):
    header = example_header()

    # 1. Confirm Sort 2 is minimal for Dispatch (Sort 0 and Sort 1 rejected with InvalidSignature large-field).
    for level in (0, 1):
        decl = f"""
(: SmallDispatch (Inductive 1
  (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat) (Sort {level})))
  (Constructors
    (sdone (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat) (Pi result A (SmallDispatch A w)))))
    (sstep (Pi A (Sort 0) (Pi w (Id (Sort 1) Nat Nat)
      (Pi key Nat (Pi branch (Pi input Nat (SmallDispatch A w)) (SmallDispatch A w)))))))))
!(type:check (sdone Nat (Refl Nat) zero) (SmallDispatch Nat (Refl Nat)))
"""
        out = [parse_row(r) for r in run(binary, decl)]
        check(out == [(S("InvalidSignature"), S("SmallDispatch"), S("large-field"))],
              f"expected InvalidSignature large-field at Sort {level}, got {out}")

    # 2. Descriptor, 1-to-1 single-edit positive controls + target inhabitance, parametric Bool dispatch,
    #    probe-mutation sensitivity, and neutral IndG under Sort 1, implicit Sort 0, and explicit J.
    adversarial = header + """
(= (head-of $site)
  (case (scope:view (body-site $site))
    (((Children $parts) (scope:view (car-atom $parts))) ($other $other))))

!(let* (((Induction Dispatch $desc) (type:induction Dispatch))
        ((Has $s $ts) &src)
        ($dst-mut (quote (fn p (Id (Sort 0) Nat Nat)
          (IndG Dispatch (Params Nat) (fn u (fn d Nat))
            (Cases
              (Case done (fn u (fn res res)))
              (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
            (Indices
              (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))
            (step Nat
              (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
              zero
              (fn k Nat
                (step Nat
                  (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                  (succ k)
                  (fn m Nat
                    (done Nat
                      (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
                      m)))))))))
        ((Preserved $v-neutral-w) (recheck-at
          (quote (fn w (Id (Sort 1) Nat Nat) (fn d (Dispatch Nat w)
            (IndG Dispatch (Params Nat) (fn u (fn tr Nat))
              (Cases
                (Case done (fn u (fn res res)))
                (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
              (Indices w) d))))
          (quote (Pi w (Id (Sort 1) Nat Nat) (Pi d (Dispatch Nat w) Nat)))))
        ((Preserved $v-neutral-p) (recheck-at
          (quote (fn p (Id (Sort 0) Nat Nat) (fn d (Dispatch Nat p)
            (IndG Dispatch (Params Nat) (fn u (fn tr Nat))
              (Cases
                (Case done (fn u (fn res res)))
                (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
              (Indices p) d))))
          (quote (Pi p (Id (Sort 0) Nat Nat) (Pi d (Dispatch Nat p) Nat)))))
        ((Preserved $v-neutral-j) (recheck-at
          (quote (fn p (Id (Sort 0) Nat Nat)
            (fn d (Dispatch Nat (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))
              (IndG Dispatch (Params Nat) (fn u (fn tr Nat))
                (Cases
                  (Case done (fn u (fn res res)))
                  (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
                (Indices (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))
                d))))
          (quote (Pi p (Id (Sort 0) Nat Nat)
            (Pi d (Dispatch Nat (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))
              Nat))))))
   (Adversarial
     (DoneFields (index-atom (index-atom (index-atom $desc 3) 1) 2))
     (StepFields (index-atom (index-atom (index-atom $desc 3) 2) 2))
     (SingleEditPositives
       (PosShiftedChildImplicit (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (step Nat p zero (fn k Nat (done Nat p k))))))
         (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) Nat)))))
       (PosShiftedChildExact (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (step Nat p zero (fn k Nat (done Nat p k))))))
         (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) Nat)))))
       (PosShiftedIndexImplicit (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (step Nat p zero (fn k Nat (done Nat p k))))))
         (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) Nat)))))
       (PosWrongChildDomain (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (step Nat p zero (fn b Nat (done Nat p zero)))))
         (Pi p (Id (Sort 0) Nat Nat) Nat))))
       (PosWrongParamScrutinee (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res zero)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (done Nat p zero)))
         (Pi p (Id (Sort 0) Nat Nat) Nat))))
       (PosLargeIndexLevel (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices p) (done Nat p zero)))
         (Pi p (Id (Sort 1) Nat Nat) Nat))))
       (LargeIndexTargetInhabited (verdict (type:check
         (fn p (Id (Sort 2) Nat Nat)
           (IndG Dispatch (Params Nat) (fn u (fn d Nat))
             (Cases (Case done (fn u (fn res res)))
                    (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
             (Indices (Refl Nat)) (done Nat (Refl Nat) zero)))
         (Pi p (Id (Sort 2) Nat Nat) Nat)))))
     (BoolDispatchStep (recheck-at
       (quote (fn p (Id (Sort 0) Nat Nat)
         (IndG Dispatch (Params Bool) (fn u (fn d Nat))
           (Cases (Case done (fn u (fn res zero)))
                  (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
           (Indices p) (step Bool p zero (fn k Nat (done Bool p True))))))
       (quote (Pi p (Id (Sort 0) Nat Nat) Nat))))
     (MutatedProbeEq
       (verdict (type:equal $ts $s $dst-mut))
       (verdict (type:equal Nat (App (Ann $ts $s) (Refl Nat)) (App (Ann $ts $dst-mut) (Refl Nat)))))
     (NeutralHeads
       (head-of (Contextual 0 $v-neutral-w))
       (head-of (Contextual 0 $v-neutral-p))
       (head-of (Contextual 0 $v-neutral-j)))))
"""
    rows = [parse_row(r) for r in run(binary, adversarial)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    adv = rows[0]
    one = (S("succ"), S("zero"))
    indg_leaf = (S("Leaf"), S("IndG"))
    check(adv == (
        S("Adversarial"),
        (S("DoneFields"), (S("Fields"), S("Data"), S("Data"))),
        (S("StepFields"), (S("Fields"), S("Data"), S("Data"), (S("Each"), S("Child")))),
        (S("SingleEditPositives"),
         (S("PosShiftedChildImplicit"), S("Checked")),
         (S("PosShiftedChildExact"), S("Checked")),
         (S("PosShiftedIndexImplicit"), S("Checked")),
         (S("PosWrongChildDomain"), S("Checked")),
         (S("PosWrongParamScrutinee"), S("Checked")),
         (S("PosLargeIndexLevel"), S("Checked")),
         (S("LargeIndexTargetInhabited"), S("Checked"))),
        (S("BoolDispatchStep"), (S("Preserved"), (S("Lam"), (S("Id"), (S("Sort"), 0), S("Nat"), S("Nat")), one))),
        (S("MutatedProbeEq"), (S("Rejected"), S("not-convertible")), (S("Rejected"), S("not-convertible"))),
        (S("NeutralHeads"), indg_leaf, indg_leaf, indg_leaf),
    ), f"unexpected Adversarial result: {adv}")


def run_comparison(binary, runs):
    bench_header = example_header() + "\n!(bind! &zero (quote (Has zero Nat)))\n"
    check_base, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         bench_header + "\n!(let (Has $t $ty) &zero (verdict (type:check $t $ty)))\n"],
        runs, ["[Checked]"],
    )
    print(f"\n=== TYPE:CHECK COST COMPARISON (median of {runs} runs; check-zero admit={check_base/1e6:.2f}M) ===")
    print(f"  {'case':22s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, expr in [
        ("src_inline_check", "!(let (Has $t $ty) &src (verdict (type:check $t $ty)))"),
        ("dst_explicit_j_check", "!(let (Has $t $ty) &dst (verdict (type:check $t $ty)))"),
    ]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", bench_header + "\n" + expr + "\n"],
            runs, ["[Checked]"],
        )
        print(f"  {label:22s} {ins/1e6:9.2f} {(ins-check_base)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    recheck_base, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         bench_header + "\n!(let (Has $t $ty) &zero (car-atom (recheck-at $t $ty)))\n"],
        runs, ["[Preserved]"],
    )
    print(f"\n=== RECHECK-AT COST COMPARISON (median of {runs} runs; recheck-zero admit={recheck_base/1e6:.2f}M) ===")
    print(f"  {'case':22s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, expr in [
        ("src_inline_recheck", "!(let (Has $t $ty) &src (car-atom (recheck-at $t $ty)))"),
        ("dst_explicit_j_recheck", "!(let (Has $t $ty) &dst (car-atom (recheck-at $t $ty)))"),
    ]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", bench_header + "\n" + expr + "\n"],
            runs, ["[Preserved]"],
        )
        print(f"  {label:22s} {ins/1e6:9.2f} {(ins-recheck_base)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n  indexed_dispatch.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ins/1e6:.2f}M ins | {rss/1024:.1f} MiB RSS | {dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface_contract()
    verify_example(binary)
    verify_adversarial(binary)
    print("PASS: indexed_dispatch example, inline-IndG contract, reflexivity reduction & negative controls")
    if args.bench:
        run_comparison(binary, args.runs)


if __name__ == "__main__":
    main()
