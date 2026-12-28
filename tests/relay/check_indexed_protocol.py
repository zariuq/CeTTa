"""Verify examples/relay/indexed_protocol.metta, source-fragment constraints, and negative controls."""
import argparse
from pathlib import Path

from transport_support import (ROOT, S, check, explicit_j_lift, measure_cmd, parse_row,
                               parse_sexprs, run, subst_free)

EXAMPLE = ROOT / "examples/relay/indexed_protocol.metta"

ALLOWED_SOURCE_FORMS = frozenset({
    "Pi", "Sigma", "Id", "Refl", "fn", "Nat", "zero", "succ",
    "Sort", "Protocol", "reply", "branch", "Pair",
})

RESERVED_BINDER_NAMES = ALLOWED_SOURCE_FORMS | frozenset({
    "Has", "J", "Ref", "IndG", "Ann", "Code", "Unquote", "CodeApp",
    "quote", "Lam", "idx", "App", "Fst", "Snd", "Bool",
})

SOURCE_ARITIES = {
    "Id": 4,
    "Refl": 2,
    "Protocol": 2,
    "reply": 3,
    "branch": 4,
    "Pair": 3,
    "succ": 2,
}


def example_header():
    marker = "; 1. Family induction shape"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)[0]


def audit_source_fragment(expr, bound=frozenset()):
    """Verify a surface source expression stays strictly within the allowed core fragment."""
    if isinstance(expr, S):
        check(expr.text in ("Nat", "zero") or expr.text in bound,
              f"disallowed bare symbol {expr.text!r} in implicit source pair (bound={sorted(bound)})")
        return
    check(isinstance(expr, tuple) and len(expr) >= 1 and isinstance(expr[0], S),
          f"unexpected AST node {expr!r} in implicit source pair")
    head = expr[0].text
    check(head in ALLOWED_SOURCE_FORMS, f"disallowed form {head!r} in implicit source pair")
    if head == "Sort":
        check(len(expr) == 2 and isinstance(expr[1], int) and expr[1] in (0, 1),
              f"unexpected Sort level in implicit source pair: {expr!r}")
        return
    if head in ("fn", "Pi", "Sigma"):
        check(len(expr) == 4 and isinstance(expr[1], S),
              f"{head} must have explicit binder domain: {expr!r}")
        check(expr[1].text not in RESERVED_BINDER_NAMES,
              f"{head} binder {expr[1].text!r} must not shadow reserved form")
        audit_source_fragment(expr[2], bound)
        audit_source_fragment(expr[3], bound | {expr[1].text})
        return
    check(head in SOURCE_ARITIES and len(expr) == SOURCE_ARITIES[head],
          f"unexpected arity for {head!r} in implicit source pair: {expr!r}")
    for arg in expr[1:]:
        audit_source_fragment(arg, bound)


def uses_var_in_ctor(expr, var_name):
    if not isinstance(expr, tuple) or not expr:
        return False
    if expr[0] in (S("fn"), S("Pi"), S("Sigma")) and len(expr) == 4 and isinstance(expr[1], S):
        if uses_var_in_ctor(expr[2], var_name):
            return True
        if expr[1].text == var_name:
            return False
        return uses_var_in_ctor(expr[3], var_name)
    if expr[0] in (S("reply"), S("branch")) and len(expr) >= 2 and expr[1] == S(var_name):
        return True
    return any(uses_var_in_ctor(arg, var_name) for arg in expr[1:])


def verify_source_pairs_fragment():
    forms = parse_sexprs(EXAMPLE.read_text(), source=str(EXAMPLE))
    src_pairs = {}
    dst_pairs = {}
    for form in forms:
        if not (isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S)):
            continue
        name = form[1].text
        if not (name.startswith("&src-") or name.startswith("&dst-")):
            continue
        quoted = form[2]
        check(isinstance(quoted, tuple) and len(quoted) == 2 and quoted[0] == S("quote"),
              f"{name} must bind a quoted (Has term type) pair")
        pair = quoted[1]
        check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Has"),
              f"{name} must bind (Has term type), got {pair!r}")
        if name.startswith("&src-"):
            check(name not in src_pairs, f"duplicate binding {name}")
            src_pairs[name] = pair
        else:
            check(name not in dst_pairs, f"duplicate binding {name}")
            dst_pairs[name] = pair

    check(set(src_pairs) == {"&src-leaf", "&src-branch", "&src-sigma"},
          f"unexpected source pair set: {sorted(src_pairs)}")
    check(set(dst_pairs) == {"&dst-leaf", "&dst-branch", "&dst-sigma"},
          f"unexpected destination pair set: {sorted(dst_pairs)}")

    id0 = (S("Id"), (S("Sort"), 0), S("Nat"), S("Nat"))
    for name, (_has, term, ty) in src_pairs.items():
        audit_source_fragment(term)
        audit_source_fragment(ty)
        check(term[0] == S("fn") and term[2] == id0 and isinstance(term[1], S),
              f"{name} term must abstract p : Id (Sort 0) Nat Nat")
        check(ty[0] == S("Pi") and ty[2] == id0 and isinstance(ty[1], S),
              f"{name} type must quantify p : Id (Sort 0) Nat Nat")
        check(uses_var_in_ctor(term[3], term[1].text),
              f"{name} term must pass p : Id (Sort 0) Nat Nat to a Protocol constructor")
        if name in ("&src-leaf", "&src-branch"):
            check(ty[3] == (S("Protocol"), ty[1]),
                  f"{name} requested family must be (Protocol p), got {ty[3]!r}")
        else:
            check(ty[3] == (S("Sigma"), S("q"), (S("Id"), (S("Sort"), 1), S("Nat"), S("Nat")), (S("Protocol"), S("q"))),
                  f"{name} requested family mismatch: {ty[3]!r}")

    for suffix in ("leaf", "branch", "sigma"):
        _hs, src_term, src_ty = src_pairs[f"&src-{suffix}"]
        _hd, dst_term, dst_ty = dst_pairs[f"&dst-{suffix}"]
        p_term = src_term[1]
        p_ty = src_ty[1]
        expected_dst_term = (S("fn"), p_term, id0, subst_free(src_term[3], p_term.text, explicit_j_lift(p_term)))
        expected_dst_ty = (S("Pi"), p_ty, id0, subst_free(src_ty[3], p_ty.text, explicit_j_lift(p_ty)))
        check(dst_term == expected_dst_term,
              f"&dst-{suffix} term does not match exact explicit-J lift of &src-{suffix}")
        check(dst_ty == expected_dst_ty,
              f"&dst-{suffix} type does not match exact explicit-J lift of &src-{suffix}")


def verify_example(binary):
    rows = run(binary, EXAMPLE)
    records = [parse_row(r) for r in rows]
    check(len(records) == 7, f"expected 7 summary rows, got {len(records)}: {records}")

    two = (S("succ"), (S("succ"), S("zero")))
    three = (S("succ"), two)
    refl_nat = (S("Refl"), S("Nat"))
    refl_refl_nat = (S("Refl"), refl_nat)

    ops, impl_vs_expl, negatives, *translations, fold = records
    kind = (S("Id"), (S("Sort"), 1), S("Nat"), S("Nat"))
    target = (S("Sigma"), S("Nat"), (S("Id"), kind, refl_nat, refl_nat))
    check(fold == (S("ThroughFold"), (S("Protocol"), S("reply"), S("branch"), S("fold-protocol")),
                   S("True"), (S("Normal"), target, (S("Pair"), two, refl_refl_nat))), fold)
    for n, result in enumerate(translations):
        names = (S("Protocol"), S("reply")) + ((S("branch"),) if n else ())
        value = (S("Pair"), two if n else S("zero"), refl_refl_nat)
        check(result == (S("Route"), names, S("True"), S("Equal"), S("Equal"),
                         (S("Normal"), target, value)), result)

    # 1. Family induction + finite one-layer choice & dependent fold on open w, J w(p), and Refl Nat.
    check(ops == (
        S("ProtocolOps"),
        (S("InductionHead"), S("Induction")),
        (S("OpenStep"),
         (S("StepShape"), (S("Leaf"), S("branch")), (S("Bound"), 0), 1,
          (S("ReplyChild"), (S("Leaf"), S("reply")), (S("Bound"), 1), (S("Bound"), 0)))),
        (S("OpenFold"), (S("FoldShape"), (S("Leaf"), S("Pair")), 3, (S("Leaf"), S("Refl")), (S("Bound"), 0))),
        (S("OpenJFold"),
         (S("FoldShape"), (S("Leaf"), S("Pair")), 2, (S("Leaf"), S("Refl")),
          (S("JOn"), (S("Leaf"), S("J")), (S("Bound"), 0)))),
        (S("LiveStep"), (S("reply"), refl_nat, two)),
        (S("LiveFold"), (S("Pair"), three, refl_refl_nat)),
    ), f"unexpected ProtocolOps row: {ops}")

    # 2. Implicit source pairs and handwritten explicit J destinations check & recheck;
    #    open Sigma pair is definitionally distinct, all three closed Refl Nat instances are Equal.
    check(impl_vs_expl == (
        S("ImplicitVsExplicit"),
        (S("CheckedSources"), S("Checked"), S("Checked"), S("Checked")),
        (S("CheckedExplicitJ"), S("Checked"), S("Checked"), S("Checked")),
        (S("OpenSigmaDefEq"), (S("Rejected"), S("not-convertible"))),
        (S("ClosedDefEq"), S("Equal"), S("Equal"), S("Equal")),
        (S("ClosedFoldAgree"), S("True"), (S("Pair"), two, refl_refl_nat)),
    ), f"unexpected ImplicitVsExplicit row: {impl_vs_expl}")

    # 3. Shifted-index (Sort 1 and implicit Sort 0) and wrong-child refusals.
    check(negatives == (
        S("Negatives"),
        (S("ShiftedReplyIndex"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedChildIndex"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedImplicitReply"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedImplicitChild"), (S("Rejected"), S("type-mismatch"))),
        (S("ImplicitAtExplicitTarget"), (S("Rejected"), S("type-mismatch"))),
        (S("ExplicitAtImplicitTarget"), (S("Rejected"), S("type-mismatch"))),
        (S("NonFunctionChild"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongReturnChild"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongDomainChild"), (S("Rejected"), S("domain"))),
        (S("LargeIndexRefused"), (S("Rejected"), S("type-mismatch"))),
    ), f"unexpected Negatives row: {negatives}")


def verify_adversarial(binary):
    header = example_header()

    # Adversarial checks:
    # - Exact induction descriptor of Protocol confirms function-valued recursive field (Each Child).
    # - Every negative target in Negatives is independently inhabited (proving non-vacuity).
    # - step-once on open reply leaves the leaf and index w unchanged.
    # - Opaque proof opaque-w : Id (Sort 1) Nat Nat keeps neutral fold/step indexed by opaque-w
    #   and refuses mixing with Refl Nat.
    # - Frozen mathematics:review/recheck validates the concrete fold answer and rejects forgery.
    adversarial = header + """
!(import-as! &self mathematics math)

(: opaque-w (Opaque (Id (Sort 1) Nat Nat) (Refl Nat)))

!(bind! &frozen (math:freeze))
!(bind! &receipt (math:review &frozen (quote (type:normal
   (Ref fold-protocol (Refl Nat)
     (branch (Refl Nat) (succ zero)
       (fn k Nat (branch (Refl Nat) k (fn m Nat (reply (Refl Nat) m))))))))))

!(let* (((Induction Protocol $desc) (type:induction Protocol))
        ($t-op-fold (quote (Sigma out Nat (Id (Id (Sort 1) Nat Nat) (Ref opaque-w) (Ref opaque-w)))))
        ((Preserved $v-op-step) (recheck-at
           (quote (Ref step-once (Ref opaque-w) (reply (Ref opaque-w) (succ zero))))
           (quote (Protocol (Ref opaque-w)))))
        ((Preserved $v-op-fold) (recheck-at
           (quote (Ref fold-protocol (Ref opaque-w)
             (branch (Ref opaque-w) (succ zero) (fn k Nat (reply (Ref opaque-w) k)))))
           $t-op-fold))
        ((Judged $key $goal $ans) &receipt)
        ($ok-recheck (math:recheck &frozen &receipt))
        ($bad-recheck (math:recheck &frozen (Judged $key $goal forged))))
   (Adversarial
     (BranchFields (index-atom (index-atom (index-atom $desc 3) 2) 2))
     (InhabitedNegTargets
       (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat) (reply q zero)))
         (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) (Protocol q)))))
       (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat) (fn q (Id (Sort 1) Nat Nat) (branch p zero (fn k Nat (reply p k)))))
         (Pi p (Id (Sort 1) Nat Nat) (Pi q (Id (Sort 1) Nat Nat) (Protocol p)))))
       (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat) (reply q zero)))
         (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) (Protocol q)))))
       (verdict (type:check
         (fn p (Id (Sort 0) Nat Nat) (fn q (Id (Sort 0) Nat Nat) (branch p zero (fn k Nat (reply p k)))))
         (Pi p (Id (Sort 0) Nat Nat) (Pi q (Id (Sort 0) Nat Nat) (Protocol p)))))
       (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat) (reply p zero))
         (Pi p (Id (Sort 1) Nat Nat) (Protocol p))))
       (verdict (type:check
         (fn p (Id (Sort 2) Nat Nat) (Pair (Refl Nat) (reply (Refl Nat) zero)))
         (Pi p (Id (Sort 2) Nat Nat) (Sigma q (Id (Sort 1) Nat Nat) (Protocol q)))))
       (verdict (type:check
         (fn p (Id (Sort 1) Nat Nat) (Pair p (reply p zero)))
         (Pi p (Id (Sort 1) Nat Nat) (Sigma q (Id (Sort 1) Nat Nat) (Protocol q))))))
     (OpaqueLeafStep $v-op-step)
     (OpaqueFoldVal $v-op-fold)
     (OpaqueMixRefl (verdict (type:check
       (reply (Ref opaque-w) zero) (Protocol (Refl Nat)))))
     (ModuleRecheck $ans $ok-recheck $bad-recheck)))
"""
    rows = [parse_row(r) for r in run(binary, adversarial)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    adv = rows[0]
    one = (S("succ"), S("zero"))
    two = (S("succ"), one)
    three = (S("succ"), two)
    refl_nat = (S("Refl"), S("Nat"))
    refl_refl_nat = (S("Refl"), refl_nat)
    op_ref = (S("Ref"), S("opaque-w"))
    check(adv == (
        S("Adversarial"),
        (S("BranchFields"), (S("Fields"), S("Data"), S("Data"), (S("Each"), S("Child")))),
        (S("InhabitedNegTargets"), S("Checked"), S("Checked"), S("Checked"), S("Checked"), S("Checked"), S("Checked"), S("Checked")),
        (S("OpaqueLeafStep"), (S("reply"), op_ref, one)),
        (S("OpaqueFoldVal"), (S("Pair"), two, (S("Refl"), op_ref))),
        (S("OpaqueMixRefl"), (S("Rejected"), S("type-mismatch"))),
        (S("ModuleRecheck"),
         (S("Normal"),
          (S("Sigma"), S("Nat"), (S("Id"), (S("Id"), (S("Sort"), 1), S("Nat"), S("Nat")), refl_nat, refl_nat)),
          (S("Pair"), three, refl_refl_nat)),
         S("Replayed"), S("ChangedAnswer")),
    ), f"unexpected Adversarial result: {adv}")


def run_comparison(binary, runs):
    header = example_header()
    check_cases = [
        ("implicit_leaf_check", "!(let (Has $t $ty) &src-leaf (verdict (type:check $t $ty)))", ["[Checked]"]),
        ("explicit_j_leaf_check", "!(let (Has $t $ty) &dst-leaf (verdict (type:check $t $ty)))", ["[Checked]"]),
        ("implicit_branch_check", "!(let (Has $t $ty) &src-branch (verdict (type:check $t $ty)))", ["[Checked]"]),
        ("explicit_j_branch_check", "!(let (Has $t $ty) &dst-branch (verdict (type:check $t $ty)))", ["[Checked]"]),
        ("implicit_sigma_check", "!(let (Has $t $ty) &src-sigma (verdict (type:check $t $ty)))", ["[Checked]"]),
        ("explicit_j_sigma_check", "!(let (Has $t $ty) &dst-sigma (verdict (type:check $t $ty)))", ["[Checked]"]),
    ]
    recheck_cases = [
        ("implicit_leaf_recheck", "!(let (Has $t $ty) &src-leaf (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("explicit_j_leaf_recheck", "!(let (Has $t $ty) &dst-leaf (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("implicit_branch_recheck", "!(let (Has $t $ty) &src-branch (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("explicit_j_branch_recheck", "!(let (Has $t $ty) &dst-branch (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("implicit_sigma_recheck", "!(let (Has $t $ty) &src-sigma (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("explicit_j_sigma_recheck", "!(let (Has $t $ty) &dst-sigma (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
    ]
    fold_header = header + """
!(bind! &fold-open-w (quote (Has
   (fn w (Id (Sort 1) Nat Nat)
     (Ref fold-protocol w (branch w (succ zero) (fn k Nat (reply w k)))))
   (Pi w (Id (Sort 1) Nat Nat) (Sigma out Nat (Id (Id (Sort 1) Nat Nat) w w))))))
!(bind! &fold-open-j (let (Has $db $_) &dst-branch (Has
   (quote (fn p (Id (Sort 0) Nat Nat)
     (Ref fold-protocol
       (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
       (App $db p))))
   (quote (Pi p (Id (Sort 0) Nat Nat)
     (Sigma out Nat
       (Id (Id (Sort 1) Nat Nat)
           (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p)
           (J (Sort 0) Nat (fn z (Sort 0) (fn r (Id (Sort 0) Nat z) (Id (Sort 1) Nat z))) (Refl Nat) Nat p))))))))
"""
    fold_cases = [
        ("fold_open_w_recheck", "!(let (Has $t $ty) &fold-open-w (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
        ("fold_explicit_j_recheck", "!(let (Has $t $ty) &fold-open-j (car-atom (recheck-at $t $ty)))", ["[Preserved]"]),
    ]

    check_base, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", header + "\n!(verdict (type:check zero Nat))\n"],
        runs, expected_lines=["[Checked]"],
    )
    print(f"\n=== TYPE:CHECK COST COMPARISON (median of {runs} runs; check-zero admit={check_base/1e6:.2f}M) ===")
    print(f"  {'case':26s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, expr, expected in check_cases:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", header + "\n" + expr + "\n"],
            runs, expected_lines=expected,
        )
        print(f"  {label:26s} {ins/1e6:9.2f} {(ins-check_base)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    recheck_base, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", header + "\n!(car-atom (recheck-at zero Nat))\n"],
        runs, expected_lines=["[Preserved]"],
    )
    print(f"\n=== RECHECK-AT COST COMPARISON (median of {runs} runs; recheck-zero admit={recheck_base/1e6:.2f}M) ===")
    print(f"  {'case':26s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, expr, expected in recheck_cases:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", header + "\n" + expr + "\n"],
            runs, expected_lines=expected,
        )
        print(f"  {label:26s} {ins/1e6:9.2f} {(ins-recheck_base)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    fold_base, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", fold_header + "\n!(car-atom (recheck-at zero Nat))\n"],
        runs, expected_lines=["[Preserved]"],
    )
    print(f"\n=== PAIRED OPEN-FOLD RECHECK (median of {runs} runs; fold-header admit={fold_base/1e6:.2f}M) ===")
    print(f"  {'case':26s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, expr, expected in fold_cases:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", fold_header + "\n" + expr + "\n"],
            runs, expected_lines=expected,
        )
        print(f"  {label:26s} {ins/1e6:9.2f} {(ins-fold_base)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, expected_lines=ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n  indexed_protocol.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ins/1e6:.2f}M ins | {rss/1024:.1f} MiB RSS | {dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_source_pairs_fragment()
    verify_example(binary)
    verify_adversarial(binary)
    print("PASS: indexed_protocol example, core fragment audit, fold/choice, explicit J & negative controls")
    if args.bench:
        run_comparison(binary, args.runs)


if __name__ == "__main__":
    main()
