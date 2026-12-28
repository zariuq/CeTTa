"""Verify examples/relay/dispatch_tree.metta with independent Python evaluation and negative controls."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/dispatch_tree.metta"

DISALLOWED_ANYWHERE = frozenset({"add-atom", "remove-atom", "add-reduct", "Definition"})

EXP_DTREE_DECL, = parse_sexprs("""(Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
  (Constructors
    (leaf  (Pi A (Sort 0) (Pi val A (DTree A zero))))
    (shift (Pi A (Sort 0) (Pi d Nat (Pi child (DTree A d) (DTree A (succ d))))))
    (fan   (Pi A (Sort 0) (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree A d)) (DTree A (succ d)))))))
    (join  (Pi A (Sort 0) (Pi d Nat (Pi left (DTree A d) (Pi right (DTree A d) (DTree A (succ d)))))))))""")

EXP_OPAQUE_DECL, = parse_sexprs("(Opaque (DTree Nat (succ zero)) (shift Nat zero (leaf Nat zero)))")

EXP_HEAD, = parse_sexprs("""(IndG DTree (Params Nat) (fn k (fn t Nat))
  (Cases
    (Case leaf  (fn v v))
    (Case shift (fn k (fn ch (fn ih (succ ih)))))
    (Case fan   (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
    (Case join  (fn k (fn l (fn r (fn ihl (fn ihr
      (IndG Nat (Params) (fn j Nat)
        (Cases (Case zero ihr) (Case succ (fn j (fn acc (succ acc)))))
        (Indices) ihl))))))))
  (Indices (succ (succ zero))))""")

EXP_WRONG, = parse_sexprs("(shift Nat zero (leaf Nat (succ zero)))")

EXP_DTREE_BODY = tuple(parse_sexprs("""
  (Params Nat)
  (Lam (Lam Nat))
  (Cases
    (Case leaf (Lam (idx 0)))
    (Case shift (Lam (Lam (Lam (succ (idx 0))))))
    (Case fan (Lam (Lam (Lam (Lam (succ (succ (App (idx 0) (idx 2)))))))))
    (Case join (Lam (Lam (Lam (Lam (Lam
      (IndG Nat (Params) (Lam Nat)
        (Cases (Case zero (idx 0)) (Case succ (Lam (Lam (succ (idx 0))))))
        (Indices) (idx 1)))))))))
"""))

EXP_NAT_SUCC_CASE, = parse_sexprs("(Case succ (Lam (Lam (succ (idx 0)))))")

EXP_HELPERS = tuple(parse_sexprs("""
  (= (verdict $res)
     (case $res
       (((Rejected $why $_q) (Rejected $why))
        ((Residual $why $_q) (Residual $why))
        ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))
  (= (apply-head $h $s)
     (let ($op $fam $params $motive $cases $idx) $h
       (quote ($op $fam $params $motive $cases $idx $s))))
  (= (norm-at $s)
     (let* (($expr (apply-head &head $s))
            ((Judged $_k $_g $r) (&rev (quote (type:normal $expr)))))
       (case $r (((Normal Nat $v) (Ok $v)) ($o (verdict $o))))))
"""))

EXP_SUMMARY_FORMS = tuple(parse_sexprs("""
  (let* (((Judged $_ik $_ig $ind-r) (&rev (quote (type:induction DTree))))
         ((Equations $_T $rules) (principle:equations &m DTree 0 Declared))
         ((Has $os-t $os-T) &one-step)
         ((Judged $_ok $_og $os-r) (&rev (quote (type:check $os-t $os-T)))))
    (FamilyChecks
      (InductionHead (verdict $ind-r))
      (Equations (map-atom $rules (Law $label $_n $_rule $claim)
        (let (Judged $_k $_g $r) (&rev $claim) ($label (verdict $r)))))
      (OneStepFan (verdict $os-r))))
  (SubjectNormals (map-atom &subjects $s (norm-at $s)))
  (WrongIndex (norm-at &wrong))
"""))


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains(expr, target):
    if expr == target:
        return True
    return isinstance(expr, tuple) and any(contains(part, target) for part in expr)


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def group_toplevel(forms, source):
    """Pair every top-level '!' with its single following expression; reject stray '!' or unknown heads."""
    grouped = []
    i = 0
    while i < len(forms):
        tok = forms[i]
        if tok == S("!"):
            check(i + 1 < len(forms) and forms[i + 1] != S("!"), f"{source}: stray '!' at index {i}")
            grouped.append(("!", forms[i + 1]))
            i += 2
        else:
            check(isinstance(tok, tuple) and tok and tok[0] in (S(":"), S("=")),
                  f"{source}: unexpected top-level form {tok!r}")
            grouped.append((tok[0].text, tok))
            i += 1
    return grouped


def eval_nat_ast(expr, env):
    if expr == S("zero"):
        return 0
    if isinstance(expr, S) and expr.text in env:
        return env[expr.text]
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_nat_ast(expr[1], env)
    raise AssertionError(f"unexpected Nat AST: {expr!r}")


def eval_dtree_independent(expr, env=None, expected_depth=2):
    """Independent reference evaluator for depth-indexed DTree Nat subjects."""
    env = {} if env is None else env
    if expr == (S("Ref"), S("opaque-sub")):
        check(expected_depth == 1, f"opaque-sub has depth 1, expected {expected_depth}")
        return ("plus_opaque", 0)
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad DTree subject: {expr!r}")
    head = expr[0].text
    if head == "leaf":
        check(expected_depth == 0, f"leaf has depth 0, expected {expected_depth}")
        check(len(expr) == 3 and expr[1] == S("Nat"), f"bad leaf: {expr!r}")
        return ("nat", eval_nat_ast(expr[2], env))
    if head == "shift":
        check(expected_depth >= 1 and len(expr) == 4 and expr[1] == S("Nat"), f"bad shift: {expr!r}")
        d = eval_nat_ast(expr[2], env)
        check(d == expected_depth - 1, f"shift index mismatch: got {d}, expected {expected_depth - 1}")
        kind, n = eval_dtree_independent(expr[3], env, expected_depth - 1)
        check(kind in ("nat", "plus_opaque"), f"unsupported nested neutral in shift: {(kind, n)}")
        return (kind, n + 1)
    if head == "fan":
        check(expected_depth >= 1 and len(expr) == 5 and expr[1] == S("Nat"), f"bad fan: {expr!r}")
        d = eval_nat_ast(expr[2], env)
        check(d == expected_depth - 1, f"fan index mismatch: got {d}, expected {expected_depth - 1}")
        probe = eval_nat_ast(expr[3], env)
        fn_child = expr[4]
        check(isinstance(fn_child, tuple) and len(fn_child) == 4 and fn_child[0] == S("fn")
              and isinstance(fn_child[1], S) and fn_child[1].text not in {"zero", "succ", "Nat"}
              and fn_child[2] == S("Nat"), f"bad fan child: {fn_child!r}")
        child_env = dict(env)
        child_env[fn_child[1].text] = probe
        kind, n = eval_dtree_independent(fn_child[3], child_env, expected_depth - 1)
        check(kind in ("nat", "plus_opaque"), f"unsupported nested neutral in fan: {(kind, n)}")
        return (kind, n + 2)
    if head == "join":
        check(expected_depth >= 1 and len(expr) == 5 and expr[1] == S("Nat"), f"bad join: {expr!r}")
        d = eval_nat_ast(expr[2], env)
        check(d == expected_depth - 1, f"join index mismatch: got {d}, expected {expected_depth - 1}")
        lk, ln = eval_dtree_independent(expr[3], env, expected_depth - 1)
        rk, rn = eval_dtree_independent(expr[4], env, expected_depth - 1)
        if lk == "nat" and rk == "nat":
            return ("nat", ln + rn)
        if lk == "nat" and rk == "plus_opaque":
            return ("plus_opaque", ln + rn)
        if lk == "plus_opaque" and ln == 0 and rk == "nat":
            return ("opaque_plus", rn)
        raise AssertionError(f"unsupported join combination: {(lk, ln)} + {(rk, rn)}")
    raise AssertionError(f"unknown DTree constructor {head!r}")


def parse_peano(expr):
    n = 0
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 2 and cur[0] == S("succ"):
        n += 1
        cur = cur[1]
    return n, cur


def classify_normal(expr):
    """Classify a CeTTa normal form produced by norm-at, verifying exact canonical residual bodies."""
    n, rest = parse_peano(expr)
    if rest == S("zero"):
        return ("nat", n)
    if (isinstance(rest, tuple) and len(rest) == 7 and rest[:2] == (S("IndG"), S("DTree"))
            and rest[2:5] == EXP_DTREE_BODY
            and rest[5] == (S("Indices"), (S("succ"), S("zero")))
            and rest[6] == (S("Ref"), S("opaque-sub"))):
        return ("plus_opaque", n)
    if (n == 0 and isinstance(rest, tuple) and len(rest) == 7 and rest[:2] == (S("IndG"), S("Nat"))
            and rest[2] == (S("Params"),) and rest[3] == (S("Lam"), S("Nat"))
            and isinstance(rest[4], tuple) and len(rest[4]) == 3 and rest[4][0] == S("Cases")
            and isinstance(rest[4][1], tuple) and len(rest[4][1]) == 3 and rest[4][1][:2] == (S("Case"), S("zero"))
            and rest[4][2] == EXP_NAT_SUCC_CASE
            and rest[5] == (S("Indices"),)):
        rhs_n, rhs_zero = parse_peano(rest[4][1][2])
        check(rhs_zero == S("zero"), f"expected concrete Nat RHS in neutral join: {rest[4][1]}")
        inner_kind, inner_n = classify_normal(rest[6])
        check(inner_kind == "plus_opaque" and inner_n == 0, f"expected bare neutral DTree in join LHS: {rest[6]}")
        return ("opaque_plus", rhs_n)
    raise AssertionError(f"unexpected normal form shape: {expr!r}")


def verify_surface_contract():
    header_text, summary_text = example_parts()
    header_raw = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_raw = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")

    for sym in list(walk_symbols(tuple(header_raw))) + list(walk_symbols(tuple(summary_raw))):
        check(sym not in DISALLOWED_ANYWHERE, f"disallowed symbol {sym!r} in {EXAMPLE}")
    for sym in walk_symbols(tuple(summary_raw)):
        check(sym != "if", f"disallowed branch symbol 'if' in summary of {EXAMPLE}")

    header_items = group_toplevel(header_raw, f"{EXAMPLE}:header")
    summary_items = group_toplevel(summary_raw, f"{EXAMPLE}:summary")

    # 1. Exact declarations (no duplicates, exact DTree and opaque-sub).
    decls = {}
    imports = []
    binds = {}
    eqs = []
    for kind, form in header_items:
        if kind == ":":
            check(len(form) == 3 and isinstance(form[1], S), f"malformed declaration: {form!r}")
            name = form[1].text
            check(name not in decls, f"duplicate declaration {name!r}")
            decls[name] = form[2]
        elif kind == "=":
            eqs.append(form)
        elif kind == "!":
            check(isinstance(form, tuple) and form and isinstance(form[0], S), f"bad ! form: {form!r}")
            op = form[0].text
            if op in ("import!", "import-as!"):
                imports.append(form)
            elif op == "bind!":
                check(len(form) == 3 and isinstance(form[1], S), f"malformed bind!: {form!r}")
                bname = form[1].text
                check(bname not in binds, f"duplicate bind! {bname!r}")
                binds[bname] = form[2]
            else:
                raise AssertionError(f"unexpected header !-directive: {form!r}")

    check(imports == [(S("import!"), S("&self"), S("principle")),
                      (S("import-as!"), S("&self"), S("mathematics"), S("math"))],
          f"unexpected imports: {imports!r}")
    check(set(decls) == {"DTree", "opaque-sub"}, f"unexpected declarations: {sorted(decls)}")
    check(decls["DTree"] == EXP_DTREE_DECL, f"DTree declaration mismatch: {decls['DTree']!r}")
    check(decls["opaque-sub"] == EXP_OPAQUE_DECL, f"opaque-sub declaration mismatch: {decls['opaque-sub']!r}")
    check(tuple(eqs) == EXP_HELPERS, f"helper equations mismatch: {eqs!r}")

    # 2. Exact exposed bindings: &m, &rev, &head (6-element IndG with NO subject), &subjects, &wrong, &one-step.
    check(set(binds) == {"&m", "&rev", "&head", "&subjects", "&wrong", "&one-step"},
          f"unexpected binding set: {sorted(binds)}")
    check(binds["&m"] == (S("math:freeze"),), f"&m must be (math:freeze), got {binds['&m']!r}")
    check(binds["&rev"] == (S("math:reviewer"), S("&m")), f"&rev must be (math:reviewer &m), got {binds['&rev']!r}")

    head_q = binds["&head"]
    check(head_q == (S("quote"), EXP_HEAD), f"&head mismatch: {head_q!r}")
    head = head_q[1]
    check(len(head) == 6, "&head must have 6 elements (no subject)")

    subjs_q = binds["&subjects"]
    check(isinstance(subjs_q, tuple) and len(subjs_q) == 2 and subjs_q[0] == S("quote")
          and isinstance(subjs_q[1], tuple), "&subjects must be quoted list")
    subjects = subjs_q[1]
    check(len(subjects) == 8 and len(set(subjects)) == 8, f"expected 8 distinct subjects, got {len(subjects)}")
    top_ctors = {s[0].text for s in subjects if isinstance(s, tuple) and s and isinstance(s[0], S)}
    check(top_ctors == {"shift", "fan", "join"}, f"subjects must exercise 3 enabled constructors at index 2: {top_ctors}")
    check(any(contains(s, (S("Ref"), S("opaque-sub"))) for s in subjects), "subjects must include Opaque neutral child")

    check(binds["&wrong"] == (S("quote"), EXP_WRONG), f"&wrong mismatch: {binds['&wrong']!r}")

    # 3. Verify &one-step structurally: exact symbolic binders, non-tautological Id using &head's motive & Cases.
    os_q = binds["&one-step"]
    check(isinstance(os_q, tuple) and len(os_q) == 2 and os_q[0] == S("quote")
          and isinstance(os_q[1], tuple) and len(os_q[1]) == 3 and os_q[1][0] == S("Has"), "bad &one-step")
    _, os_t, os_T = os_q[1]
    next_ty = (S("Pi"), S("k"), S("Nat"), (S("DTree"), S("Nat"), S("d")))
    exp_lhs = (S("IndG"), S("DTree"), (S("Params"), S("Nat")), head[3], head[4],
               (S("Indices"), (S("succ"), S("d"))), (S("fan"), S("Nat"), S("d"), S("probe"), S("next")))
    exp_rhs = (S("succ"), (S("succ"),
               (S("IndG"), S("DTree"), (S("Params"), S("Nat")), head[3], head[4],
                (S("Indices"), S("d")), (S("App"), S("next"), S("probe")))))
    check(exp_lhs != exp_rhs, "&one-step endpoints must be distinct")
    exp_os_t = (S("fn"), S("d"), S("Nat"),
                (S("fn"), S("probe"), S("Nat"),
                 (S("fn"), S("next"), next_ty, (S("Refl"), exp_rhs))))
    exp_os_T = (S("Pi"), S("d"), S("Nat"),
                (S("Pi"), S("probe"), S("Nat"),
                 (S("Pi"), S("next"), next_ty, (S("Id"), S("Nat"), exp_lhs, exp_rhs))))
    check(os_t == exp_os_t, f"&one-step proof term mismatch: {os_t!r}")
    check(os_T == exp_os_T, f"&one-step claim type mismatch: {os_T!r}")

    # 4. Exact summary directives (3 !-evaluated real calls, zero dead branches or literals).
    check(len(summary_items) == 3 and all(k == "!" for k, _ in summary_items),
          f"summary must have exactly 3 !-directives, got {summary_items!r}")
    check(tuple(form for _, form in summary_items) == EXP_SUMMARY_FORMS,
          f"summary forms mismatch: {[f for _, f in summary_items]!r}")
    return subjects


def verify_example(binary, subjects):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 3, f"expected 3 summary rows, got {len(rows)}: {rows}")
    fam_row, norm_row, wrong_row = rows

    check(fam_row == (
        S("FamilyChecks"),
        (S("InductionHead"), S("Induction")),
        (S("Equations"), ((S("leaf"), S("Equal")), (S("shift"), S("Equal")),
                          (S("fan"), S("Equal")), (S("join"), S("Equal")))),
        (S("OneStepFan"), S("Checked")),
    ), f"unexpected FamilyChecks: {fam_row}")

    check(norm_row[0] == S("SubjectNormals") and len(norm_row) == 2 and len(norm_row[1]) == len(subjects),
          f"unexpected SubjectNormals shape: {norm_row}")

    expected_evals = [eval_dtree_independent(s, expected_depth=2) for s in subjects]
    check(expected_evals == [
        ("nat", 3), ("nat", 5), ("nat", 6), ("nat", 7),
        ("plus_opaque", 1), ("plus_opaque", 2), ("plus_opaque", 3), ("opaque_plus", 2),
    ], f"reference evaluator mismatch: {expected_evals}")

    # Negative/positive self-check on independent Python evaluator index discipline.
    wrong_rejected_py = False
    try:
        eval_dtree_independent(EXP_WRONG, expected_depth=2)
    except AssertionError:
        wrong_rejected_py = True
    check(wrong_rejected_py, "independent evaluator failed to reject depth-1 &wrong at depth 2")
    check(eval_dtree_independent(EXP_WRONG, expected_depth=1) == ("nat", 2),
          "independent evaluator mismatch on &wrong at depth 1")

    for i, (res, exp) in enumerate(zip(norm_row[1], expected_evals)):
        check(isinstance(res, tuple) and len(res) == 2 and res[0] == S("Ok"), f"subject #{i} failed: {res}")
        got = classify_normal(res[1])
        check(got == exp, f"subject #{i} normal mismatch: got={got} exp={exp} raw={res[1]}")

    check(wrong_row == (S("WrongIndex"), (S("Rejected"), S("type-mismatch"))),
          f"unexpected WrongIndex row: {wrong_row}")


def verify_controls(binary):
    probe = example_parts()[0] + """
!(let* (($motive (index-atom &head 3))
        ($cases (index-atom &head 4))
        ($ind-amb (type:induction DTree))
        ((Judged $_fm $_fg $ind-m) (math:review &m (quote (type:induction DTree))))
        ((Judged $_fr $_fg2 $ind-rev) (&rev (quote (type:induction DTree))))
        ($w1 &wrong)
        ((Judged $_k1 $_g1 $r-wrong-ok) (&rev (quote (type:check $w1 (DTree Nat (succ zero))))))
        ($leaf0 (quote (leaf Nat zero)))
        ((Judged $_k2 $_g2 $r-leaf-ok) (&rev (quote (type:check $leaf0 (DTree Nat zero)))))
        ($r-leaf-bad (norm-at $leaf0))
        ($fan1 (quote (fan Nat zero zero (fn k Nat (leaf Nat k)))))
        ((Judged $_k3 $_g3 $r-fan1-ok) (&rev (quote (type:check $fan1 (DTree Nat (succ zero))))))
        ($r-fan1-bad (norm-at $fan1))
        ($join1 (quote (join Nat zero (leaf Nat zero) (leaf Nat (succ zero)))))
        ((Judged $_k4 $_g4 $r-join1-ok) (&rev (quote (type:check $join1 (DTree Nat (succ zero))))))
        ($r-join1-bad (norm-at $join1))
        ($shift3 (quote (shift Nat (succ (succ zero)) (shift Nat (succ zero) (shift Nat zero (leaf Nat zero))))))
        ((Judged $_k5 $_g5 $r-shift3-ok) (&rev (quote (type:check $shift3 (DTree Nat (succ (succ (succ zero))))))))
        ($r-shift3-bad (norm-at $shift3))
        ($bool2 (quote (shift Bool (succ zero) (shift Bool zero (leaf Bool True)))))
        ((Judged $_k6 $_g6 $r-bool2-ok) (&rev (quote (type:check $bool2 (DTree Bool (succ (succ zero)))))))
        ($r-bool2-bad (norm-at $bool2))
        ((Judged $_k7 $_g7 $r-bool) (&rev (quote (type:normal
          (IndG DTree (Params Bool) (fn k (fn t Nat))
            (Cases (Case leaf (fn b (succ zero)))
                   (Case shift (fn k (fn ch (fn ih (succ ih)))))
                   (Case fan (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
                   (Case join (fn k (fn l (fn r (fn ihl (fn ihr ihl)))))))
            (Indices (succ zero))
            (fan Bool zero zero (fn k Nat (leaf Bool True))))))))
        ((Judged $_k8 $_g8 $r-os-bad-rhs) (&rev (quote (type:check
          (fn d Nat (fn probe Nat (fn next (Pi k Nat (DTree Nat d))
            (Refl (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe)))))))
          (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree Nat d))
            (Id Nat
              (IndG DTree (Params Nat) $motive $cases (Indices (succ d)) (fan Nat d probe next))
              (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe)))))))))))
        ((Judged $_k9 $_g9 $r-os-bad-probe) (&rev (quote (type:check
          (fn d Nat (fn probe Nat (fn next (Pi k Nat (DTree Nat d))
            (Refl (succ (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe))))))))
          (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree Nat d))
            (Id Nat
              (IndG DTree (Params Nat) $motive $cases (Indices (succ d)) (fan Nat d (succ probe) next))
              (succ (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe))))))))))))
        ((Judged $_k10 $_g10 $r-os-bad-ctor) (&rev (quote (type:check
          (fn d Nat (fn probe Nat (fn next (Pi k Nat (DTree Nat d))
            (Refl (succ (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe))))))))
          (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree Nat d))
            (Id Nat
              (IndG DTree (Params Nat) $motive $cases (Indices (succ d)) (shift Nat d (App next probe)))
              (succ (succ (IndG DTree (Params Nat) $motive $cases (Indices d) (App next probe)))))))))))))
   (Controls
     (AmbientInduction $ind-amb)
     (FrozenInduction $ind-m)
     (ReviewerInductionMatch (== $ind-m $ind-rev))
     (WrongValidAt1 (verdict $r-wrong-ok))
     (Leaf0ValidAt0 (verdict $r-leaf-ok))
     (Leaf0BadAt2 $r-leaf-bad)
     (Fan1ValidAt1 (verdict $r-fan1-ok))
     (Fan1BadAt2 $r-fan1-bad)
     (Join1ValidAt1 (verdict $r-join1-ok))
     (Join1BadAt2 $r-join1-bad)
     (Shift3ValidAt3 (verdict $r-shift3-ok))
     (Shift3BadAt2 $r-shift3-bad)
     (Bool2Valid (verdict $r-bool2-ok))
     (Bool2BadAtNat $r-bool2-bad)
     (BoolFanNorm (case $r-bool (((Normal Nat $v) $v) ($o $o))))
     (OneStepBadRhs (verdict $r-os-bad-rhs))
     (OneStepBadProbe (verdict $r-os-bad-probe))
     (OneStepBadCtor (verdict $r-os-bad-ctor))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    exp_ind, = parse_sexprs(
        "(Induction DTree (Inductive 1 (Pi (Sort 0) (Pi Nat (Sort 0))) "
        "(Constructors "
        "(leaf (Pi (Sort 0) (Pi (idx 0) (DTree (idx 1) zero))) (Fields Data)) "
        "(shift (Pi (Sort 0) (Pi Nat (Pi (DTree (idx 1) (idx 0)) (DTree (idx 2) (succ (idx 1)))))) (Fields Data Child)) "
        "(fan (Pi (Sort 0) (Pi Nat (Pi Nat (Pi (Pi Nat (DTree (idx 3) (idx 2))) (DTree (idx 3) (succ (idx 2))))))) (Fields Data Data (Each Child))) "
        "(join (Pi (Sort 0) (Pi Nat (Pi (DTree (idx 1) (idx 0)) (Pi (DTree (idx 2) (idx 1)) (DTree (idx 3) (succ (idx 2))))))) (Fields Data Child Child)))))"
    )
    three = (S("succ"), (S("succ"), (S("succ"), S("zero"))))
    check(rows == [(
        S("Controls"),
        (S("AmbientInduction"), exp_ind),
        (S("FrozenInduction"), exp_ind),
        (S("ReviewerInductionMatch"), S("True")),
        (S("WrongValidAt1"), S("Checked")),
        (S("Leaf0ValidAt0"), S("Checked")),
        (S("Leaf0BadAt2"), (S("Rejected"), S("type-mismatch"))),
        (S("Fan1ValidAt1"), S("Checked")),
        (S("Fan1BadAt2"), (S("Rejected"), S("type-mismatch"))),
        (S("Join1ValidAt1"), S("Checked")),
        (S("Join1BadAt2"), (S("Rejected"), S("type-mismatch"))),
        (S("Shift3ValidAt3"), S("Checked")),
        (S("Shift3BadAt2"), (S("Rejected"), S("type-mismatch"))),
        (S("Bool2Valid"), S("Checked")),
        (S("Bool2BadAtNat"), (S("Rejected"), S("type-mismatch"))),
        (S("BoolFanNorm"), three),
        (S("OneStepBadRhs"), (S("Rejected"), S("endpoints"))),
        (S("OneStepBadProbe"), (S("Rejected"), S("endpoints"))),
        (S("OneStepBadCtor"), (S("Rejected"), S("endpoints"))),
    )], f"unexpected Controls: {rows}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    check(len(ex_lines) == 3, f"expected 3 lines from {EXAMPLE}, got {len(ex_lines)}")
    exp_subjs = [ex_lines[1]]

    base_ins, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"],
        runs, ["[(Ok)]"])
    rev_ins, rev_rss, rev_dt = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         hdr + "\n!(SubjectNormals (map-atom &subjects $s (norm-at $s)))\n"],
        runs, exp_subjs)
    raw_snippet = hdr + """
!(SubjectNormals (map-atom &subjects $s
  (let* (($expr (apply-head &head $s))
         ((Judged $_k $_g $r) (math:review &m (quote (type:normal $expr)))))
    (case $r (((Normal Nat $v) (Ok $v)) ($o (verdict $o)))))))
"""
    raw_ins, raw_rss, raw_dt = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", raw_snippet],
        runs, exp_subjs)
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== NATIVE PREPARED-HEAD EVALUATION COSTS (median of {runs} runs; frozen-header={base_ins/1e6:.2f}M) ===")
    print(f"  all_8_subjects_reviewer: {(rev_ins-base_ins)/1e6:+7.2f}M ins | proc_RSS {rev_rss/1024:5.1f} MiB | proc_sec {rev_dt:.3f}s")
    print(f"  all_8_subjects_review_m: {(raw_ins-base_ins)/1e6:+7.2f}M ins | proc_RSS {raw_rss/1024:5.1f} MiB | proc_sec {raw_dt:.3f}s")
    print(f"  dispatch_tree.metta:     {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    subjects = verify_surface_contract()
    verify_example(binary, subjects)
    verify_controls(binary)
    print("PASS: dispatch_tree example, independent Python evaluator (8 subjects), equations, one-step & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
