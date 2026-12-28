"""Verify examples/relay/reply_depth.metta, dependent-pair IndG iota laws, and negative controls."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/reply_depth.metta"

RESERVED = frozenset({
    "Has", "Pi", "Sigma", "Id", "Refl", "fn", "Nat", "zero", "succ",
    "Sort", "Bool", "True", "False", "Reply", "leaf", "fork", "Pair",
    "Fst", "Snd", "Inductive", "Constructors",
    "IndG", "Params", "Cases", "Case", "Indices", "App", "J",
    "Ref", "Ann", "Code", "Unquote", "CodeApp", "quote", "Lam", "idx",
})

DISALLOWED_CLIENT = frozenset({"import!", "import-as!", "add-atom", "Definition", "Opaque", "Ref", "J"})


def example_header():
    marker = "; 1. Family induction shape"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)[0]


def contains_symbol(expr, names):
    if isinstance(expr, S):
        return expr.text if expr.text in names else None
    if isinstance(expr, tuple):
        for part in expr:
            hit = contains_symbol(part, names)
            if hit is not None:
                return hit
    return None


def unwrap_bare(expr, count, ctx, forbidden):
    names, seen, cur = [], set(forbidden), expr
    for i in range(count):
        check(isinstance(cur, tuple) and len(cur) == 3 and cur[0] == S("fn") and isinstance(cur[1], S),
              f"{ctx}: binder #{i + 1} must be bare (fn x body), got {cur!r}")
        name = cur[1].text
        check(name not in RESERVED and name not in seen, f"{ctx}: illegal/shadowing binder {name!r}")
        names.append(name)
        seen.add(name)
        cur = cur[2]
    return names, cur


def audit_nat(expr, bound):
    if isinstance(expr, S):
        if expr.text == "zero":
            return set()
        check(expr.text in bound, f"disallowed Nat symbol {expr.text!r} (bound={sorted(bound)})")
        return {expr.text}
    check(isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"),
          f"unexpected Nat expression: {expr!r}")
    return audit_nat(expr[1], bound)


def audit_fork_body(expr, h_name, ih_name):
    """Audit Case fork body; return (ih_calls, vars_passed_to_ih)."""
    if isinstance(expr, S):
        check(expr.text in ("zero", h_name), f"disallowed fork-body symbol {expr.text!r}")
        return 0, set()
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"unexpected fork-body node: {expr!r}")
    head = expr[0].text
    if head == "succ" and len(expr) == 2:
        return audit_fork_body(expr[1], h_name, ih_name)
    if head == "App" and len(expr) == 3:
        check(expr[1] == S(ih_name), f"Case fork App must call ih {ih_name!r}, got {expr!r}")
        return 1, audit_nat(expr[2], {h_name})
    raise AssertionError(f"disallowed fork-body form: {expr!r}")


def audit_indg_header(indg, forbidden):
    check(isinstance(indg, tuple) and len(indg) == 7 and indg[0] == S("IndG") and indg[1] == S("Reply"),
          f"expected (IndG Reply ...), got {indg!r}")
    params, motive, cases, indices, subject = indg[2], indg[3], indg[4], indg[5], indg[6]
    check(params == (S("Params"), S("Nat")), f"expected (Params Nat), got {params!r}")
    _, m_body = unwrap_bare(motive, 2, "motive", forbidden)
    check(m_body == S("Nat"), f"motive must return Nat, got {m_body!r}")
    check(isinstance(cases, tuple) and len(cases) == 3 and cases[0] == S("Cases"), f"bad Cases: {cases!r}")
    c_leaf, c_fork = cases[1], cases[2]
    check(isinstance(c_leaf, tuple) and len(c_leaf) == 3 and c_leaf[:2] == (S("Case"), S("leaf")), f"bad Case leaf: {c_leaf!r}")
    l_vars, l_body = unwrap_bare(c_leaf[2], 2, "Case leaf", forbidden)
    check(l_vars[1] in audit_nat(l_body, {l_vars[1]}), "Case leaf must use payload")
    check(isinstance(c_fork, tuple) and len(c_fork) == 3 and c_fork[:2] == (S("Case"), S("fork")), f"bad Case fork: {c_fork!r}")
    f_vars, f_body = unwrap_bare(c_fork[2], 3, "Case fork", forbidden)
    ih_calls, ih_arg_vars = audit_fork_body(f_body, f_vars[0], f_vars[2])
    check(ih_calls >= 1 and f_vars[0] in ih_arg_vars, "Case fork must apply ih to h")
    check(isinstance(indices, tuple) and len(indices) == 2 and indices[0] == S("Indices"), f"bad Indices: {indices!r}")
    return motive, cases, indices[1], subject


def audit_subject(expr, nat_bound, reply_vars=frozenset(), require_req_use=False):
    """Audit Reply subject; return (fork_count, used_nat_vars, used_reply_vars)."""
    if isinstance(expr, S) and expr.text in reply_vars:
        return 0, set(), {expr.text}
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad Reply subject: {expr!r}")
    head = expr[0].text
    if head == "leaf":
        check(len(expr) == 4 and expr[1] == S("Nat"), f"bad leaf: {expr!r}")
        return 0, audit_nat(expr[2], nat_bound) | audit_nat(expr[3], nat_bound), set()
    if head == "fork":
        check(len(expr) == 4 and expr[1] == S("Nat"), f"bad fork: {expr!r}")
        used_n = audit_nat(expr[2], nat_bound)
        fn_arg = expr[3]
        check(isinstance(fn_arg, tuple) and len(fn_arg) == 4 and fn_arg[0] == S("fn")
              and isinstance(fn_arg[1], S) and fn_arg[2] == S("Nat"), f"fork child must be (fn req Nat ...): {fn_arg!r}")
        b = fn_arg[1].text
        check(b not in RESERVED and b not in nat_bound and b not in reply_vars, f"bad/shadowing fork binder {b!r}")
        pair = fn_arg[3]
        check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Pair"), f"fork must return Pair: {pair!r}")
        used_h = audit_nat(pair[1], nat_bound | {b})
        forks, sub_n, sub_r = audit_subject(pair[2], nat_bound | {b}, reply_vars, require_req_use)
        if require_req_use:
            check(b in used_h and b in sub_n, f"fork function must depend on {b!r} in horizon and child")
        return 1 + forks, used_n | ((used_h | sub_n) - {b}), sub_r
    raise AssertionError(f"disallowed Reply constructor: {expr!r}")


def audit_reply_decl(decl_body):
    check(isinstance(decl_body, tuple) and len(decl_body) == 4 and decl_body[:2] == (S("Inductive"), 1),
          f"Reply must be (Inductive 1 ...), got {decl_body!r}")
    sig, ctors = decl_body[2], decl_body[3]
    check(isinstance(sig, tuple) and len(sig) == 4 and sig[0] == S("Pi") and sig[2] == (S("Sort"), 0)
          and isinstance(sig[3], tuple) and len(sig[3]) == 4 and sig[3][0] == S("Pi")
          and sig[3][2] == S("Nat") and sig[3][3] == (S("Sort"), 0), f"bad Reply signature: {sig!r}")
    check(isinstance(ctors, tuple) and len(ctors) == 3 and ctors[0] == S("Constructors"), f"bad Constructors: {ctors!r}")
    leaf_c, fork_c = ctors[1], ctors[2]
    check(isinstance(leaf_c, tuple) and len(leaf_c) == 2 and leaf_c[0] == S("leaf"), f"bad leaf ctor: {leaf_c!r}")
    check(isinstance(fork_c, tuple) and len(fork_c) == 2 and fork_c[0] == S("fork"), f"bad fork ctor: {fork_c!r}")
    # Verify fork carries (Pi req Nat (Sigma k Nat (Reply A k))) with k bound by Sigma.
    f_ty = fork_c[1]
    check(isinstance(f_ty, tuple) and len(f_ty) == 4 and f_ty[0] == S("Pi") and f_ty[2] == (S("Sort"), 0),
          f"bad fork param Pi: {f_ty!r}")
    a_sym = f_ty[1]
    f_h = f_ty[3]
    check(isinstance(f_h, tuple) and len(f_h) == 4 and f_h[0] == S("Pi") and f_h[2] == S("Nat"),
          f"bad fork h Pi: {f_h!r}")
    f_next = f_h[3]
    check(isinstance(f_next, tuple) and len(f_next) == 4 and f_next[0] == S("Pi"), f"bad fork next Pi: {f_next!r}")
    next_ty = f_next[2]
    check(isinstance(next_ty, tuple) and len(next_ty) == 4 and next_ty[0] == S("Pi") and next_ty[2] == S("Nat"),
          f"fork next must take Nat input: {next_ty!r}")
    sig_pair = next_ty[3]
    check(isinstance(sig_pair, tuple) and len(sig_pair) == 4 and sig_pair[0] == S("Sigma")
          and isinstance(sig_pair[1], S) and sig_pair[2] == S("Nat")
          and sig_pair[3] == (S("Reply"), a_sym, sig_pair[1]),
          f"fork next must return dependent (Sigma k Nat (Reply A k)), got {sig_pair!r}")


def verify_surface_contract():
    forms = parse_sexprs(EXAMPLE.read_text(), source=str(EXAMPLE))
    for form in forms:
        hit = contains_symbol(form, DISALLOWED_CLIENT)
        check(hit is None, f"disallowed client form {hit!r} in {EXAMPLE}")

    decls = [f for f in forms if isinstance(f, tuple) and len(f) == 3 and f[0] == S(":") and isinstance(f[1], S)]
    check(len(decls) == 1 and decls[0][1] == S("Reply"),
          f"client must declare only Reply, got {[d[1].text for d in decls]}")
    audit_reply_decl(decls[0][2])

    pairs = {}
    for f in forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("bind!") and isinstance(f[1], S):
            name = f[1].text
            if name in ("&law", "&neutral"):
                check(isinstance(f[2], tuple) and len(f[2]) == 2 and f[2][0] == S("quote"), f"{name}: must be quoted")
                pair = f[2][1]
                check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Has"), f"{name}: expected Has")
                check(name not in pairs, f"duplicate {name}")
                pairs[name] = pair
    check(set(pairs) == {"&law", "&neutral"}, f"expected &law and &neutral, got {sorted(pairs)}")

    # Audit &law: (Has (fn x Nat (Refl rhs)) (Pi x Nat (Id Nat (IndG ...) rhs))) relying on iota.
    _, lw_term, lw_ty = pairs["&law"]
    check(isinstance(lw_term, tuple) and len(lw_term) == 4 and lw_term[0] == S("fn")
          and isinstance(lw_term[1], S) and lw_term[2] == S("Nat"), f"bad &law term: {lw_term!r}")
    x = lw_term[1]
    check(x.text not in RESERVED, f"bad &law binder {x.text!r}")
    check(isinstance(lw_term[3], tuple) and len(lw_term[3]) == 2 and lw_term[3][0] == S("Refl"), "&law must be Refl")
    lw_rhs = lw_term[3][1]
    check(isinstance(lw_ty, tuple) and len(lw_ty) == 4 and lw_ty[:3] == (S("Pi"), x, S("Nat")), f"bad &law type: {lw_ty!r}")
    lw_id = lw_ty[3]
    check(isinstance(lw_id, tuple) and len(lw_id) == 4 and lw_id[:2] == (S("Id"), S("Nat")) and lw_id[3] == lw_rhs,
          f"&law body must be (Id Nat IndG rhs), got {lw_id!r}")
    _, _, lw_idx, lw_subj = audit_indg_header(lw_id[2], {x.text})
    check(x.text in audit_nat(lw_idx, {x.text}), "&law IndG index must mention x")
    check(x.text in audit_nat(lw_rhs, {x.text}), "&law RHS must depend on x")
    forks, used_n, _ = audit_subject(lw_subj, {x.text}, require_req_use=True)
    check(forks >= 1 and x.text in used_n and lw_id[2] != lw_rhs, "&law must iota-reduce a constructed fork with x")

    # Audit &neutral: (Has (fn x Nat (fn r (Reply Nat x) (Refl (succ (IndG ... r))))) ...)
    _, nt_term, nt_ty = pairs["&neutral"]
    check(isinstance(nt_term, tuple) and len(nt_term) == 4 and nt_term[0] == S("fn")
          and isinstance(nt_term[1], S) and nt_term[2] == S("Nat"), f"bad &neutral outer term: {nt_term!r}")
    nx = nt_term[1]
    inner = nt_term[3]
    check(isinstance(inner, tuple) and len(inner) == 4 and inner[0] == S("fn")
          and isinstance(inner[1], S) and inner[2] == (S("Reply"), S("Nat"), nx), f"bad &neutral inner term: {inner!r}")
    nr = inner[1]
    check(nx.text not in RESERVED and nr.text not in RESERVED and nx != nr, "bad &neutral binders")
    check(isinstance(inner[3], tuple) and len(inner[3]) == 2 and inner[3][0] == S("Refl"), "&neutral must be Refl")
    nt_rhs = inner[3][1]
    check(isinstance(nt_ty, tuple) and len(nt_ty) == 4 and nt_ty[:3] == (S("Pi"), nx, S("Nat"))
          and isinstance(nt_ty[3], tuple) and len(nt_ty[3]) == 4
          and nt_ty[3][:3] == (S("Pi"), nr, (S("Reply"), S("Nat"), nx)), f"bad &neutral type: {nt_ty!r}")
    nt_id = nt_ty[3][3]
    check(isinstance(nt_id, tuple) and len(nt_id) == 4 and nt_id[:2] == (S("Id"), S("Nat")) and nt_id[3] == nt_rhs,
          f"bad &neutral Id: {nt_id!r}")
    nt_motive, nt_cases, nt_idx, nt_subj = audit_indg_header(nt_id[2], {nx.text, nr.text})
    check(nx.text in audit_nat(nt_idx, {nx.text}), "&neutral LHS IndG index must mention x")
    n_forks, _, used_r = audit_subject(nt_subj, {nx.text}, {nr.text})
    check(n_forks >= 1 and nr.text in used_r, "&neutral LHS must wrap neutral subject r in a fork")
    check(isinstance(nt_rhs, tuple) and len(nt_rhs) == 2 and nt_rhs[0] == S("succ"), "&neutral RHS must be (succ IndG)")
    rhs_motive, rhs_cases, rhs_idx, rhs_subj = audit_indg_header(nt_rhs[1], {nx.text, nr.text})
    check(nt_motive == rhs_motive and nt_cases == rhs_cases, "&neutral LHS and RHS must share motive and Cases")
    check(rhs_idx == nx and rhs_subj == nr, "&neutral RHS must be neutral IndG on r")


def verify_example(binary):
    records = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(records) == 2, f"expected 2 summary rows, got {len(records)}: {records}")
    four = (S("succ"), (S("succ"), (S("succ"), (S("succ"), S("zero")))))

    check(records[0] == (
        S("ReplyLaws"),
        (S("InductionHead"), S("Induction")),
        (S("CheckLaw"), S("Checked")),
        (S("CheckNeutral"), S("Checked")),
        (S("LawNorm"), (S("ReflOf"), (S("Chain"), 4, (S("Bound"), 0)))),
        (S("NeutralNorm"), (S("ReflOf"), (S("Chain"), 1,
            (S("NeutralIndG"), (S("Leaf"), S("IndG")), (S("Leaf"), S("Reply")), (S("Bound"), 0))))),
        (S("LeafChangedFork"), S("Checked")),
        (S("ClosedAtZero"), S("True"), (S("Refl"), four)),
    ), f"unexpected ReplyLaws row: {records[0]}")

    check(records[1] == (
        S("Negatives"),
        (S("WrongRhs"), (S("Rejected"), S("endpoints"))),
        (S("NeutralChangedLeaf"), (S("Rejected"), S("endpoints"))),
        (S("ShiftedPairHorizon"), (S("Rejected"), S("type-mismatch"))),
        (S("ShiftedIndGIndex"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongParam"), (S("Rejected"), S("type-mismatch"))),
    ), f"unexpected Negatives row: {records[1]}")


def verify_adversarial(binary):
    probe = example_header() + """
!(let* (((Has $lw $tlw) &law)
        ((Preserved $clw1) (recheck-at (quote (App (Ann $tlw $lw) (succ zero)))
          (quote (Id Nat (succ (succ (succ (succ (succ zero)))))
                         (succ (succ (succ (succ (succ zero))))))))))
   (Adversarial
     (FullInduction (type:induction Reply))
     (PosShiftedPairHorizon (verdict (type:check
       (fn x Nat (IndG Reply (Params Nat) (fn i (fn r Nat))
         (Cases (Case leaf (fn h (fn val val)))
                (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices (succ x)) (fork Nat x (fn req Nat (Pair req (leaf Nat req req))))))
       (Pi x Nat Nat))))
     (PosShiftedIndGIndex (verdict (type:check
       (fn x Nat (IndG Reply (Params Nat) (fn i (fn r Nat))
         (Cases (Case leaf (fn h (fn val val)))
                (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices (succ x)) (fork Nat x (fn req Nat (Pair req (leaf Nat req req))))))
       (Pi x Nat Nat))))
     (PosWrongParam (verdict (type:check
       (fn x Nat (IndG Reply (Params Nat) (fn i (fn r Nat))
         (Cases (Case leaf (fn h (fn val zero)))
                (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
         (Indices x) (leaf Nat x x)))
       (Pi x Nat Nat))))
     (PosNeutralChangedLeaf (verdict (type:check
       (fn x Nat (fn r (Reply Nat x)
         (Refl (succ (IndG Reply (Params Nat) (fn i (fn t Nat))
           (Cases (Case leaf (fn h (fn val (succ val))))
                  (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices x) r)))))
       (Pi x Nat (Pi r (Reply Nat x)
         (Id Nat
           (IndG Reply (Params Nat) (fn i (fn t Nat))
             (Cases (Case leaf (fn h (fn val (succ val))))
                    (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
             (Indices (succ x)) (fork Nat x (fn req Nat (Pair x r))))
           (succ (IndG Reply (Params Nat) (fn i (fn t Nat))
             (Cases (Case leaf (fn h (fn val (succ val))))
                    (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
             (Indices x) r))))))))
     (BoolParametric (verdict (type:check
       (fn x Nat (Refl (succ zero)))
       (Pi x Nat (Id Nat
         (IndG Reply (Params Bool) (fn i (fn r Nat))
           (Cases (Case leaf (fn h (fn val zero)))
                  (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices (succ x)) (fork Bool x (fn req Nat (Pair req (leaf Bool req True)))))
         (succ zero))))))
     (ForkContributes (verdict (type:check
       (fn x Nat (Refl (succ (succ (succ (succ x))))))
       (Pi x Nat (Id Nat
         (IndG Reply (Params Nat) (fn i (fn r Nat))
           (Cases (Case leaf (fn h (fn val val)))
                  (Case fork (fn h (fn next (fn ih (App ih h))))))
           (Indices (succ x))
           (fork Nat x (fn req Nat (Pair (succ (succ req))
             (fork Nat (succ req) (fn sub Nat (Pair sub (leaf Nat sub (succ sub)))))))))
         (succ (succ (succ (succ x)))))))))
     (LeafPayloadContributes (verdict (type:check
       (fn x Nat (Refl (succ (succ (succ (succ x))))))
       (Pi x Nat (Id Nat
         (IndG Reply (Params Nat) (fn i (fn r Nat))
           (Cases (Case leaf (fn h (fn val val)))
                  (Case fork (fn h (fn next (fn ih (succ (App ih h)))))))
           (Indices (succ x))
           (fork Nat x (fn req Nat (Pair (succ (succ req))
             (fork Nat (succ req) (fn sub Nat (Pair sub (leaf Nat sub sub))))))))
         (succ (succ (succ (succ x)))))))))
     (ClosedAtOne $clw1)))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    five = (S("succ"), (S("succ"), (S("succ"), (S("succ"), (S("succ"), S("zero"))))))
    expected_ind, = parse_sexprs(
        "(Induction Reply (Inductive 1 (Pi (Sort 0) (Pi Nat (Sort 0))) "
        "(Constructors "
        "(leaf (Pi (Sort 0) (Pi Nat (Pi (idx 1) (Reply (idx 2) (idx 1))))) (Fields Data Data)) "
        "(fork (Pi (Sort 0) (Pi Nat (Pi (Pi Nat (Sigma Nat (Reply (idx 3) (idx 0)))) "
        "(Reply (idx 2) (succ (idx 1)))))) (Fields Data (Each (Components Data Child)))))))"
    )
    check(rows[0] == (
        S("Adversarial"),
        (S("FullInduction"), expected_ind),
        (S("PosShiftedPairHorizon"), S("Checked")),
        (S("PosShiftedIndGIndex"), S("Checked")),
        (S("PosWrongParam"), S("Checked")),
        (S("PosNeutralChangedLeaf"), S("Checked")),
        (S("BoolParametric"), S("Checked")),
        (S("ForkContributes"), (S("Rejected"), S("endpoints"))),
        (S("LeafPayloadContributes"), (S("Rejected"), S("endpoints"))),
        (S("ClosedAtOne"), (S("Refl"), five)),
    ), f"unexpected Adversarial result: {rows[0]}")


def run_comparison(binary, runs):
    hdr = example_header() + "\n!(bind! &zero (quote (Has zero Nat)))\n"
    cbase, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         hdr + "\n!(let (Has $t $ty) &zero (verdict (type:check $t $ty)))\n"], runs, ["[Checked]"])
    print(f"\n=== TYPE:CHECK COSTS (median of {runs} runs; check-zero admit={cbase/1e6:.2f}M) ===")
    print(f"  {'case':18s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, name in [("law_check", "&law"), ("neutral_check", "&neutral")]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e",
             hdr + f"\n!(let (Has $t $ty) {name} (verdict (type:check $t $ty)))\n"], runs, ["[Checked]"])
        print(f"  {label:18s} {ins/1e6:9.2f} {(ins-cbase)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    rbase, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         hdr + "\n!(let (Has $t $ty) &zero (car-atom (recheck-at $t $ty)))\n"], runs, ["[Preserved]"])
    print(f"\n=== RECHECK-AT COSTS (median of {runs} runs; recheck-zero admit={rbase/1e6:.2f}M) ===")
    print(f"  {'case':18s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, name in [("law_recheck", "&law"), ("neutral_recheck", "&neutral")]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e",
             hdr + f"\n!(let (Has $t $ty) {name} (car-atom (recheck-at $t $ty)))\n"], runs, ["[Preserved]"])
        print(f"  {label:18s} {ins/1e6:9.2f} {(ins-rbase)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n  reply_depth.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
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
    print("PASS: reply_depth example, dependent-pair IndG iota laws & negative controls")
    if args.bench:
        run_comparison(binary, args.runs)


if __name__ == "__main__":
    main()
