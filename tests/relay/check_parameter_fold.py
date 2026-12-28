"""Vector computation with parameters, open tails and local definitions."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/parameter_fold.metta"

DISALLOWED_CLIENT = frozenset({"add-atom", "remove-atom", "add-reduct", "Definition", "Opaque", "Ref"})


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def example_header():
    return example_parts()[0]


def contains_symbol(expr, names):
    if isinstance(expr, S):
        return expr.text if expr.text in names else None
    if isinstance(expr, tuple):
        for part in expr:
            hit = contains_symbol(part, names)
            if hit is not None:
                return hit
    return None


def contains_head(expr, target):
    if isinstance(expr, tuple) and expr:
        if expr[0] == S(target):
            return True
        return any(contains_head(part, target) for part in expr)
    return False


def peel_binders(expr, head):
    binders, cur = [], expr
    while isinstance(cur, tuple) and len(cur) == 4 and cur[0] == S(head) and isinstance(cur[1], S):
        binders.append((cur[1].text, cur[2]))
        cur = cur[3]
    return binders, cur


def peel_bare(expr, count):
    names, cur = [], expr
    for _ in range(count):
        check(isinstance(cur, tuple) and len(cur) == 3 and cur[0] == S("fn") and isinstance(cur[1], S),
              f"expected bare lambda (fn x body), got {cur!r}")
        names.append(cur[1].text)
        cur = cur[2]
    return names, cur


def swap_symbols(expr, a, b):
    if isinstance(expr, S):
        if expr.text == a:
            return S(b)
        if expr.text == b:
            return S(a)
        return expr
    if isinstance(expr, tuple):
        return tuple(swap_symbols(part, a, b) for part in expr)
    return expr


def audit_vec_decl(decl_body):
    expected, = parse_sexprs(
        "(Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0))) "
        "(Constructors "
        "(vnil (Pi A (Sort 0) (Vec A zero))) "
        "(vcons (Pi A (Sort 0) (Pi n Nat (Pi hd A (Pi tl (Vec A n) (Vec A (succ n)))))))))"
    )
    check(decl_body == expected, f"Vec declaration shape mismatch: {decl_body!r}")


def audit_indg_vec(expr, param, require_vcons_symbols, require_motive_symbols=()):
    check(isinstance(expr, tuple) and len(expr) == 7 and expr[:2] == (S("IndG"), S("Vec")),
          f"expected (IndG Vec ...), got {expr!r}")
    check(expr[2] == (S("Params"), param), f"expected (Params {param!r}), got {expr[2]!r}")
    m_vars, m_body = peel_bare(expr[3], 2)
    for sym in require_motive_symbols:
        name = m_vars[0] if sym == "$k" else sym
        check(contains_symbol(m_body, {name}) == name, f"motive must reference {name!r}: {m_body!r}")
    cases = expr[4]
    check(isinstance(cases, tuple) and len(cases) == 3 and cases[0] == S("Cases"), f"bad Cases: {cases!r}")
    c_nil, c_cons = cases[1], cases[2]
    check(isinstance(c_nil, tuple) and len(c_nil) == 3 and c_nil[:2] == (S("Case"), S("vnil")), f"bad Case vnil: {c_nil!r}")
    check(isinstance(c_cons, tuple) and len(c_cons) == 3 and c_cons[:2] == (S("Case"), S("vcons")), f"bad Case vcons: {c_cons!r}")
    vc_vars, vc_body = peel_bare(c_cons[2], 4)
    for sym in require_vcons_symbols:
        target = {"$k": vc_vars[0], "$hd": vc_vars[1], "$tl": vc_vars[2], "$ih": vc_vars[3]}.get(sym, sym)
        check(contains_symbol(vc_body, {target}) == target, f"Case vcons must use {target!r}: {vc_body!r}")
    check(isinstance(expr[5], tuple) and len(expr[5]) == 2 and expr[5][0] == S("Indices"), f"bad Indices: {expr[5]!r}")
    return expr[5][1], expr[6]


def verify_surface_contract():
    header_text, summary_text = example_parts()
    forms = parse_sexprs(header_text + "\n" + summary_text, source=str(EXAMPLE))
    for form in forms:
        hit = contains_symbol(form, DISALLOWED_CLIENT)
        check(hit is None, f"disallowed form {hit!r} in {EXAMPLE}")

    decls = [f for f in forms if isinstance(f, tuple) and len(f) == 3 and f[0] == S(":") and isinstance(f[1], S)]
    check(len(decls) == 1 and decls[0][1] == S("Vec"),
          f"expected single Vec declaration, got {[d[1].text for d in decls]}")
    audit_vec_decl(decls[0][2])

    bindings = {}
    for f in forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("bind!") and isinstance(f[1], S):
            name = f[1].text
            if name in ("&law-dfold", "&law-fusion", "&law-fusion-tail", "&false-order", "&univ-map-id"):
                check(isinstance(f[2], tuple) and len(f[2]) == 2 and f[2][0] == S("quote"), f"{name}: must be quoted")
                pair = f[2][1]
                check(isinstance(pair, tuple) and len(pair) == 3 and pair[0] == S("Has"), f"{name}: expected Has")
                check(name not in bindings, f"duplicate {name}")
                bindings[name] = pair
    check(set(bindings) == {"&law-dfold", "&law-fusion", "&law-fusion-tail", "&false-order", "&univ-map-id"},
          f"unexpected law bindings: {sorted(bindings)}")

    # 1. &law-dfold: dependent length-indexed motive (App P k), open tail xs on both LHS and neutral RHS.
    _, df_t, df_ty = bindings["&law-dfold"]
    df_bs, df_body = peel_binders(df_t, "fn")
    dfy_bs, df_id = peel_binders(df_ty, "Pi")
    check(df_bs == dfy_bs and [b[0] for b in df_bs] == ["A", "P", "step", "base", "n", "a", "b", "xs"]
          and df_bs[0] == ("A", (S("Sort"), 0)), f"&law-dfold binders mismatch: {df_bs}")
    check(isinstance(df_body, tuple) and df_body[0] == S("Refl") and isinstance(df_id, tuple)
          and len(df_id) == 4 and df_id[0] == S("Id") and df_id[3] == df_body[1], "&law-dfold must be Refl of Id")
    df_idx, df_subj = audit_indg_vec(df_id[2], S("A"), ("step", "$k", "$hd", "$ih"), ("P", "$k"))
    check(contains_symbol(df_idx, {"n"}) == "n" and contains_head(df_subj, "vcons")
          and contains_symbol(df_subj, {"a"}) == "a" and contains_symbol(df_subj, {"b"}) == "b"
          and contains_symbol(df_subj, {"xs"}) == "xs", "&law-dfold LHS must fold vcons a (vcons b xs)")
    check(contains_head(df_id[3], "IndG") and contains_symbol(df_id[3], {"xs"}) == "xs",
          "&law-dfold RHS must retain neutral IndG over xs")

    # 2. &law-fusion & &law-fusion-tail: genuinely nested IndG (outer fold on B over inner map on A).
    for name, need_tail in (("&law-fusion", False), ("&law-fusion-tail", True)):
        _, t, ty = bindings[name]
        bs, body = peel_binders(t, "fn")
        ybs, id_ty = peel_binders(ty, "Pi")
        expected_names = ["A", "B", "C", "f", "step", "base", "n", "a", "b", "xs"] if need_tail else [
            "A", "B", "C", "f", "step", "base", "a", "b"]
        check(bs == ybs and [b[0] for b in bs] == expected_names, f"{name} binders mismatch: {bs}")
        check(isinstance(body, tuple) and body[0] == S("Refl") and isinstance(id_ty, tuple)
              and len(id_ty) == 4 and id_ty[:2] == (S("Id"), S("C")) and id_ty[3] == body[1],
              f"{name} must be Refl of (Id C lhs rhs)")
        _, outer_subj = audit_indg_vec(id_ty[2], S("B"), ("step", "$hd", "$ih"), ("C",))
        _, inner_subj = audit_indg_vec(outer_subj, S("A"), ("vcons", "f", "$hd", "$ih"), ("Vec", "B", "$k"))
        check(contains_head(inner_subj, "vcons") and contains_symbol(inner_subj, {"a"}) == "a"
              and contains_symbol(inner_subj, {"b"}) == "b", f"{name} inner map must consume vcons with a, b")
        if need_tail:
            check(contains_symbol(inner_subj, {"xs"}) == "xs" and contains_head(id_ty[3], "IndG")
                  and contains_symbol(id_ty[3], {"xs"}) == "xs", f"{name} must preserve neutral tail xs")
        else:
            check(contains_head(inner_subj, "vnil") and not contains_head(id_ty[3], "IndG"),
                  "&law-fusion must fold closed [a, b] to step/f/base normal form")

    # 3. &false-order: exact same binders, carrier, and LHS as &law-fusion, with RHS literally swapping a <-> b.
    _, _, fus_ty = bindings["&law-fusion"]
    _, fal_t, fal_ty = bindings["&false-order"]
    fus_bs, fus_id = peel_binders(fus_ty, "Pi")
    fal_bs, fal_body = peel_binders(fal_t, "fn")
    faly_bs, fal_id = peel_binders(fal_ty, "Pi")
    check(fal_bs == faly_bs == fus_bs, "&false-order must match &law-fusion binder telescope")
    check(isinstance(fal_body, tuple) and fal_body[0] == S("Refl") and fal_id[3] == fal_body[1],
          "&false-order term must be Refl of its RHS")
    check(fal_id[:3] == fus_id[:3] and fal_id[3] == swap_symbols(fus_id[3], "a", "b")
          and fal_id[3] != fus_id[3], "&false-order must swap a <-> b on &law-fusion RHS")

    # 4. &univ-map-id: universal IndG Vec over xs with bare-motive J congruence.
    _, u_term, u_ty = bindings["&univ-map-id"]
    u_bs, u_body = peel_binders(u_term, "fn")
    uy_bs, uy_body = peel_binders(u_ty, "Pi")
    check(u_bs == uy_bs == [("A", (S("Sort"), 0)), ("n", S("Nat")), ("xs", (S("Vec"), S("A"), S("n")))],
          f"&univ-map-id binders mismatch: {u_bs}")
    _, u_subj = audit_indg_vec(u_body, S("A"), ("J", "$hd", "$tl", "$ih"), ("Id", "Vec", "IndG"))
    check(u_subj == S("xs"), "&univ-map-id must induct on xs")
    check(isinstance(uy_body, tuple) and len(uy_body) == 4 and uy_body[0] == S("Id")
          and uy_body[3] == S("xs") and contains_head(uy_body[2], "IndG"), f"&univ-map-id type mismatch: {uy_body!r}")

    # 5. Summary section must actually invoke principle:equations, interface:plan, and inspect-trans/route.
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    for req in ("principle:equations", "interface:plan", "inspect-trans", "inspect-route"):
        check(any(contains_symbol(sf, {req}) == req for sf in summary_forms),
              f"summary must invoke {req!r}, not hardcoded output")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 2, f"expected 2 summary rows, got {len(rows)}: {rows}")

    one = (S("succ"), S("zero"))
    two = (S("succ"), one)
    ok_under = (S("Ok"), S("Checked"), S("Under"), (S("Replayed"), S("True")), (S("Unchanged"), S("True")))

    check(rows[0] == (
        S("FoldLaws"),
        (S("VecEquations"), ((S("vnil"), S("Equal")), (S("vcons"), S("Equal")))),
        (S("DFold"), ok_under),
        (S("Fusion"), ok_under),
        (S("FusionTail"), ok_under),
        (S("UnivMapId"), ok_under),
        (S("FalseOrder"), (S("Stopped"), (S("Rejected"), S("endpoints")), S("SourceRefused"),
                           (S("SourceRefused"), (S("Rejected"), S("endpoints"))))),
    ), f"unexpected FoldLaws row: {rows[0]}")

    check(rows[1] == (
        S("ConcreteRuns"),
        (S("FusionRun"), (S("Refl"), (S("Pair"), one, two)), S("IndG"), S("IndG")),
        (S("UnivRun"), (S("Refl"), (S("vcons"), S("Nat"), S("zero"), S("zero"), (S("vnil"), S("Nat"))))),
    ), f"unexpected ConcreteRuns row: {rows[1]}")


def verify_adversarial(binary):
    # 1. Exact Vec descriptor, complete replay isolation, &false-order type well-formedness & counterexample
    #    separation, one-token changes, and bare versus annotated J motives.
    probe = example_header() + """
!(let* (($p-dfold (interface:translate-one &m &law-dfold 5000000))
        ($p-univ (interface:translate-one &m &univ-map-id 5000000))
        ((Translation $uk $usl $us $ud $ua) $p-univ)
        ((Translation $_dk $_dsl $_ds $_dd $da) $p-dfold)
        ((Has $_ft $fal-T) &false-order)
        ((Has $fus-t $fus-T) &law-fusion)
        ($j-bare (quote (Has
          (fn x Nat (fn y Nat (fn q (Id Nat x y)
            (J Nat x (fn z (fn r (Id Nat (succ x) (succ z)))) (Refl (succ x)) y q))))
          (Pi x Nat (Pi y Nat (Pi q (Id Nat x y) (Id Nat (succ x) (succ y))))))))
        ($j-ann (quote (Has
          (fn x Nat (fn y Nat (fn q (Id Nat x y)
            (J Nat x (fn z Nat (fn r (Id Nat x z) (Id Nat (succ x) (succ z)))) (Refl (succ x)) y q))))
          (Pi x Nat (Pi y Nat (Pi q (Id Nat x y) (Id Nat (succ x) (succ y)))))))))
   (Adversarial
     (FullInduction (type:induction Vec))
     (FalseTypeInfer (type:infer $fal-T))
     (CounterexampleSep
       (type:normal (App (App (App (App (App (App (App (App (Ann $fus-T $fus-t)
         Nat) Nat) (Sigma u Nat Nat))
         (fn x Nat (succ x)))
         (fn y Nat (fn acc (Sigma u Nat Nat) (Pair y (Fst acc)))))
         (Pair zero zero)) zero) (succ zero)))
       (type:normal (App (App (App (App (App (App (App (App
         (fn A (Sort 0) (fn B (Sort 0) (fn C (Sort 0)
           (fn f (Pi x A B) (fn step (Pi y B (Pi acc C C)) (fn base C (fn a A (fn b A
             (App (App step (App f b)) (App (App step (App f a)) base))))))))))
         Nat) Nat) (Sigma u Nat Nat))
         (fn x Nat (succ x)))
         (fn y Nat (fn acc (Sigma u Nat Nat) (Pair y (Fst acc)))))
         (Pair zero zero)) zero) (succ zero))))
     (ReplayControls
       (interface:replay &m &law-dfold $p-univ 5000000)
       (interface:replay &m &univ-map-id (Translation $uk $usl $us $ud $da) 5000000)
       (interface:replay &m &univ-map-id (Translation "0000" $usl $us $ud $ua) 5000000)
       (interface:replay &m &univ-map-id (Translation $uk $usl $us (quote (Has zero Nat)) $ua) 5000000)
       (interface:replay &m &univ-map-id $p-univ 0))
     (NegShiftedIndex (verdict (type:check
       (fn A (Sort 0) (fn B (Sort 0) (fn step (Pi x A (Pi acc B B)) (fn base B (fn a A
         (IndG Vec (Params A) (fn k (fn v B))
           (Cases (Case vnil base) (Case vcons (fn k (fn h (fn t (fn r (App (App step h) r)))))))
           (Indices zero) (vcons A zero a (vnil A))))))))
       (Pi A (Sort 0) (Pi B (Sort 0) (Pi step (Pi x A (Pi acc B B)) (Pi base B (Pi a A B))))))))
     (PosShiftedIndex (verdict (type:check
       (fn A (Sort 0) (fn B (Sort 0) (fn step (Pi x A (Pi acc B B)) (fn base B (fn a A
         (IndG Vec (Params A) (fn k (fn v B))
           (Cases (Case vnil base) (Case vcons (fn k (fn h (fn t (fn r (App (App step h) r)))))))
           (Indices (succ zero)) (vcons A zero a (vnil A))))))))
       (Pi A (Sort 0) (Pi B (Sort 0) (Pi step (Pi x A (Pi acc B B)) (Pi base B (Pi a A B))))))))
     (NegWrongParam (verdict (type:check
       (fn A (Sort 0) (fn B (Sort 0) (fn a A
         (IndG Vec (Params B) (fn k (fn v Nat))
           (Cases (Case vnil zero) (Case vcons (fn k (fn h (fn t (fn r (succ r)))))))
           (Indices (succ zero)) (vcons A zero a (vnil A))))))
       (Pi A (Sort 0) (Pi B (Sort 0) (Pi a A Nat))))))
     (PosWrongParam (verdict (type:check
       (fn A (Sort 0) (fn B (Sort 0) (fn a A
         (IndG Vec (Params A) (fn k (fn v Nat))
           (Cases (Case vnil zero) (Case vcons (fn k (fn h (fn t (fn r (succ r)))))))
           (Indices (succ zero)) (vcons A zero a (vnil A))))))
       (Pi A (Sort 0) (Pi B (Sort 0) (Pi a A Nat))))))
     (BareJMotiveOk (inspect-trans $j-bare))
     (AnnotatedJMotive (inspect-trans $j-ann))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    one = (S("succ"), S("zero"))
    two = (S("succ"), one)
    expected_ind, = parse_sexprs(
        "(Induction Vec (Inductive 1 (Pi (Sort 0) (Pi Nat (Sort 0))) "
        "(Constructors "
        "(vnil (Pi (Sort 0) (Vec (idx 0) zero)) (Fields)) "
        "(vcons (Pi (Sort 0) (Pi Nat (Pi (idx 1) (Pi (Vec (idx 2) (idx 1)) "
        "(Vec (idx 3) (succ (idx 2))))))) (Fields Data Data Child)))))"
    )
    sigma_nat = (S("Sigma"), S("Nat"), S("Nat"))
    pair_12 = (S("Pair"), one, two)
    pair_21 = (S("Pair"), two, one)
    check(rows[0] == (
        S("Adversarial"),
        (S("FullInduction"), expected_ind),
        (S("FalseTypeInfer"), (S("Typed"), (S("Sort"), 1))),
        (S("CounterexampleSep"),
         (S("Normal"), (S("Id"), sigma_nat, pair_12, pair_12), (S("Refl"), pair_12)),
         (S("Normal"), sigma_nat, pair_21)),
        (S("ReplayControls"),
         (S("Rejected"), S("source")),
         (S("Rejected"), S("article")),
         S("ChangedSignature"),
         (S("Rejected"), S("article")),
         (S("Pending"), S("budget"))),
        (S("NegShiftedIndex"), (S("Rejected"), S("type-mismatch"))),
        (S("PosShiftedIndex"), S("Checked")),
        (S("NegWrongParam"), (S("Rejected"), S("type-mismatch"))),
        (S("PosWrongParam"), S("Checked")),
        (S("BareJMotiveOk"), (S("Ok"), S("Checked"), S("Has"), (S("Replayed"), S("True")), (S("Unchanged"), S("True")))),
        (S("AnnotatedJMotive"), (S("Ok"), S("Checked"), S("Has"), (S("Replayed"), S("True")), (S("Unchanged"), S("True")))),
    ), f"unexpected Adversarial result: {rows[0]}")

    # 2. The definition supplies the only occurrence of the induction
    #    operation. Both output endpoints must retain the named call.
    ref_probe = """
!(import! &self interface)
!(import-as! &self mathematics math)
(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
  (Constructors
    (vnil (Pi A (Sort 0) (Vec A zero)))
    (vcons (Pi A (Sort 0) (Pi n Nat (Pi hd A (Pi tl (Vec A n) (Vec A (succ n))))))))))
(: vfold (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi step (Pi x A (Pi acc B B)) (Pi base B (Pi n Nat (Pi xs (Vec A n) B))))))
  (fn A (fn B (fn step (fn base (fn n (fn xs
    (IndG Vec (Params A) (fn k (fn v B))
      (Cases (Case vnil base) (Case vcons (fn k (fn h (fn t (fn r (App (App step h) r)))))))
      (Indices n) xs)))))))))
!(bind! &mr (math:freeze))
!(bind! &ref-law (quote (Has
  (fn A (Sort 0) (fn B (Sort 0) (fn step (Pi x A (Pi acc B B)) (fn base B (fn a A
    (Refl (App (App step a) base)))))))
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi step (Pi x A (Pi acc B B)) (Pi base B (Pi a A
    (Id B (Ref vfold A B step base (succ zero) (vcons A zero a (vnil A)))
          (App (App step a) base))))))))))
!(let* (((Has $t $T) &ref-law)
        ((Judged $_k $_g $nat) (math:review &mr (quote (type:check $t $T))))
        ($tr (interface:translate-one &mr &ref-law 5000000)))
   (let (Translation $key $slots $src $dst $article) $tr
      (Named (car-atom $nat) (== $src &ref-law) (== $src $dst)
          (== $tr (interface:replay &mr &ref-law $tr 5000000))
          (map-atom $slots (Slot $name $role $type) $name))))
"""
    ref_rows = [parse_row(r) for r in run(binary, ref_probe)]
    expected, = parse_sexprs("(Named Checked True True True (Vec vnil vcons (Eliminate Vec (vnil vcons)) vfold))")
    check(ref_rows == [expected], f"unexpected named translation: {ref_rows}")


def native_only_header():
    """Header stripped of interface/principle/mathematics imports for uninflated native type:check costs."""
    body = example_header().split("(= (inspect-route", 1)[0]
    lines = [
        line for line in body.splitlines()
        if not line.startswith(("!(import!", "!(import-as!", "!(bind! &m "))
    ]
    return "\n".join(lines) + "\n!(bind! &zero (quote (Has zero Nat)))\n"


def run_comparison(binary, runs):
    nat_hdr = native_only_header()
    cbase, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         nat_hdr + "\n!(let (Has $t $ty) &zero (verdict (type:check $t $ty)))\n"], runs, ["[Checked]"])
    print(f"\n=== NATIVE TYPE:CHECK COSTS (median of {runs} runs; native check-zero={cbase/1e6:.2f}M) ===")
    print(f"  {'case':18s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, name in [
        ("dfold_check", "&law-dfold"),
        ("fusion_check", "&law-fusion"),
        ("fusion_tail_check", "&law-fusion-tail"),
        ("univ_map_id_check", "&univ-map-id"),
    ]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e",
             nat_hdr + f"\n!(let (Has $t $ty) {name} (verdict (type:check $t $ty)))\n"], runs, ["[Checked]"])
        print(f"  {label:18s} {ins/1e6:9.2f} {(ins-cbase)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    hdr = example_header() + "\n!(bind! &zero (quote (Has zero Nat)))\n"
    tbase, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e",
         hdr + "\n!(car-atom (interface:translate-one &m &zero 5000000))\n"], runs, ["[Translation]"])
    print(f"\n=== INTERFACE:TRANSLATE-ONE COSTS (median of {runs} runs; translate-zero={tbase/1e6:.2f}M) ===")
    print(f"  {'case':18s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, name in [
        ("dfold_trans", "&law-dfold"),
        ("fusion_trans", "&law-fusion"),
        ("fusion_tail_trans", "&law-fusion-tail"),
        ("univ_map_id_trans", "&univ-map-id"),
    ]:
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e",
             hdr + f"\n!(car-atom (interface:translate-one &m {name} 5000000))\n"], runs, ["[Translation]"])
        print(f"  {label:18s} {ins/1e6:9.2f} {(ins-tbase)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n  parameter_fold.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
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
    print("PASS: parameter_fold, vector laws, order, written motives and named fold replay")
    if args.bench:
        run_comparison(binary, args.runs)


if __name__ == "__main__":
    main()
