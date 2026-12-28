"""Verify examples/relay/question_fold.metta via independent Python fold semantics, AST checks & probes."""
import argparse
from pathlib import Path
from check_computed_protocol import peano_to_int, to_db
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/question_fold.metta"
DISALLOWED = frozenset({"add-atom", "remove-atom", "add-reduct", "add-atoms", "remove-all-atoms",
                        "change-state!", "new-state", "import!", "import-as!"})
BUILTINS = frozenset({"if", "case", "==", "and", "or", "not", "let", "let*", "fn", "quote", "bind!", "size-atom",
                      "map-atom", "foldl-atom", "car-atom", "cdr-atom", "get-metatype", "type:check", "type:spine", "type:normal"})

ADD_SRC = "(fn a Nat (fn b Nat (IndG Nat (Params) (fn k Nat) (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih))))) (Indices) a)))"
Q_SRC = (f"(fn n Nat (IndG Nat (Params) (fn _ (Pi acc Nat (Sort 0))) (Cases"
         f" (Case zero (fn acc Nat (Sigma total Nat (Id Nat total acc))))"
         f" (Case succ (fn k (fn ih (fn acc Nat (Pi x Nat (App ih (App (App {ADD_SRC} acc) x)))))))) (Indices) n))")
ASK_SRC = (f"(fn n Nat (IndG Nat (Params) (fn k (Pi acc Nat (App (App {Q_SRC} k) acc))) (Cases"
           f" (Case zero (fn acc Nat (Pair acc (Refl acc))))"
           f" (Case succ (fn k (fn ih (fn acc Nat (fn x Nat (App ih (App (App {ADD_SRC} acc) x)))))))) (Indices) n))")

EXP_ADD, EXP_Q, EXP_ASK = to_db(parse_sexprs(ADD_SRC)[0]), to_db(parse_sexprs(Q_SRC)[0]), to_db(parse_sexprs(ASK_SRC)[0])
EXP_Q_TY = to_db(parse_sexprs("(Pi n Nat (Pi acc Nat (Sort 0)))")[0])
EXP_ASK_TY = to_db(parse_sexprs(f"(Pi n Nat (Pi acc Nat (App (App {Q_SRC} n) acc)))")[0])
EXP_DIR2 = to_db(parse_sexprs(f"(fn x Nat (fn y Nat (Pair (App (App {ADD_SRC} x) y) (Refl (App (App {ADD_SRC} x) y)))))")[0])
EXP_DIR2_BARE = to_db(parse_sexprs(f"(fn x (fn y (Pair (App (App {ADD_SRC} x) y) (Refl (App (App {ADD_SRC} x) y)))))")[0])

EXP_HELPERS = {
    "apply-args": parse_sexprs("(foldl-atom $args $head $acc $x (quote (App $acc $x)))")[0],
    "verdict": parse_sexprs("(case $res (((Checked $_t) Checked) ((Rejected $why $_q) (Rejected $why))"
                            " ((Residual $why $_q) (Residual $why))"
                            " ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other))))")[0],
    "check-term": parse_sexprs("(verdict (type:check $t $T))")[0],
    "spine-shape": parse_sexprs("(let (Spine $path $_out $stop) (type:spine $head $args)"
                                " (Shape (map-atom $path $s (car-atom $s))"
                                " (case $stop (((Rejected $why $_d) (Rejected $why)) ($other $other)))))")[0],
    "eval-fold": parse_sexprs("(let* (($term (apply-args $head $args)) ((Spine $path $_out Done) (type:spine $head $args))"
                              " ((Normal (Sigma Nat (Id Nat (idx 0) $rhs)) (Pair $val (Refl $ev))) (type:normal $term)))"
                              " (FoldObs (Opened (size-atom $path)) (Normal $val) (Consistent (and (== $val $rhs) (== $val $ev)))))")[0],
}
EXP_SUMMARY = parse_sexprs("""
!(QuestionFold
   (Definitions (Q (check-term &Q &Q-type)) (Ask (check-term &ask &ask-type))
     (Direct2 (check-term &direct2 &ty2)) (Direct2Bar (check-term &direct2-bare &ty2)))
   (Folds (Len0Proj (eval-fold &head0 &args0)) (Len1Beta (eval-fold &head1 &args1))
     (Len2Proj (eval-fold &head2 &args2)) (Len2Beta (eval-fold &head2b &args2)) (Len3Sum (eval-fold &head3 &args3)))
   (Spines (Len0Extra (spine-shape &head0 &args1)) (Len2Partial (spine-shape &head2 &args1))
     (Len2Extra (spine-shape &head2 &args3)) (Len3Exact (spine-shape &head3 &args3))
     (Direct2Exact (spine-shape &direct2-ann &args2)) (BadArgType (spine-shape &head2 (quote ((Refl zero) zero)))))
   (RejectedChecks (WrongWitness (check-term &bad-witness &ty2)) (TooShort (check-term &bad-short &ty2))
     (TooLong (check-term &direct2 &ty1)) (ZeroForOne (check-term &bad-zero &ty1))
     (WrongDomain (check-term &bad-domain &ty2))
     (PartialNotSig (check-term (apply-args &head2 &args1) (quote (Sigma total Nat (Id Nat total (succ zero))))))))
""")


def eval_discriminant(expr):
    """Independently evaluate closed Nat discriminant (numeral, Fst/Snd Pair, beta-redex, or closed add)."""
    if expr == S("zero"):
        return 0
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_discriminant(expr[1])
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] in (S("Fst"), S("Snd")):
        p = expr[1]
        check(isinstance(p, tuple) and len(p) == 3 and p[0] == S("Pair"), f"bad proj: {expr!r}")
        a, b = eval_discriminant(p[1]), eval_discriminant(p[2])
        return a if expr[0] == S("Fst") else b
    if isinstance(expr, tuple) and len(expr) == 3 and expr[0] == S("App"):
        fn, arg = expr[1], expr[2]
        if to_db(fn) == to_db(parse_sexprs("(fn k Nat (succ k))")[0]):
            return 1 + eval_discriminant(arg)
        if isinstance(fn, tuple) and len(fn) == 3 and fn[0] == S("App") and to_db(fn[1]) == EXP_ADD:
            return eval_discriminant(fn[2]) + eval_discriminant(arg)
    raise AssertionError(f"unsupported discriminant: {expr!r}")


def py_eval_fold(disc_ast, acc_ast, args_ast):
    depth, acc, vals = eval_discriminant(disc_ast), peano_to_int(acc_ast), [peano_to_int(x) for x in args_ast]
    check(len(vals) == depth, f"expected {depth} args, got {len(vals)}")
    return depth, acc + sum(vals)


def py_spine_predict(depth, args_ast):
    opened = []
    for a in args_ast:
        if len(opened) == depth:
            return tuple(opened), S("NotFunction")
        try:
            peano_to_int(a)
        except AssertionError:
            return tuple(opened), (S("Rejected"), S("type-mismatch"))
        opened.append(S("Opened"))
    return tuple(opened), S("Done")


def walk_syms(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for p in expr:
            yield from walk_syms(p)


def verify_surface():
    text = EXAMPLE.read_text()
    check("; --- SUMMARY ---" in text, "missing summary marker")
    hdr_s, sum_s = text.split("; --- SUMMARY ---", 1)
    hdr, summ = parse_sexprs(hdr_s, source="header"), parse_sexprs(sum_s, source="summary")
    all_syms = set(walk_syms(tuple(hdr))) | set(walk_syms(tuple(summ)))
    check(not (DISALLOWED & all_syms), f"disallowed symbol: {DISALLOWED & all_syms}")
    check("Ref" not in all_syms and "module:install" not in all_syms
          and not any(s == "interface" or s.startswith("interface:") for s in all_syms),
          "question_fold must be pure closed Nat/Id/Pi/Sigma/IndG syntax with no Ref/module/interface")
    eqs, binds, i = {}, {}, 0
    while i < len(hdr):
        t = hdr[i]
        if isinstance(t, tuple) and len(t) == 3 and t[0] == S("="):
            check(isinstance(t[1], tuple) and t[1] and isinstance(t[1][0], S), f"bad '=' lhs: {t!r}")
            h = t[1][0].text
            check(h not in eqs and h in EXP_HELPERS and h not in BUILTINS, f"bad '=' def {h!r}")
            eqs[h] = t[2]; i += 1
        elif t == S("!") and i + 1 < len(hdr) and isinstance(hdr[i + 1], tuple) and len(hdr[i + 1]) == 3 and hdr[i + 1][0] == S("bind!") and isinstance(hdr[i + 1][1], S):
            b = hdr[i + 1][1].text
            check(b not in binds, f"duplicate bind! {b}"); binds[b] = hdr[i + 1][2]; i += 2
        else:
            raise AssertionError(f"unexpected header form: {t!r}")
    check(eqs == EXP_HELPERS, f"helper AST mismatch: {sorted(eqs)}")
    req_binds = {"&add", "&Q-type", "&Q", "&ask-type", "&ask", "&len0-proj", "&len1-beta", "&len2-proj", "&len2-beta",
                 "&len3-sum", "&ty0", "&ty1", "&ty2", "&ty2b", "&ty3", "&head0", "&head1", "&head2", "&head2b", "&head3",
                 "&direct2", "&direct2-bare", "&direct2-ann", "&args0", "&args1", "&args2", "&args3",
                 "&bad-witness", "&bad-short", "&bad-zero", "&bad-domain"}
    check(set(binds) == req_binds, f"bindings diff: missing={sorted(req_binds - set(binds))} extra={sorted(set(binds) - req_binds)}")
    check(summ == EXP_SUMMARY, f"unexpected summary AST: {summ!r}")


def check_normal_pair(norm, exp_val, label):
    check(isinstance(norm, tuple) and len(norm) == 3 and norm[0] == S("Normal")
          and isinstance(norm[1], tuple) and len(norm[1]) == 3 and norm[1][:2] == (S("Sigma"), S("Nat"))
          and isinstance(norm[1][2], tuple) and len(norm[1][2]) == 4
          and norm[1][2][:3] == (S("Id"), S("Nat"), (S("idx"), 0)) and peano_to_int(norm[1][2][3]) == exp_val
          and isinstance(norm[2], tuple) and len(norm[2]) == 3 and norm[2][0] == S("Pair")
          and peano_to_int(norm[2][1]) == exp_val and isinstance(norm[2][2], tuple) and len(norm[2][2]) == 2
          and norm[2][2][0] == S("Refl") and peano_to_int(norm[2][2][1]) == exp_val, f"{label} bad Normal: {norm!r}")


def check_spine_opened(spine, exp_args, exp_stop, label):
    check(isinstance(spine, tuple) and len(spine) == 4 and spine[0] == S("Spine") and spine[3] == exp_stop, f"{label} stop: {spine!r}")
    path = spine[1]
    check(len(path) == len(exp_args), f"{label} opened len: {len(path)} != {len(exp_args)}")
    for step, exp_a in zip(path, exp_args):
        check(isinstance(step, tuple) and len(step) == 3 and step[0] == S("Opened") and step[1] == exp_a
              and isinstance(step[2], tuple) and len(step[2]) == 3 and step[2][:2] == (S("Pi"), S("Nat"))
              and "IndG" in set(walk_syms(step[2][2])), f"{label} bad Opened step: {step!r}")


def verify_example_and_oracle(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and len(rows[0]) == 5 and rows[0][0] == S("QuestionFold"), f"bad output: {rows!r}")
    sec = {s[0].text: {kv[0].text: kv[1] for kv in s[1:]} for s in rows[0][1:]}
    check(sec["Definitions"] == {k: S("Checked") for k in ("Q", "Ask", "Direct2", "Direct2Bar")}, f"Definitions: {sec['Definitions']!r}")
    check(sec["RejectedChecks"] == {
        "WrongWitness": (S("Rejected"), S("endpoints")), "TooShort": (S("Rejected"), S("type-mismatch")),
        "TooLong": (S("Rejected"), S("type-mismatch")), "ZeroForOne": (S("Rejected"), S("type-mismatch")),
        "WrongDomain": (S("Rejected"), S("domain")), "PartialNotSig": (S("Rejected"), S("type-mismatch")),
    }, f"RejectedChecks: {sec['RejectedChecks']!r}")

    probe = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0] + """
!(let* (($b-ann (let* (($t &ty2) ($d &direct2-bare)) (quote (Ann $t $d))))
        ($ty0-z (let* (($q &Q) ($d &len0-proj)) (quote (App (App $q $d) zero))))
        ($a-h2 (apply-args &head2 &args2)) ($a-d2 (apply-args &direct2-ann &args2)) ($a-db (apply-args $b-ann &args2))
        ($bd &bad-domain) ($da &direct2-ann) ($h2 &head2) ($h3 &head3) ($a2 &args2) ($a3 &args3))
   (Oracle
     (CoreAST &add &Q &ask &Q-type &ask-type &direct2 &direct2-bare &direct2-ann)
     (Discs &len0-proj &len1-beta &len2-proj &len2-beta &len3-sum)
     (Types &ty0 &ty1 &ty2 &ty2b &ty3)
     (Heads &head0 &head1 &head2 &head2b &head3)
     (Args &args0 &args1 &args2 &args3)
     (Bads &bad-witness &bad-short &bad-zero &bad-domain)
     (SpinesDirect (type:spine $h2 $a2) (type:spine $h3 $a3) (type:spine $da $a2) (type:spine $da $a3) (type:spine $b-ann $a2))
     (NormsDirect  (type:normal $a-h2) (type:normal $a-d2) (type:normal $a-db))
     (RoleChecks (check-term &head0 &ty0) (check-term &head3 &ty3) (check-term &direct2 &ty2b)
                 (check-term &bad-witness &ty2b) (check-term &bad-short &ty1)
                 (check-term &bad-zero $ty0-z) (car-atom (type:infer $bd)))
     (Probes (verdict (quote (Residual domain-required q))) (verdict (quote (Rejected endpoints q)))
             (verdict Foo) (== (apply-args (quote h) (quote (a b))) (quote (App (App h a) b))))))"""
    orows = [parse_row(r) for r in run(binary, probe)]
    check(len(orows) == 1 and orows[0][0] == S("Oracle"), f"bad Oracle: {orows!r}")
    od = {kv[0].text: kv[1:] for kv in orows[0][1:]}

    add_a, q_a, ask_a, qty_a, aty_a, d2_a, d2b_a, d2ann_a = od["CoreAST"]
    check((to_db(add_a), to_db(q_a), to_db(ask_a), to_db(qty_a), to_db(aty_a), to_db(d2_a), to_db(d2b_a)) ==
          (EXP_ADD, EXP_Q, EXP_ASK, EXP_Q_TY, EXP_ASK_TY, EXP_DIR2, EXP_DIR2_BARE), "core AST mismatch")
    discs, tys, heads = od["Discs"], od["Types"], od["Heads"]
    accs = [(S("succ"), S("zero")), S("zero"), S("zero"), (S("succ"), S("zero")), S("zero")]
    check(len(discs) == len(tys) == len(heads) == 5, "expected 5 disc/ty/head entries")
    for disc, ty, hd, acc in zip(discs, tys, heads, accs):
        is_lit = False
        try:
            peano_to_int(disc); is_lit = True
        except AssertionError:
            pass
        check(not is_lit, f"discriminant must be computed, not numeral: {disc!r}")
        check(to_db(ty) == ("App", ("App", EXP_Q, to_db(disc)), to_db(acc)), f"ty AST mismatch: {ty!r}")
        check(to_db(hd) == ("App", ("App", EXP_ASK, to_db(disc)), to_db(acc)), f"head AST mismatch: {hd!r}")
    check(to_db(d2ann_a) == ("Ann", to_db(tys[2]), EXP_DIR2), "&direct2-ann AST mismatch")
    check(len({to_db(b) for b in od["Bads"]}) == 4, "&bad-* bindings must be pairwise distinct")

    a0, a1, a2, a3 = od["Args"]
    check([[peano_to_int(x) for x in a] for a in (a0, a1, a2, a3)] == [[], [1], [1, 2], [1, 2, 3]], "unexpected operand lists")
    for name, disc, acc_ast, args_ast in zip(["Len0Proj", "Len1Beta", "Len2Proj", "Len2Beta", "Len3Sum"], discs, accs, [a0, a1, a2, a2, a3]):
        depth, total = py_eval_fold(disc, acc_ast, args_ast)
        got = sec["Folds"][name]
        check(got[0] == S("FoldObs") and got[1] == (S("Opened"), depth) and peano_to_int(got[2][1]) == total
              and got[3] == (S("Consistent"), S("True")), f"Fold {name} mismatch: got={got!r} exp={(depth, total)}")

    for name, disc, args_ast in [
        ("Len0Extra", discs[0], a1), ("Len2Partial", discs[2], a1), ("Len2Extra", discs[2], a3),
        ("Len3Exact", discs[4], a3), ("Direct2Exact", discs[2], a2), ("BadArgType", discs[2], ((S("Refl"), S("zero")), S("zero"))),
    ]:
        op, stop = py_spine_predict(eval_discriminant(disc), args_ast)
        check(sec["Spines"][name] == (S("Shape"), op, stop), f"Spine {name} mismatch: {sec['Spines'][name]!r}")

    sp = od["SpinesDirect"]
    check_spine_opened(sp[0], a2, S("Done"), "head2")
    check_spine_opened(sp[1], a3, S("Done"), "head3")
    check_spine_opened(sp[2], a2, S("Done"), "direct2-ann exact")
    check_spine_opened(sp[3], a2, S("NotFunction"), "direct2-ann extra")
    check_spine_opened(sp[4], a2, S("Done"), "direct2-bare exact")
    for lbl, nrm in zip(("head2", "direct2-ann", "direct2-bare"), od["NormsDirect"]):
        check_normal_pair(nrm, 3, lbl)
    check(od["RoleChecks"] == (S("Checked"), S("Checked"), (S("Rejected"), S("endpoints")),
                               S("Checked"), S("Checked"), S("Checked"), S("Typed")), f"RoleChecks: {od['RoleChecks']!r}")
    check(od["Probes"] == ((S("Residual"), S("domain-required")), (S("Rejected"), S("endpoints")), S("Foo"), S("True")), f"Probes: {od['Probes']!r}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=ROOT / "cetta")
    ap.add_argument("--bench", action="store_true"); ap.add_argument("--runs", type=int, default=3)
    args = ap.parse_args(); check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface(); verify_example_and_oracle(binary)
    print("PASS: question_fold (closed Nat IndG type fold, computed discriminants, spines, inhabitants & role controls)")
    if args.bench:
        ex_lines = run(binary, EXAMPLE); txt = EXAMPLE.read_text()
        ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], args.runs, ex_lines)
        print(f"BENCH question_fold.metta: {len(txt.splitlines())} lines ({len(txt.encode())} B) | {ins/1e6:.2f}M ins | proc_RSS {rss/1024:.1f} MiB | proc_sec {dt:.3f}s")


if __name__ == "__main__":
    main()
