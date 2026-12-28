"""Verify examples/relay/advisor_prefix.metta with independent raw-residual prediction and native controls."""
import argparse
from pathlib import Path

from prefix_oracle import check_hygiene, peano_to_int, py_peel_prefix, self_test_peeler, to_db, walk_symbols
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/advisor_prefix.metta"

ALLOWED_HEADER_EQS = frozenset({"advise-type", "make-mod", "call->term", "verdict", "check-eq", "norm-val"})
FORBIDDEN_SUMMARY_SYMS = frozenset({"if", "case", "bind!", "Equal", "Rejected", "Residual", "Pair", "Refl"})


def parse_sigma_pair(expr):
    """Parse (Pair picked (Pair score (Refl witness))) -> (picked, score) checking score == witness."""
    check(isinstance(expr, tuple) and len(expr) == 3 and expr[0] == S("Pair"), f"expected outer Pair: {expr!r}")
    picked = peano_to_int(expr[1])
    inner = expr[2]
    check(isinstance(inner, tuple) and len(inner) == 3 and inner[0] == S("Pair"), f"expected inner Pair: {inner!r}")
    score = peano_to_int(inner[1])
    refl = inner[2]
    check(isinstance(refl, tuple) and len(refl) == 2 and refl[0] == S("Refl"), f"expected Refl: {refl!r}")
    witness = peano_to_int(refl[1])
    check(score == witness, f"witness mismatch: score={score} witness={witness}")
    return picked, score


def py_eval_advisor(rule_kind, policy_offset, reading_val):
    """Independent arithmetic semantics of the reflective advisor."""
    policy = lambda x: policy_offset + x
    if rule_kind == "succ":
        picked = reading_val + 1
    elif rule_kind == "apply":
        picked = policy(reading_val)
    else:
        raise AssertionError(f"unknown rule_kind {rule_kind!r}")
    return picked, policy(picked)


# --- Surface hygiene & verification ---

def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    # Keep the independent predictions separate from the proof client.
    before, after = text.split(marker, 1)
    return before, after.split("; --- ARTICLE ---", 1)[0]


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
            head = tok[1][0].text
            check(head not in eqs, f"duplicate '=' clause for {head!r}")
            eqs[head] = tok[2]
        if tok == S("!") and i + 1 < len(header_forms):
            form = header_forms[i + 1]
            if isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]

    check(set(eqs) == ALLOWED_HEADER_EQS, f"unexpected helper set: {sorted(eqs)}")
    exp_adv_ty = parse_sexprs(
        "(quote (Pi policy (Pi x Nat Nat) (Pi obs Nat (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked)))))))"
    )[0]
    check(eqs["advise-type"] == exp_adv_ty, f"advise-type mismatch: {eqs['advise-type']!r}")
    check("module:install" in set(walk_symbols(eqs["make-mod"])), "make-mod must call module:install")
    for hname, req_syms, forbid in (
        ("check-eq", {"type:equal", "verdict"}, {"if", "case"}),
        ("norm-val", {"type:normal"}, {"if", "case"}),
        ("call->term", {"foldl-atom", "App"}, {"if", "case"}),
    ):
        body_syms = set(walk_symbols(eqs[hname]))
        check(req_syms <= body_syms and not (forbid & body_syms), f"helper {hname} body suspect: {eqs[hname]!r}")

    req = {"&rule-v1", "&rule-v3", "&v1", "&v2", "&v3", "&v4", "&method", "&method-edit",
           "&call", "&call-edit", "&full", "&full-edit", "&res-v1", "&res-v3", "&res-edit"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")

    summary_syms = set(walk_symbols(tuple(summary_forms)))
    for sym in ("math:reviewer", "type:infer", "check-eq", "norm-val",
                "&v1", "&v2", "&v3", "&v4", "&full", "&full-edit", "&res-v1", "&res-v3", "&res-edit"):
        check(sym in summary_syms, f"summary missing real call/binding {sym!r}")
    for bad in FORBIDDEN_SUMMARY_SYMS:
        check(bad not in summary_syms, f"disallowed symbol {bad!r} in summary")


EXP_V4_NEUTRAL, = parse_sexprs("(App (App (Ref advise) (Lam (succ (succ (idx 0))))) zero)")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 2 and rows[0][0] == S("AdvisorPrefix") and len(rows[0]) == 6,
          f"unexpected summary output: {rows!r}")
    expected, = parse_sexprs(
        "(Revision (advise) (NewReading (Kept ((advise))) (SameCode True) (SameValue False)) "
        "(NewRule (Lost ((advise))) (SameCode False) (SameValue True)) (Opaque (Pending selection)))")
    check(rows[1] == expected, rows[1])
    sections = {sec[0].text: {kv[0].text: kv[1] for kv in sec[1:]} for sec in rows[0][1:]}

    exp_v1 = py_eval_advisor("succ", 2, 0)
    exp_v2 = py_eval_advisor("succ", 2, 1)
    exp_v3 = py_eval_advisor("apply", 2, 0)
    exp_edit = py_eval_advisor("succ", 3, 0)
    check((exp_v1, exp_v2, exp_v3, exp_edit) == ((1, 3), (2, 4), (2, 4), (1, 4)), "oracle sanity")

    v1 = sections["V1"]
    check(v1["Infer"] == S("Typed") and v1["EqRes1"] == S("Equal"), f"bad V1: {v1!r}")
    check(parse_sigma_pair(v1["NormFull"]) == exp_v1 and parse_sigma_pair(v1["NormRes"]) == exp_v1, f"V1 val: {v1!r}")

    v2 = sections["V2"]
    check(v2["Infer"] == S("Typed") and v2["EqSameRes1"] == S("Equal"), f"bad V2: {v2!r}")
    check(parse_sigma_pair(v2["NormFull"]) == exp_v2 and parse_sigma_pair(v2["NormRes"]) == exp_v2, f"V2 val: {v2!r}")

    v3 = sections["V3"]
    check(v3["Infer"] == S("Typed") and v3["EqNewRes3"] == S("Equal")
          and v3["EqOldRes1"] == (S("Rejected"), S("not-convertible")), f"bad V3: {v3!r}")
    check(parse_sigma_pair(v3["NormFull"]) == exp_v3 and parse_sigma_pair(v3["NormRes"]) == exp_v3, f"V3 val: {v3!r}")

    me = sections["MethodEdit"]
    check(me["Infer"] == S("Typed") and me["EqEditedRes"] == S("Equal")
          and me["EqOldRes1"] == (S("Rejected"), S("type-mismatch")), f"bad MethodEdit: {me!r}")
    check(parse_sigma_pair(me["NormFull"]) == exp_edit and parse_sigma_pair(me["NormRes"]) == exp_edit, f"Edit val: {me!r}")

    v4 = sections["V4Opaque"]
    check(v4["Infer"] == S("Typed") and v4["EqOldRes1"] == (S("Rejected"), S("not-convertible")), f"bad V4: {v4!r}")
    check(v4["NormFull"] == EXP_V4_NEUTRAL, f"V4 opaque normal form mismatch: {v4['NormFull']!r}")


def verify_coupled_oracle(binary):
    """Independently verify declarations, Python beta-peeling, inferred vs written Sigma types, helpers & controls."""
    probe = example_parts()[0] + """
(= (_o-eq $rev $T $a $b)
   (let (Judged $_k $_g $r) (App $rev (quote (type:equal $T $a $b)))
     (case $r
       (((Rejected $why $_q) (Rejected $why))
        ((Residual $why $_q) (Residual $why))
        ($x (car-atom $x))))))

(= (_o-norm $rev $t)
   (let (Judged $_k $_g (Normal $_ty $v)) (App $rev (quote (type:normal $t))) $v))

(= (_o-decls $m)
   (let (Answers ($ds)) (module:query $m (quote (type:declarations))) (cdr-atom $ds)))

(= (_o-mod $adv-decl $read-decl $bon-decl)
   (module:install (quote (Source
     (Record (: add (Definition (Pi a Nat (Pi b Nat Nat))
       (fn a (fn b (IndG Nat (Params) (fn k Nat)
         (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
         (Indices) a))))))
     (Record $bon-decl)
     (Record $read-decl)
     (Record $adv-decl)))))

!(let* (((Signature $s1) (math:stamp &v1)) ((Signature $s2) (math:stamp &v2))
        ((Signature $s3) (math:stamp &v3)) ((Signature $s4) (math:stamp &v4))
        ($r1 (math:reviewer &v1)) ($r2 (math:reviewer &v2))
        ($r3 (math:reviewer &v3)) ($r4 (math:reviewer &v4))
        ($f &full) ($fe &full-edit) ($rv1 &res-v1) ($rv3 &res-v3) ($rve &res-edit)
        ($m &method) ($me &method-edit) ($r1-body &rule-v1)
        ($Tw  (quote (Sigma picked Nat (Sigma score Nat (Id Nat score (App $m picked))))))
        ($Twe (quote (Sigma picked Nat (Sigma score Nat (Id Nat score (App $me picked))))))
        ((Judged $_1 $_2 (Typed $T1)) (App $r1 (quote (type:infer $f))))
        ((Judged $_3 $_4 (Typed $T2)) (App $r2 (quote (type:infer $f))))
        ((Judged $_5 $_6 (Typed $T3)) (App $r3 (quote (type:infer $f))))
        ((Judged $_7 $_8 (Typed $T4)) (App $r4 (quote (type:infer $f))))
        ((Judged $_9 $_0 (Typed $Te)) (App $r1 (quote (type:infer $fe))))
        ($adv-T (quote (Pi policy (Pi x Nat Nat)
                         (Pi obs Nat (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked))))))))
        ($v-opq-both (_o-mod (quote (: advise (Definition $adv-T $r1-body)))
                             (quote (: reading (Opaque Nat zero)))
                             (quote (: bonus (Opaque Nat (succ (succ zero)))))))
        ($v-bonus3   (_o-mod (quote (: advise (Definition $adv-T $r1-body)))
                             (quote (: reading (Definition Nat zero)))
                             (quote (: bonus (Definition Nat (succ (succ (succ zero))))))))
        ($v-incompat (_o-mod (quote (: advise (Definition $adv-T $r1-body)))
                             (quote (: reading (Definition Bool True)))
                             (quote (: bonus (Definition Nat (succ (succ zero)))))))
        ($unann-rule (quote (fn policy (Pi x Nat Nat) (fn obs Nat
          (Pair (succ obs) (Pair (App policy (succ obs)) (Refl (App policy (succ obs)))))))))
        ($v-unann    (_o-mod (quote (: advise (Definition $adv-T $unann-rule)))
                             (quote (: reading (Definition Nat zero)))
                             (quote (: bonus (Definition Nat (succ (succ zero)))))))
        ($unann-res  (quote (App (fn obs Nat (Pair (succ obs) (Pair (App $m (succ obs)) (Refl (App $m (succ obs))))))
                                 (Ref reading))))
        ($bad-res    (quote (App (fn obs Nat (Pair (succ obs) (Pair (App $m (succ obs)) (Refl (App $m obs)))))
                                 (Ref reading))))
        ($anch-res   (quote (App (Ann (Pi obs Nat $Tw)
                                      (fn obs Nat (Pair (succ obs) (Pair (App $m (succ obs)) (Refl (App $m (succ obs)))))))
                                 (Ref reading))))
        ($rob (math:reviewer $v-opq-both))
        ($rb3 (math:reviewer $v-bonus3))
        ($ric (math:reviewer $v-incompat))
        ($run (math:reviewer $v-unann))
        ((Judged $_a $_b (Typed $Tob)) (App $rob (quote (type:infer $f))))
        ((Judged $_c $_d (Typed $Tb3)) (App $rb3 (quote (type:infer $f))))
        ((Judged $_e $_f $inf-inc)     (App $ric (quote (type:infer $f))))
        ((Judged $_g $_h (Typed $Tun)) (App $run (quote (type:infer $f))))
        ((Answers ($uses-inf))   (module:query &v1 (quote (type:uses (Refl $f)  (Id $T1  $f  $rv1)))))
        ((Answers ($uses-wr1))   (module:query &v1 (quote (type:uses (Refl $f)  (Id $Tw  $f  $rv1) (Without (add bonus reading))))))
        ((Answers ($uses-wr3))   (module:query &v3 (quote (type:uses (Refl $f)  (Id $Tw  $f  $rv3) (Without (add bonus reading))))))
        ((Answers ($uses-wre))   (module:query &v1 (quote (type:uses (Refl $fe) (Id $Twe $fe $rve) (Without (add bonus reading))))))
        ((Answers ($uses-wrb3))  (module:query $v-bonus3 (quote (type:uses (Refl $f) (Id $Tw $f $rv1) (Without (add bonus reading))))))
        ((Answers ($uses-anch))  (module:query $v-unann  (quote (type:uses (Refl $f) (Id $Tw $f $anch-res) (Without (add bonus reading)))))))
   (Oracle
     (Bindings
       (Rule1 &rule-v1) (Rule3 &rule-v3)
       (Call &call) (CallEdit &call-edit)
       (Full $f) (FullEdit $fe)
       (Res1 $rv1) (Res3 $rv3) (ResEdit $rve))
     (Decls (_o-decls &v1) (_o-decls &v2) (_o-decls &v3) (_o-decls &v4))
     (DistinctSigs (and (not (== $s1 $s2))
                        (and (not (== $s1 $s3))
                             (and (not (== $s1 $s4))
                                  (and (not (== $s2 $s3))
                                       (and (not (== $s2 $s4)) (not (== $s3 $s4))))))))
     (InferredTypes $T1 $T2 $T3 $T4 $Te $Tb3 $Tob)
     (DirectEqs
       (_o-eq $r1 $T1 $f $rv1)
       (_o-eq $r2 $T2 $f $rv1)
       (_o-eq $r3 $T3 $f $rv3)
       (_o-eq $r3 $T3 $f $rv1)
       (_o-eq $r1 $Te $fe $rve)
       (_o-eq $r1 $Te $fe $rv1)
       (_o-eq $r4 $T4 $f $rv1))
     (WrittenTypeEqs
       (_o-eq $r1  $Tw  $f  $rv1)
       (_o-eq $r2  $Tw  $f  $rv1)
       (_o-eq $rb3 $Tw  $f  $rv1)
       (_o-eq $rob $Tw  $f  $rv1)
       (_o-eq $r3  $Tw  $f  $rv3)
       (_o-eq $r3  $Tw  $f  $rv1)
       (_o-eq $r4  $Tw  $f  $rv1)
       (_o-eq $r1  $Twe $fe $rve)
       (_o-eq $r1  $Twe $fe $rv1)
       (_o-eq $rb3 $T1  $f  $rv1)
       (_o-eq $rob $T1  $f  $rv1))
     (DirectNorms
       (_o-norm $r1 $f) (_o-norm $r1 $rv1)
       (_o-norm $r2 $f) (_o-norm $r2 $rv1)
       (_o-norm $r3 $f) (_o-norm $r3 $rv3)
       (_o-norm $r1 $fe) (_o-norm $r1 $rve)
       (_o-norm $r4 $f))
     (HelperProbes
       (verdict (quote (Residual domain-required q)))
       (check-eq $r1 Nat zero (quote (succ zero)))
       (norm-val $r1 (quote (App (App (Ref add) (succ zero)) (succ zero))))
       (call->term (quote (Call fn0 (a b) (c d)))))
     (ExtraControls
       (_o-eq $rob $Tob $f $rv1)
       (_o-eq $rb3 $Tb3 $f $rv1)
       (_o-norm $rb3 $f) (_o-norm $rb3 $rv1)
       (case $inf-inc (((Rejected $why $_q) (Rejected $why)) ($o $o)))
       (_o-eq $run $Tun $f $unann-res)
       (_o-eq $run $Tw  $f $unann-res)
       (_o-eq $run $Tw  $f $bad-res)
       (_o-eq $run $Tun $f $anch-res)
       (_o-eq $run $Tw  $f $anch-res)
       $uses-inf $uses-wr1 $uses-wr3 $uses-wre $uses-wrb3 $uses-anch)))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}
    B = {entry[0].text: entry[1] for entry in data["Bindings"]}

    # 1. Canonical expected ASTs for rule bodies, methods, and calls + exact module declarations across &v1..&v4.
    exp_adv_ty = to_db(parse_sexprs(
        "(Pi policy (Pi x Nat Nat) (Pi obs Nat (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked))))))"
    )[0])
    exp_add = to_db(parse_sexprs(
        "(fn a (fn b (IndG Nat (Params) (fn k Nat) (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih))))) (Indices) a)))"
    )[0])
    exp_rule1 = to_db(parse_sexprs(
        "(fn policy (Pi x Nat Nat) (fn obs Nat (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked)))) "
        "(Pair (succ obs) (Pair (App policy (succ obs)) (Refl (App policy (succ obs))))))))"
    )[0])
    exp_rule3 = to_db(parse_sexprs(
        "(fn policy (Pi x Nat Nat) (fn obs Nat (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked)))) "
        "(Pair (App policy obs) (Pair (App policy (App policy obs)) (Refl (App policy (App policy obs))))))))"
    )[0])
    check(to_db(B["Rule1"]) == exp_rule1, "&rule-v1 AST mismatch")
    check(to_db(B["Rule3"]) == exp_rule3, "&rule-v3 AST mismatch")

    exp_decls_spec = [
        ("v1", "Definition", exp_rule1, 0, 2),
        ("v2", "Definition", exp_rule1, 1, 2),
        ("v3", "Definition", exp_rule3, 0, 2),
        ("v4", "Opaque", exp_rule1, 0, 2),
    ]
    for (vname, adv_role, adv_body, read_n, bon_n), decls in zip(exp_decls_spec, data["Decls"]):
        names = [d[1].text for d in decls]
        check(names == ["Nat", "add", "bonus", "reading", "advise"], f"{vname} decl names: {names}")
        by_name = {d[1].text: d[2] for d in decls}
        check(by_name["add"][0] == S("Definition") and to_db(by_name["add"][2]) == exp_add, f"{vname} add mismatch")
        check(by_name["bonus"] == (S("Definition"), S("Nat"), (S("succ"), (S("succ"), S("zero"))))
              and peano_to_int(by_name["bonus"][2]) == bon_n, f"{vname} bonus mismatch")
        check(by_name["reading"][0] == S("Definition") and by_name["reading"][1] == S("Nat")
              and peano_to_int(by_name["reading"][2]) == read_n, f"{vname} reading mismatch")
        adv_d = by_name["advise"]
        check(adv_d[0] == S(adv_role) and to_db(adv_d[1]) == exp_adv_ty and to_db(adv_d[2]) == adv_body,
              f"{vname} advise mismatch: {adv_d!r}")

    call_ast, call_edit_ast = B["Call"], B["CallEdit"]
    exp_m, = parse_sexprs("(App (Ref add) (Ref bonus))")
    exp_me, = parse_sexprs("(App (Ref add) (succ (Ref bonus)))")
    check(call_ast == (S("Call"), (S("Ref"), S("advise")), (exp_m,), ((S("Ref"), S("reading")),)),
          f"&call mismatch: {call_ast!r}")
    check(call_edit_ast == (S("Call"), (S("Ref"), S("advise")), (exp_me,), ((S("Ref"), S("reading")),)),
          f"&call-edit mismatch: {call_edit_ast!r}")

    # 2. Independently derive raw prefix residuals in Python from (Call f early later) + rule body.
    pred_res1 = py_peel_prefix(exp_rule1, [to_db(exp_m)], [to_db((S("Ref"), S("reading")))])
    pred_res3 = py_peel_prefix(exp_rule3, [to_db(exp_m)], [to_db((S("Ref"), S("reading")))])
    pred_edit = py_peel_prefix(exp_rule1, [to_db(exp_me)], [to_db((S("Ref"), S("reading")))])
    check(to_db(B["Res1"]) == pred_res1, "independent Python peel disagrees with &res-v1")
    check(to_db(B["Res3"]) == pred_res3, "independent Python peel disagrees with &res-v3")
    check(to_db(B["ResEdit"]) == pred_edit, "independent Python peel disagrees with &res-edit")
    check(len({pred_res1, pred_res3, pred_edit}) == 3, "the three raw residuals must be pairwise distinct")

    def fold_call(c):
        cur = to_db(c[1])
        for x in c[2] + c[3]:
            cur = ("App", cur, to_db(x))
        return cur
    check(to_db(B["Full"]) == fold_call(call_ast), "&full must equal Call folding of &call")
    check(to_db(B["FullEdit"]) == fold_call(call_edit_ast), "&full-edit must equal Call folding of &call-edit")

    # 3. Pairwise distinct signatures, exact inferred Sigma types, and written vs inferred Sigma type equalities.
    check(data["DistinctSigs"] == (S("True"),), "&v1..&v4 must have pairwise distinct signatures")
    t1, t2, t3, t4, te, tb3, tob = data["InferredTypes"]
    exp_sig2, = parse_sexprs("(Sigma Nat (Sigma Nat (Id Nat (idx 0) (succ (succ (idx 1))))))")
    exp_sig3, = parse_sexprs("(Sigma Nat (Sigma Nat (Id Nat (idx 0) (succ (succ (succ (idx 1)))))))")
    check((t1, t2, t3, t4) == (exp_sig2,) * 4 and (te, tb3) == (exp_sig3, exp_sig3) and t1 != te,
          f"InferredTypes mismatch: {(t1, t2, t3, t4, te, tb3)!r}")
    check(isinstance(tob, tuple) and tob[:2] == (S("Sigma"), S("Nat"))
          and "bonus" in set(walk_symbols(tob)) and "IndG" in set(walk_symbols(tob)),
          f"opaque-bonus inferred type must retain neutral IndG over Ref bonus: {tob!r}")

    check(data["DirectEqs"] == (
        S("Equal"), S("Equal"), S("Equal"), (S("Rejected"), S("not-convertible")),
        S("Equal"), (S("Rejected"), S("type-mismatch")), (S("Rejected"), S("not-convertible")),
    ), f"DirectEqs mismatch: {data['DirectEqs']!r}")

    check(data["WrittenTypeEqs"] == (
        S("Equal"), S("Equal"), S("Equal"), S("Equal"),
        S("Equal"), (S("Rejected"), S("not-convertible")), (S("Rejected"), S("not-convertible")),
        S("Equal"), (S("Rejected"), S("type-mismatch")),
        (S("Rejected"), S("type-mismatch")), (S("Rejected"), S("type-mismatch")),
    ), f"WrittenTypeEqs mismatch: {data['WrittenTypeEqs']!r}")

    dn = data["DirectNorms"]
    check([parse_sigma_pair(v) for v in dn[:8]] == [
        (1, 3), (1, 3), (2, 4), (2, 4), (2, 4), (2, 4), (1, 4), (1, 4),
    ], f"DirectNorms mismatch: {dn[:8]!r}")
    check(dn[8] == EXP_V4_NEUTRAL, f"V4 opaque normal form mismatch: {dn[8]!r}")

    # 4. Direct probes of advisor_prefix.metta's own helpers (anti-stubbing).
    exp_nested_call, = parse_sexprs("(App (App (App (App fn0 a) b) c) d)")
    hp = data["HelperProbes"]
    check((hp[0], hp[1], peano_to_int(hp[2]), hp[3]) == (
        (S("Residual"), S("domain-required")), (S("Rejected"), S("not-convertible")), 2, exp_nested_call,
    ), f"HelperProbes mismatch: {hp!r}")

    # 5. Extra controls: opaque reading+bonus, bonus=3, incompatible reading:Bool, unannotated vs Pi-anchored Pair,
    #    and type:uses at inferred vs written Sigma types across v1, v3, call-edit, bonus=3, and anchored unannotated rule.
    (eq_ob, eq_b3, norm_b3_f, norm_b3_r, inf_inc, eq_unann, eq_plain_wr, eq_bad, eq_anch_inf, eq_anch_wr,
     uses_inf, uses_wr1, uses_wr3, uses_wre, uses_wrb3, uses_anch) = data["ExtraControls"]
    check(eq_ob == S("Equal"), f"residual equality must hold with Opaque reading & bonus: {eq_ob!r}")
    check(eq_b3 == S("Equal") and parse_sigma_pair(norm_b3_f) == (1, 4) and parse_sigma_pair(norm_b3_r) == (1, 4),
          f"bonus=3 control mismatch: {(eq_b3, norm_b3_f, norm_b3_r)!r}")
    check(inf_inc == (S("Rejected"), S("type-mismatch")), f"incompatible reading:Bool mismatch: {inf_inc!r}")
    # Either Sigma target recovers the family at the application. Changing
    # the proof from the next observation to the current one must fail.
    eqs = (eq_unann, eq_plain_wr, eq_anch_inf, eq_anch_wr)
    check(eqs == (S("Equal"),) * 4, f"unannotated and Pi-anchored residuals disagree: {eqs!r}")
    check(eq_bad == (S("Rejected"), S("type-mismatch")), f"wrong endpoint: {eq_bad!r}")
    check(uses_inf[0] == S("Uses") and frozenset(s.text for s in uses_inf[1]) == frozenset({"add", "bonus", "advise"}),
          f"inferred normalized Sigma type should unfold add, bonus, advise (not reading): {uses_inf!r}")
    for lbl, u in (("v1", uses_wr1), ("v3", uses_wr3), ("edit", uses_wre), ("bonus3", uses_wrb3), ("anchored", uses_anch)):
        check(u == (S("Uses"), (S("advise"),)), f"written Sigma type ({lbl}) should unfold ONLY (advise), got {u!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== ADVISOR-PREFIX EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  advisor_prefix.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    self_test_peeler()
    verify_surface()
    verify_example(binary)
    verify_coupled_oracle(binary)
    print("PASS: advisor_prefix example, independent Python prefix peeler, declarations, written/inferred types & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
