"""Verify examples/relay/late_witness.metta via independent Python semantics, beta-peeling, and controls."""
import argparse
from pathlib import Path

from prefix_oracle import check_hygiene, peano_to_int, py_peel_prefix, self_test_peeler, to_db, walk_symbols
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/late_witness.metta"

ALLOWED_HEADER_EQS = frozenset({
    "make-mod", "mk-w", "call-at", "term-at", "verdict", "observe-term", "prefix-out", "prefix-tag",
})
FORBIDDEN_SUMMARY_SYMS = frozenset({
    "if", "case", "bind!", "Prefix", "Rejected", "SourceRefused", "Obs", "True", "False",
})


def eval_closed_nat(expr):
    if expr == S("zero"):
        return 0
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_closed_nat(expr[1])
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("Fst"):
        p = expr[1]
        check(isinstance(p, tuple) and len(p) == 3 and p[0] == S("Pair"), f"bad Fst in witness: {expr!r}")
        eval_closed_nat(p[2])
        return eval_closed_nat(p[1])
    raise AssertionError(f"unsupported closed Nat expr: {expr!r}")


def eval_closed_nat_db(term):
    if term == ("const", "zero"):
        return 0
    if term[0] == "succ" and len(term) == 2:
        return 1 + eval_closed_nat_db(term[1])
    if term[0] == "Fst" and len(term) == 2:
        p = term[1]
        check(p[0] == "Pair" and len(p) == 3, f"bad Fst in de Bruijn term: {term!r}")
        eval_closed_nat_db(p[2])
        return eval_closed_nat_db(p[1])
    raise AssertionError(f"unsupported closed Nat de Bruijn term: {term!r}")


def py_check_and_eval_late(late_ast, shift_val, read_fn, rule_kind, policy_add=2):
    """Independently check dependent witness (n, w) against read_fn(n) and predict (choose(0), choose(1))."""
    check(isinstance(late_ast, tuple) and len(late_ast) == 2, f"bad late tuple: {late_ast!r}")
    n = eval_closed_nat(late_ast[0])
    w = late_ast[1]
    if isinstance(w, tuple) and len(w) == 3 and w[0] == S("Ann"):
        ann_db = to_db(w[1])
        check(ann_db[0] == "Sigma" and len(ann_db) == 3 and ann_db[1] == ("const", "Nat"),
              f"bad Ann Sigma domain: {ann_db!r}")
        id_db = ann_db[2]
        check(id_db[0] == "Id" and len(id_db) == 4 and id_db[1] == ("const", "Nat") and id_db[2] == ("var", 0),
              f"bad Ann Id clause: {id_db!r}")
        read_app = id_db[3]
        check(read_app[0] == "App" and len(read_app) == 3 and read_app[1] == ("Ref", "read"),
              f"unexpected read application in Ann: {read_app!r}")
        ann_n = eval_closed_nat_db(read_app[2])
        check(ann_n == n, f"cross-pair mismatch: n={n} vs witness Ann index={ann_n}")
        w = w[2]
    check(isinstance(w, tuple) and len(w) == 3 and w[0] == S("Pair"), f"expected Pair witness: {w!r}")
    m = eval_closed_nat(w[1])
    refl = w[2]
    check(isinstance(refl, tuple) and len(refl) == 2 and refl[0] == S("Refl"), f"expected Refl: {refl!r}")
    r = eval_closed_nat(refl[1])
    check(m == r and m == read_fn(n), f"witness mismatch: m={m}, refl={r}, read({n})={read_fn(n)}")

    def eval_at(k):
        delta = k if rule_kind == "linear" else 2 * k
        return policy_add + shift_val + delta + m

    return eval_at(0), eval_at(1)


def self_test_oracle():
    """Regression checks on py_check_and_eval_late (alpha-renaming, domain soundness, non-canonical Fst/Pair)."""
    alpha_ok = parse_sexprs(
        "(zero (Ann (Sigma x Nat (Id Nat x (App (Ref read) zero))) (Pair (succ zero) (Refl (succ zero)))))"
    )[0]
    check(py_check_and_eval_late(alpha_ok, 1, lambda k: k + 1, "linear") == (4, 5), "alpha-renamed Ann failed")
    bad_cases = [
        "(zero (Ann (Sigma x Bool (Id Nat x (App (Ref read) zero))) (Pair (succ zero) (Refl (succ zero)))))",
        "(zero (Ann (Sigma x Nat (Id Nat m (App (Ref read) zero))) (Pair (succ zero) (Refl (succ zero)))))",
        "(zero (Ann (Sigma x Nat (Id Nat x (App (Ref read) (succ zero)))) (Pair (succ zero) (Refl (succ zero)))))",
        "(zero (Pair (succ (succ zero)) (Refl (succ (succ zero)))))",
    ]
    for src in bad_cases:
        failed = False
        try:
            py_check_and_eval_late(parse_sexprs(src)[0], 1, lambda k: k + 1, "linear")
        except AssertionError:
            failed = True
        check(failed, f"oracle failed to reject invalid witness: {src}")


def parse_obs(entry):
    check(isinstance(entry, tuple) and len(entry) == 4 and entry[0] == S("Obs") and entry[3] == S("True"),
          f"bad Obs entry: {entry!r}")
    return peano_to_int(entry[1]), peano_to_int(entry[2])


# --- Surface hygiene & verification ---

def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def verify_surface():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    check_hygiene(header_forms, "header", ALLOWED_HEADER_EQS, allow_interface=True)
    check_hygiene(summary_forms, "summary", frozenset(), allow_interface=True)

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
    check("module:install" in set(walk_symbols(eqs["make-mod"])), "make-mod must call module:install")
    for hname, req_syms, forbid in (
        ("observe-term", {"type:infer", "type:normal", "Fst", "Snd", "Sigma", "Id", "Refl", "=="},
         {"if", "case", "True", "False"}),
        ("call-at", {"Call", "&head", "&early"}, {"if", "case"}),
        ("term-at", {"App", "&head", "&policy"}, {"if", "case"}),
    ):
        body_syms = set(walk_symbols(eqs[hname]))
        check(req_syms <= body_syms and not (forbid & body_syms), f"helper {hname} suspect: {eqs[hname]!r}")

    req = {"&rule-v1", "&rule-v3", "&v1", "&v2", "&v3", "&head", "&policy", "&early", "&open-call",
           "&w0", "&w1", "&w2-bare", "&w0-alt", "&late-inputs", "&wrong-cross"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")

    summary_syms = set(walk_symbols(tuple(summary_forms)))
    for sym in ("math:reviewer", "interface:prefix", "interface:carry-prefix", "interface:replay-prefix",
                "observe-term", "call-at", "term-at", "&v1", "&v2", "&v3", "&late-inputs", "&wrong-cross"):
        check(sym in summary_syms, f"summary missing real call/binding {sym!r}")
    for bad in FORBIDDEN_SUMMARY_SYMS:
        check(bad not in summary_syms, f"disallowed symbol {bad!r} in summary")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and rows[0][0] == S("LateWitness") and len(rows[0]) == 6,
          f"unexpected summary output: {rows!r}")
    sec = {s[0].text: s[1:] for s in rows[0][1:]}

    check([parse_obs(x) for x in sec["NativeV1"][0]] == [(4, 5), (5, 6), (6, 7), (5, 6), (4, 5)],
          f"NativeV1 mismatch: {sec['NativeV1']!r}")
    check([parse_obs(x) for x in sec["NativeV2"][0]] == [(5, 6), (6, 7), (7, 8), (6, 7), (5, 6)],
          f"NativeV2 mismatch: {sec['NativeV2']!r}")
    check([parse_obs(x) for x in sec["NativeV3"][0]] == [(4, 6), (5, 7), (6, 8), (5, 7), (4, 6)],
          f"NativeV3 mismatch: {sec['NativeV3']!r}")

    wc = {kv[0].text: kv[1] for kv in sec["WrongCross"]}
    check(wc == {"Infer": (S("Rejected"), S("type-mismatch")), "Stage": S("SourceRefused")},
          f"WrongCross mismatch: {wc!r}")

    pc = {kv[0].text: kv[1:] for kv in sec["PrefixChecks"]}
    check(pc["V1"] == (S("Prefix"),), f"PrefixChecks V1: {pc['V1']!r}")
    check(pc["CarryV1ToV2"][0] == S("Prefix")
          and pc["CarryV1ToV2"][1] == (S("Replayed"), S("True"))
          and pc["CarryV1ToV2"][2][0] == S("Eval")
          and parse_obs(pc["CarryV1ToV2"][2][1]) == (5, 6), f"CarryV1ToV2: {pc['CarryV1ToV2']!r}")
    check(pc["CarryV1ToV3"] == ((S("Rejected"), S("interface")),), f"CarryV1ToV3: {pc['CarryV1ToV3']!r}")
    check(pc["FreshV3"][0] == S("Prefix")
          and pc["FreshV3"][1][0] == S("Eval")
          and parse_obs(pc["FreshV3"][1][1]) == (4, 6), f"FreshV3: {pc['FreshV3']!r}")


def verify_coupled_oracle(binary):
    """Independently verify declarations, all 5 late inputs (native + prefix), cross-pairs, read-edit & opaque rule."""
    probe = example_parts()[0] + """
(= (_o-decls $m)
   (let (Answers ($ds)) (module:query $m (quote (type:declarations))) (cdr-atom $ds)))

(= (_o-term ($n $w))
   (let $p &policy (quote (App (App (App (Ref decide) $p) $n) $w))))

(= (_o-call ($n $w))
   (let $p &policy (quote (Call (Ref decide) ($p) ($n $w)))))

(= (_o-obs $rev $term)
   (let* (((Judged $_1 $_2 (Typed $T)) (App $rev (quote (type:infer $term))))
          ((Judged $_3 $_4 (Normal Nat $k0)) (App $rev (quote (type:normal (App (Fst $term) zero)))))
          ((Judged $_5 $_6 (Normal Nat $k1)) (App $rev (quote (type:normal (App (Fst $term) (succ zero))))))
          ((Judged $_7 $_8 (Normal $idT (Refl $ev))) (App $rev (quote (type:normal (Snd $term))))))
     (Row $T $k0 $k1 $idT $ev)))

(= (_o-unwrap-refused $res)
   (case $res
     (((SourceRefused (Judged $_s $_q (Rejected $why $_rq))) (SourceRefused (Rejected $why)))
      ($other $other))))

(= (_o-prefix-info $m $call)
   (let (Prefix $sig $_ask (Has $out $T) (Using $names $_rows $_pr)) (interface:prefix $m $call 2000000)
     (PInfo $sig $names $out $T)))

(= (_o-carry-v1-v2 $r2 $call)
   (let* (($p1  (interface:prefix &v1 $call 2000000))
          ($c12 (interface:carry-prefix &v1 &v2 $call $p1 2000000))
          ($rep (== $c12 (interface:replay-prefix &v2 $call $c12 2000000)))
          ((Prefix $_k2 $_a2 (Has $out2 $T2) $_pr2) $c12)
          ($c13 (interface:carry-prefix &v1 &v3 $call $p1 2000000)))
     (CarryRow $rep $out2 $T2 (_o-obs $r2 $out2) $c13)))

(= (_o-fake-ev $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma (Pi Nat Nat) (Id Nat (App (idx 0) zero) (succ zero))))) (Judged "k" $q $p)))
      ((type:normal (App (Fst $_x) zero)) (Judged "k" $q (Normal Nat (succ zero))))
      ((type:normal (App (Fst $_x) (succ zero))) (Judged "k" $q (Normal Nat (succ (succ zero)))))
      ((type:normal (Snd $_x)) (Judged "k" $q (Normal (Id Nat (succ zero) (succ zero)) (Refl zero)))))))

(= (_o-fake-rhs $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma (Pi Nat Nat) (Id Nat (App (idx 0) zero) zero)))) (Judged "k" $q $p)))
      ((type:normal (App (Fst $_x) zero)) (Judged "k" $q (Normal Nat (succ zero))))
      ((type:normal (App (Fst $_x) (succ zero))) (Judged "k" $q (Normal Nat (succ (succ zero)))))
      ((type:normal (Snd $_x)) (Judged "k" $q (Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero))))))))

(= (_o-ctrl-mod $read-body $role)
   (let* (($ty (quote (Pi policy (Pi x Nat Nat)
                        (Pi n Nat
                          (Pi w (Sigma m Nat (Id Nat m (App (Ref read) n)))
                            (Sigma choose (Pi k Nat Nat)
                              (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w))))))))))
          ($bd (quote (fn policy (Pi x Nat Nat) (fn n Nat (fn w (Sigma m Nat (Id Nat m (App (Ref read) n)))
                        (Ann (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))
                             (Pair (fn k Nat (App policy (App (App (Ref add) (Ref shift)) (App (App (Ref add) k) (Fst w)))))
                                   (Refl (App policy (App (App (Ref add) (Ref shift)) (Fst w))))))))))))
     (module:install (quote (Source
       (Record (: add (Definition (Pi a Nat (Pi b Nat Nat))
         (fn a (fn b (IndG Nat (Params) (fn k Nat)
           (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
           (Indices) a))))))
       (Record (: shift (Definition Nat (succ zero))))
       (Record (: read  (Definition (Pi k Nat Nat) $read-body)))
       (Record (: decide ($role $ty $bd))))))))

!(let* (((Signature $s1) (math:stamp &v1))
        ((Signature $s2) (math:stamp &v2))
        ((Signature $s3) (math:stamp &v3))
        ($r1 (math:reviewer &v1))
        ($r2 (math:reviewer &v2))
        ($r3 (math:reviewer &v3))
        ($l0 (let $w &w0 (quote (zero $w))))
        ($t0 (_o-term $l0))
        ($c0 (_o-call $l0))
        ($p1 (interface:prefix &v1 $c0 2000000))
        ($c12 (interface:carry-prefix &v1 &v2 $c0 $p1 2000000))
        ($rt121 (== $p1 (interface:carry-prefix &v2 &v1 $c0 $c12 2000000)))
        ($p3 (interface:prefix &v3 $c0 2000000))
        ($rep3 (== $p3 (interface:replay-prefix &v3 $c0 $p3 2000000)))
        ((Prefix $k3 $_a3 (Has $out3 $T3) (Using $names3 $_rows3 $_pr3)) $p3)
        ($wc-t (_o-term &wrong-cross))
        ($wc-c (_o-call &wrong-cross))
        ((Judged $_wc1 $_wc2 $wc-inf) (App $r1 (quote (type:infer $wc-t))))
        ($wrong2-l (let $w &w0 (quote ((succ (succ zero)) $w))))
        ($wrong2-t (_o-term $wrong2-l))
        ($wrong2-c (_o-call $wrong2-l))
        ((Judged $_x1 $_x2 $wrong2-inf) (App $r1 (quote (type:infer $wrong2-t))))
        ($wrong-bare-l (let $w &w2-bare (quote (zero $w))))
        ($wrong-bare-t (_o-term $wrong-bare-l))
        ($wrong-bare-c (_o-call $wrong-bare-l))
        ((Judged $_xb1 $_xb2 $wrong-bare-inf) (App $r1 (quote (type:infer $wrong-bare-t))))
        ($v-read2 (_o-ctrl-mod (quote (fn k Nat (succ (succ k)))) Definition))
        ($v-opq   (_o-ctrl-mod (quote (fn k Nat (succ k))) Opaque))
        ($rr2 (math:reviewer $v-read2))
        ($roq (math:reviewer $v-opq))
        ((Judged $_r2a $_r2b $read2-old) (App $rr2 (quote (type:infer $t0))))
        ($read2-carry (interface:carry-prefix &v1 $v-read2 $c0 $p1 2000000))
        ($w0-r2 (quote (Pair (succ (succ zero)) (Refl (succ (succ zero))))))
        ($read2-new (_o-obs $rr2 (_o-term (quote (zero $w0-r2)))))
        ((Judged $_oqa $_oqb $opq-inf) (App $roq (quote (type:infer $t0))))
        ($opq-pref (interface:prefix $v-opq $c0 2000000))
        ($non-dep (quote (Pair (fn k Nat (succ zero)) (Refl (succ zero)))))
        ($fake-bad-ev (fn q (_o-fake-ev q)))
        ($fake-bad-rhs (fn q (_o-fake-rhs q))))
   (Oracle
     (Bindings
       (Rule1 &rule-v1) (Rule3 &rule-v3) (Head &head) (Policy &policy) (Early &early) (OpenCall &open-call)
       (W0 &w0) (W1 &w1) (W2Bare &w2-bare) (W0Alt &w0-alt)
       (LateInputs &late-inputs) (WrongCross &wrong-cross))
     (Decls (_o-decls &v1) (_o-decls &v2) (_o-decls &v3))
     (Stamps $s1 $s2 $s3)
     (DirectV1 (map-atom &late-inputs $l (_o-obs $r1 (_o-term $l))))
     (DirectV2 (map-atom &late-inputs $l (_o-obs $r2 (_o-term $l))))
     (DirectV3 (map-atom &late-inputs $l (_o-obs $r3 (_o-term $l))))
     (AllPrefixesV1 (map-atom &late-inputs $l (_o-prefix-info &v1 (_o-call $l))))
     (AllCarries (map-atom &late-inputs $l (_o-carry-v1-v2 $r2 (_o-call $l))))
     (FreshV3 $k3 $names3 $out3 $T3 $rep3)
     (RoundTrip121 $rt121)
     (WrongCrossDirect
       (case $wc-inf (((Rejected $why $_q) (Rejected $why)) ($o $o)))
       (_o-unwrap-refused (interface:prefix &v1 $wc-c 2000000)))
     (SecondCross
       (case $wrong2-inf (((Rejected $why $_q) (Rejected $why)) ($o $o)))
       (_o-unwrap-refused (interface:prefix &v1 $wrong2-c 2000000)))
     (BareCross
       (case $wrong-bare-inf (((Rejected $why $_q) (Rejected $why)) ($o $o)))
       (_o-unwrap-refused (interface:prefix &v1 $wrong-bare-c 2000000)))
     (ReadEditControl
       (case $read2-old (((Rejected $why $_q) (Rejected $why)) ($o $o)))
       (_o-unwrap-refused (interface:prefix $v-read2 $c0 2000000))
       (_o-unwrap-refused $read2-carry)
       $read2-new)
     (OpaqueControl $opq-inf $opq-pref)
     (HelperProbes
       (== (call-at (quote (a b))) (_o-call (quote (a b))))
       (== (term-at (quote (a b))) (_o-term (quote (a b))))
       (== (prefix-out (quote (Prefix k a (Has syn-out syn-T) pr))) syn-out)
       (observe-term $r1 $t0)
       (take (search (observe-term $r1 $non-dep)) 5)
       (observe-term $fake-bad-ev (quote x))
       (observe-term $fake-bad-rhs (quote x))
       (verdict (quote (Residual domain-required q)))
       (verdict (quote (Rejected endpoints q)))
       (verdict (quote (Typed Nat)))
       (verdict Foo)
       (prefix-tag $p1)
       (prefix-tag (quote (Rejected interface)))
       (prefix-tag (quote (Rejected source)))
       (prefix-tag (quote (Pending selection)))
       (prefix-tag (quote (SourceRefused x))))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}
    B = {entry[0].text: entry[1] for entry in data["Bindings"]}

    # 1. Independent expected ASTs for add, shift, read, decide types & bodies + pairwise distinct signatures.
    s1, s2, s3 = data["Stamps"]
    check(len({s1, s2, s3}) == 3, f"&v1, &v2, &v3 must have distinct signatures: {(s1, s2, s3)!r}")
    exp_add_ty = to_db(parse_sexprs("(Pi a Nat (Pi b Nat Nat))")[0])
    exp_add_body = to_db(parse_sexprs(
        "(fn a (fn b (IndG Nat (Params) (fn k Nat) (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih))))) (Indices) a)))"
    )[0])
    exp_read_ty = to_db(parse_sexprs("(Pi k Nat Nat)")[0])
    exp_read_body = to_db(parse_sexprs("(fn k Nat (succ k))")[0])
    exp_decide_ty = to_db(parse_sexprs(
        "(Pi policy (Pi x Nat Nat) (Pi n Nat (Pi w (Sigma m Nat (Id Nat m (App (Ref read) n)))"
        " (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w))))))))"
    )[0])
    exp_rule1 = to_db(parse_sexprs(
        "(fn policy (Pi x Nat Nat) (fn n Nat (fn w (Sigma m Nat (Id Nat m (App (Ref read) n)))"
        " (Ann (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))"
        "      (Pair (fn k Nat (App policy (App (App (Ref add) (Ref shift)) (App (App (Ref add) k) (Fst w)))))"
        "            (Refl (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))))))"
    )[0])
    exp_rule3 = to_db(parse_sexprs(
        "(fn policy (Pi x Nat Nat) (fn n Nat (fn w (Sigma m Nat (Id Nat m (App (Ref read) n)))"
        " (Ann (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))"
        "      (Pair (fn k Nat (App policy (App (App (Ref add) (Ref shift)) (App (App (Ref add) (App (App (Ref add) k) k)) (Fst w)))))"
        "            (Refl (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))))))"
    )[0])
    check(to_db(B["Rule1"]) == exp_rule1, "&rule-v1 AST mismatch")
    check(to_db(B["Rule3"]) == exp_rule3, "&rule-v3 AST mismatch")
    check(B["Head"] == (S("Ref"), S("decide")), f"&head mismatch: {B['Head']!r}")
    check(to_db(B["Policy"]) == to_db(parse_sexprs("(fn x Nat (succ (succ x)))")[0]), f"&policy mismatch: {B['Policy']!r}")
    check(B["Early"] == (B["Policy"],), f"&early mismatch: {B['Early']!r}")
    check(B["OpenCall"] == (S("Call"), B["Head"], B["Early"], ()), f"&open-call mismatch: {B['OpenCall']!r}")
    check(len(data["Decls"]) == 3, f"expected 3 decl lists, got {len(data['Decls'])}")
    for (vname, sh_n, rule_db), decls in zip([("v1", 1, exp_rule1), ("v2", 2, exp_rule1), ("v3", 1, exp_rule3)], data["Decls"]):
        check([d[1].text for d in decls] == ["Nat", "add", "shift", "read", "decide"], f"{vname} decls")
        by_name = {d[1].text: d[2] for d in decls}
        check(by_name["add"][0] == S("Definition") and to_db(by_name["add"][1]) == exp_add_ty
              and to_db(by_name["add"][2]) == exp_add_body, f"{vname} add")
        check(by_name["shift"][0] == S("Definition") and by_name["shift"][1] == S("Nat")
              and peano_to_int(by_name["shift"][2]) == sh_n, f"{vname} shift")
        check(by_name["read"][0] == S("Definition") and to_db(by_name["read"][1]) == exp_read_ty
              and to_db(by_name["read"][2]) == exp_read_body, f"{vname} read")
        check(by_name["decide"][0] == S("Definition")
              and to_db(by_name["decide"][1]) == exp_decide_ty
              and to_db(by_name["decide"][2]) == rule_db, f"{vname} decide")

    # 2. Verify late-inputs diversity (varying n=0,1,2, exact duplicate, bare Pair, non-canonical convertible proof) & controls.
    late_list = B["LateInputs"]
    check(len(late_list) == 5, f"expected 5 late inputs, got {len(late_list)}")
    check((B["W0"], B["W1"], B["W2Bare"], B["W0Alt"]) ==
          (late_list[0][1], late_list[1][1], late_list[2][1], late_list[4][1]),
          "named witness bindings must match &late-inputs entries")
    check(late_list[0][1][0] == S("Ann") and late_list[1][1][0] == S("Ann"), "w0 and w1 must be annotated witnesses")
    check(late_list[1] == late_list[3], "late inputs #1 and #3 must be an exact duplicate")
    check(late_list[0][0] == late_list[4][0] and late_list[0][1] != late_list[4][1],
          "late inputs #0 and #4 must share n=0 with distinct syntactic proofs")
    check(late_list[2][1][0] == S("Pair"), "late input #2 must be a bare (unannotated) dependent Pair")
    alt_refl_arg = late_list[4][1][2][1]
    w0_refl_arg = late_list[0][1][2][2][1]
    check(alt_refl_arg != w0_refl_arg, "&w0-alt Refl payload must be syntactically distinct from &w0")
    alt_non_canonical = False
    try:
        peano_to_int(alt_refl_arg)
    except AssertionError:
        alt_non_canonical = True
    check(alt_non_canonical and eval_closed_nat(alt_refl_arg) == 1,
          f"&w0-alt Refl payload must be non-canonical reducible to 1: {alt_refl_arg!r}")
    check(B["WrongCross"][0] == S("zero") and B["WrongCross"][1] == late_list[1][1],
          "&wrong-cross must pair n=0 with w1 from late input #1")

    for wrong_name, wrong_pair in (("WrongCross", B["WrongCross"]), ("BareCross", (S("zero"), late_list[2][1]))):
        wrong_rejected_py = False
        try:
            py_check_and_eval_late(wrong_pair, 1, lambda x: x + 1, "linear")
        except AssertionError:
            wrong_rejected_py = True
        check(wrong_rejected_py, f"independent Python oracle failed to reject {wrong_name}")

    def check_sigma_type(ty, exp_k0, ctx_label):
        check(isinstance(ty, tuple) and len(ty) == 3 and ty[0] == S("Sigma")
              and ty[1] == (S("Pi"), S("Nat"), S("Nat"))
              and isinstance(ty[2], tuple) and len(ty[2]) == 4
              and ty[2][:3] == (S("Id"), S("Nat"), (S("App"), (S("idx"), 0), S("zero")))
              and peano_to_int(ty[2][3]) == exp_k0,
              f"{ctx_label} inferred Sigma type mismatch: {ty!r}")

    def check_obs_row(row, exp_k0, exp_k1, ctx_label):
        check(isinstance(row, tuple) and len(row) == 6 and row[0] == S("Row"), f"{ctx_label} bad row: {row!r}")
        inf_T, k0, k1, id_ty, ev = row[1], peano_to_int(row[2]), peano_to_int(row[3]), row[4], peano_to_int(row[5])
        check((k0, k1, ev) == (exp_k0, exp_k1, exp_k0),
              f"{ctx_label} value mismatch: got={(k0, k1, ev)} exp={(exp_k0, exp_k1, exp_k0)}")
        check(isinstance(id_ty, tuple) and len(id_ty) == 4 and id_ty[:2] == (S("Id"), S("Nat"))
              and peano_to_int(id_ty[2]) == exp_k0 and peano_to_int(id_ty[3]) == exp_k0,
              f"{ctx_label} Snd Id type mismatch: {id_ty!r}")
        check_sigma_type(inf_T, exp_k0, ctx_label)

    # 3. Direct native type:infer + type:normal verification against independent Python oracle for ALL 5 late inputs x 3 modules!
    for label, key, sh_val, r_kind in (
        ("v1", "DirectV1", 1, "linear"),
        ("v2", "DirectV2", 2, "linear"),
        ("v3", "DirectV3", 1, "double"),
    ):
        rows_v = data[key][0]
        check(len(rows_v) == 5, f"{label} expected 5 rows, got {len(rows_v)}")
        for idx, (late_ast, row) in enumerate(zip(late_list, rows_v)):
            exp_k0, exp_k1 = py_check_and_eval_late(late_ast, sh_val, lambda x: x + 1, r_kind)
            check_obs_row(row, exp_k0, exp_k1, f"{label}#{idx}")

    # 4. Direct interface:prefix AND carry-prefix on ALL 5 late inputs + exact Python beta-peeling & symbolic type agreement!
    pol_db = to_db(B["Policy"])
    exp_demand = frozenset({"add", "read", "decide"})

    def sym_sigma_type(w_db):
        return ("Sigma", ("Pi", ("const", "Nat"), ("const", "Nat")),
                ("Id", ("const", "Nat"), ("App", ("var", 0), ("const", "zero")),
                 ("App", pol_db, ("App", ("App", ("Ref", "add"), ("Ref", "shift")), ("Fst", w_db)))))

    prefixes_v1 = data["AllPrefixesV1"][0]
    carries_v12 = data["AllCarries"][0]
    check(len(prefixes_v1) == 5 and len(carries_v12) == 5, "expected 5 prefix and carry entries")
    for idx, (late_ast, pinfo, crow) in enumerate(zip(late_list, prefixes_v1, carries_v12)):
        check(isinstance(pinfo, tuple) and len(pinfo) == 5 and pinfo[0] == S("PInfo"), f"bad PInfo #{idx}: {pinfo!r}")
        check(pinfo[1] == s1, f"prefix #{idx} signature mismatch: {pinfo[1]!r} != {s1!r}")
        names = frozenset(s.text for s in pinfo[2])
        check(names == exp_demand, f"prefix #{idx} demand set mismatch: got={sorted(names)} exp={sorted(exp_demand)}")
        w_db = to_db(late_ast[1])
        pred_out = py_peel_prefix(exp_rule1, [pol_db], [to_db(late_ast[0]), w_db])
        pred_sym_ty = sym_sigma_type(w_db)
        check(to_db(pinfo[3]) == pred_out, f"prefix #{idx} output disagrees with independent Python beta-peel")
        check(to_db(pinfo[4]) == pred_sym_ty, f"prefix #{idx} symbolic type mismatch: {to_db(pinfo[4])!r}")
        check(isinstance(crow, tuple) and len(crow) == 6 and crow[0] == S("CarryRow"), f"bad CarryRow #{idx}: {crow!r}")
        rep, out2, t2, obs2, c13 = crow[1], crow[2], crow[3], crow[4], crow[5]
        check(rep == S("True"), f"carry #{idx} V1->V2 replay failed")
        check(to_db(out2) == pred_out, f"carry #{idx} V1->V2 output disagrees with beta-peel")
        check(to_db(t2) == pred_sym_ty, f"carry #{idx} V1->V2 must preserve symbolic un-unfolded shift type")
        exp2_k0, exp2_k1 = py_check_and_eval_late(late_ast, 2, lambda x: x + 1, "linear")
        check_obs_row(obs2, exp2_k0, exp2_k1, f"carry-v2-eval#{idx}")
        check(c13 == (S("Rejected"), S("interface")), f"carry #{idx} V1->V3 must be rejected: {c13!r}")

    k3, names3, out3, t3, rep3 = data["FreshV3"]
    w0_db = to_db(late_list[0][1])
    pred_out3 = py_peel_prefix(exp_rule3, [pol_db], [to_db(late_list[0][0]), w0_db])
    check(k3 == s3 and frozenset(s.text for s in names3) == exp_demand and rep3 == S("True"),
          f"FreshV3 metadata/replay mismatch: {(k3, names3, rep3)!r}")
    check(to_db(out3) == pred_out3, "fresh v3 prefix output disagrees with independent Python beta-peel")
    check(to_db(t3) == sym_sigma_type(w0_db), "fresh v3 symbolic type mismatch")
    check(data["RoundTrip121"] == (S("True"),), "V1 -> V2 -> V1 carry-prefix round-trip failed")

    # 5. Cross-pairs (direct &wrong-cross, second annotated, bare), read-edit control, Opaque decide, and helper probes.
    exp_tm_refused = (S("SourceRefused"), (S("Rejected"), S("type-mismatch")))
    exp_ep_refused = (S("SourceRefused"), (S("Rejected"), S("endpoints")))
    check(data["WrongCrossDirect"] == ((S("Rejected"), S("type-mismatch")), exp_tm_refused),
          f"WrongCrossDirect mismatch: {data['WrongCrossDirect']!r}")
    check(data["SecondCross"] == ((S("Rejected"), S("type-mismatch")), exp_tm_refused),
          f"SecondCross mismatch: {data['SecondCross']!r}")
    check(data["BareCross"] == ((S("Rejected"), S("endpoints")), exp_ep_refused),
          f"BareCross mismatch: {data['BareCross']!r}")
    r2_old, r2_pref, r2_carry, r2_new = data["ReadEditControl"]
    check((r2_old, r2_pref, r2_carry) == ((S("Rejected"), S("endpoints")), exp_ep_refused, exp_ep_refused),
          f"ReadEditControl old witness/carry should fail: {(r2_old, r2_pref, r2_carry)!r}")
    check_obs_row(r2_new, 5, 6, "ReadEditControl-new")

    opq_inf, opq_pref = data["OpaqueControl"]
    check(isinstance(opq_inf, tuple) and len(opq_inf) == 2 and opq_inf[0] == S("Typed"),
          f"OpaqueControl infer mismatch: {opq_inf!r}")
    check_sigma_type(opq_inf[1], 4, "OpaqueControl-infer")
    check(opq_pref == (S("Pending"), S("selection")), f"OpaqueControl prefix mismatch: {opq_pref!r}")

    hp = data["HelperProbes"]
    check(hp[0] == S("True") and hp[1] == S("True") and hp[2] == S("True"),
          f"call-at/term-at/prefix-out probes failed: {hp[:3]!r}")
    check(parse_obs(hp[3]) == (4, 5), f"observe-term valid probe mismatch: {hp[3]!r}")
    check(hp[4] == (S("Page"), (), S("complete")), f"observe-term must reject non-dependent pair: {hp[4]!r}")
    check(hp[5] == (S("Obs"), (S("succ"), S("zero")), (S("succ"), (S("succ"), S("zero"))), S("False")),
          f"observe-term must return False on mismatched Snd Refl: {hp[5]!r}")
    check(hp[6] == (S("Obs"), (S("succ"), S("zero")), (S("succ"), (S("succ"), S("zero"))), S("False")),
          f"observe-term must return False on mismatched Sigma rhs: {hp[6]!r}")
    check(hp[7:] == (
        (S("Residual"), S("domain-required")),
        (S("Rejected"), S("endpoints")),
        S("Typed"),
        S("Foo"),
        S("Prefix"),
        (S("Rejected"), S("interface")),
        (S("Rejected"), S("source")),
        S("Pending"),
        S("SourceRefused"),
    ), f"verdict/prefix-tag probes mismatch: {hp[7:]!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== LATE-WITNESS EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  late_witness.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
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
    self_test_oracle()
    verify_surface()
    verify_example(binary)
    verify_coupled_oracle(binary)
    print("PASS: late_witness example, independent Python oracle & peeler (5 late inputs x 3 modules), prefix/carry & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
