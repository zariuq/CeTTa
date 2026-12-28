"""Verify examples/relay/computed_protocol.metta via independent Python semantics, AST checks & probes."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/computed_protocol.metta"

DISALLOWED_SYMS = frozenset({
    "add-atom", "remove-atom", "add-reduct", "add-atoms",
    "remove-all-atoms", "change-state!", "new-state",
})
PROTECTED_PREFIXES = (
    "interface:", "math:", "module:", "type:", "theory:", "scope:",
    "principle:", "reasons:", "judgment:", "eqs:", "tel:", "pattern:", "induction:",
)
PROTECTED_BUILTINS = frozenset({
    "take", "search", "amb", "bind!", "import!", "import-as!", "quote", "fn",
    "map-atom", "filter-atom", "foldl-atom", "case", "let", "let*", "==", "if",
    "car-atom", "cdr-atom", "get-metatype", "get-type",
})
ALLOWED_HEADER_EQS = frozenset({"make-mod", "apply-late", "verdict", "observe-app", "infer-verdict"})


# --- Independent Python de Bruijn AST canonicalizer & computed-protocol semantics ---

def to_db(expr, ctx=()):
    """Convert surface or de Bruijn Relay AST into canonical de Bruijn tuples."""
    if isinstance(expr, S):
        if expr.text in ctx:
            return ("var", ctx[::-1].index(expr.text))
        return ("const", expr.text)
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad AST: {expr!r}")
    op = expr[0].text
    if op == "idx":
        check(len(expr) == 2 and type(expr[1]) is int and expr[1] >= 0, f"bad idx: {expr!r}")
        return ("var", expr[1])
    if op == "Sort":
        check(len(expr) == 2 and type(expr[1]) is int and expr[1] >= 0, f"bad Sort: {expr!r}")
        return ("Sort", expr[1])
    if op in ("Pi", "Sigma"):
        if len(expr) == 3:
            return (op, to_db(expr[1], ctx), to_db(expr[2], ctx + (None,)))
        check(len(expr) == 4 and isinstance(expr[1], S), f"bad {op}: {expr!r}")
        return (op, to_db(expr[2], ctx), to_db(expr[3], ctx + (expr[1].text,)))
    if op == "Lam":
        if len(expr) == 2:
            return ("BareLam", to_db(expr[1], ctx + (None,)))
        check(len(expr) == 3, f"bad Lam: {expr!r}")
        return ("Lam", to_db(expr[1], ctx), to_db(expr[2], ctx + (None,)))
    if op == "fn":
        if len(expr) == 3 and isinstance(expr[1], S):
            return ("BareLam", to_db(expr[2], ctx + (expr[1].text,)))
        check(len(expr) == 4 and isinstance(expr[1], S), f"bad fn: {expr!r}")
        return ("Lam", to_db(expr[2], ctx), to_db(expr[3], ctx + (expr[1].text,)))
    if op == "Ref":
        check(len(expr) >= 2 and isinstance(expr[1], S), f"bad Ref: {expr!r}")
        node = ("Ref", expr[1].text)
        for arg in expr[2:]:
            node = ("App", node, to_db(arg, ctx))
        return node
    if op in ("Case", "IndG"):
        check(len(expr) >= 2 and isinstance(expr[1], S), f"bad {op}: {expr!r}")
        return (op, ("const", expr[1].text)) + tuple(to_db(x, ctx) for x in expr[2:])
    return (op,) + tuple(to_db(x, ctx) for x in expr[1:])


EXP_ADD_TY = to_db(parse_sexprs("(Pi a Nat (Pi b Nat Nat))")[0])
EXP_ADD_BD = to_db(parse_sexprs(
    "(fn a (fn b (IndG Nat (Params) (fn k Nat) (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih))))) (Indices) a)))"
)[0])
EXP_SPEC_TY = to_db(parse_sexprs("(Pi k Nat Nat)")[0])
EXP_PROTO_TY = to_db(parse_sexprs("(Pi f (Pi x Nat Nat) (Pi tag Nat (Sort 0)))")[0])
EXP_CHANNEL_BD = to_db(parse_sexprs(
    "(fn f (Pi x Nat Nat) (fn tag Nat (IndG Nat (Params) (fn _ (Sort 0)) (Cases"
    " (Case zero (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) zero)))"
    "   (Sigma out Nat (Id Nat out (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))"
    " (Case succ (fn k (fn _ih (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) (succ k))))"
    "   (Pi boost (Pi y Nat Nat) (Sigma out Nat (Id Nat out (App boost (App f (App (App (Ref add) (Ref bias)) (Fst w))))))))))))"
    " (Indices) tag)))"
)[0])
EXP_LAM_PROTO_BD = to_db(parse_sexprs(
    "(fn f (Pi x Nat Nat) (fn t Nat (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) t)))"
    " (Sigma out Nat (Id Nat out (App f (App (App (Ref add) (Ref bias)) (Fst w))))))))"
)[0])
EXP_INVOKE_TY = to_db(parse_sexprs(
    "(Pi scale (Pi x Nat Nat) (Pi proto (Pi f (Pi x Nat Nat) (Pi k Nat (Sort 0)))"
    " (Pi tag Nat (Pi body (Pi f (Pi x Nat Nat) (App (App proto f) tag)) (App (App proto scale) tag)))))"
)[0])
EXP_INVOKE_BD = to_db(parse_sexprs(
    "(fn scale (Pi x Nat Nat) (fn proto (Pi f (Pi x Nat Nat) (Pi k Nat (Sort 0)))"
    " (fn tag Nat (fn body (Pi f (Pi x Nat Nat) (App (App proto f) tag)) (App body scale)))))"
)[0])


def peano_to_int(expr):
    n = 0
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 2 and cur[0] == S("succ"):
        n += 1
        cur = cur[1]
    check(cur == S("zero"), f"expected Peano Nat, got {expr!r}")
    return n


def eval_closed_nat(expr):
    if expr == S("zero"):
        return 0
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_closed_nat(expr[1])
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("Fst"):
        p = expr[1]
        check(isinstance(p, tuple) and len(p) == 3 and p[0] == S("Pair"), f"bad Fst: {expr!r}")
        eval_closed_nat(p[2])
        return eval_closed_nat(p[1])
    raise AssertionError(f"unsupported closed Nat expr: {expr!r}")


def eval_nat_fn(fn_db, x_val):
    """Evaluate closed (fn x Nat (succ ... x)) de Bruijn function."""
    check(fn_db[0] == "Lam" and fn_db[1] == ("const", "Nat"), f"expected Nat->Nat lambda: {fn_db!r}")
    add_k, cur = 0, fn_db[2]
    while cur[0] == "succ" and len(cur) == 2:
        add_k += 1
        cur = cur[1]
    check(cur == ("var", 0), f"unsupported Nat->Nat body: {fn_db!r}")
    return x_val + add_k


def py_eval_protocol(args_ast, spec_fn, scale_db, bias_val=1):
    """Independently check proto/tag/body/witness/boost ASTs & predict exact output or rejection reason."""
    check(isinstance(args_ast, tuple) and len(args_ast) in (4, 5), f"bad late args: {args_ast!r}")
    proto_db = to_db(args_ast[0])
    tag = eval_closed_nat(args_ast[1])
    body_db = to_db(args_ast[2])
    w_ast = args_ast[3]
    nat_fn_ty = ("Pi", ("const", "Nat"), ("const", "Nat"))

    # 1. Check proto : Pi f (Nat -> Nat) (Pi k Nat (Sort 0)) and compute expected arity.
    if proto_db == ("Ref", "ChannelProto"):
        needs_boost = tag > 0
    elif proto_db == EXP_LAM_PROTO_BD:
        needs_boost = False
    else:
        if proto_db[0] == "Lam" and (proto_db[1] != nat_fn_ty or proto_db[2][0] != "Lam" or proto_db[2][1] != ("const", "Nat")):
            return ("Rejected", "domain")
        return ("Rejected", "type-mismatch")
    check(len(args_ast) == (5 if needs_boost else 4), f"arity mismatch for proto/tag={tag}: len={len(args_ast)}")

    # 2. Check body's outer f, inner w-domain Sigma m Nat (Id Nat m (spec tag)), AND exact return term!
    if body_db[0] != "Lam" or body_db[1] != nat_fn_ty:
        return ("Rejected", "domain")
    inner = body_db[2]
    if inner[0] != "Lam":
        return ("Rejected", "domain")
    exp_dom = ("Sigma", ("const", "Nat"),
               ("Id", ("const", "Nat"), ("var", 0), ("App", ("Ref", "spec"), to_db(args_ast[1]))))
    if inner[1] != exp_dom:
        return ("Rejected", "domain")
    if needs_boost:
        b_lam = inner[2]
        if b_lam[0] != "Lam" or b_lam[1] != nat_fn_ty:
            return ("Rejected", "domain")
        exp_val_expr = ("App", ("var", 0), ("App", ("var", 2), ("App", ("App", ("Ref", "add"), ("Ref", "bias")), ("Fst", ("var", 1)))))
        if b_lam[2] != ("Pair", exp_val_expr, ("Refl", exp_val_expr)):
            return ("Rejected", "endpoints")
    else:
        exp_val_expr = ("App", ("var", 1), ("App", ("App", ("Ref", "add"), ("Ref", "bias")), ("Fst", ("var", 0))))
        if inner[2] != ("Pair", exp_val_expr, ("Refl", exp_val_expr)):
            return ("Rejected", "endpoints")

    # 3. Check witness w against Sigma m Nat (Id Nat m (spec tag)).
    if isinstance(w_ast, tuple) and len(w_ast) == 3 and w_ast[0] == S("Ann"):
        if to_db(w_ast[1]) != exp_dom:
            return ("Rejected", "type-mismatch")
        w_ast = w_ast[2]
    if not (isinstance(w_ast, tuple) and len(w_ast) == 3 and w_ast[0] == S("Pair")):
        return ("Rejected", "type-mismatch")
    m = eval_closed_nat(w_ast[1])
    refl = w_ast[2]
    if not (isinstance(refl, tuple) and len(refl) == 2 and refl[0] == S("Refl")):
        return ("Rejected", "type-mismatch")
    if m != eval_closed_nat(refl[1]) or m != spec_fn(tag):
        return ("Rejected", "endpoints")

    # 4. Evaluate scale(bias + m) and, if 2-arg computed Pi (ChannelProto at succ k), check & apply boost.
    out = eval_nat_fn(scale_db, bias_val + m)
    if needs_boost:
        boost_db = to_db(args_ast[4])
        if boost_db[0] != "Lam":
            return ("Rejected", "type-mismatch")
        if boost_db[1] != ("const", "Nat"):
            return ("Rejected", "domain")
        out = eval_nat_fn(boost_db, out)
    return ("Ok", out)


def self_test_oracle():
    """Regression checks on to_db and py_eval_protocol (positive, version-shift, bad body/proto/boost)."""
    check(to_db(parse_sexprs("(fn x Nat (fn x Nat x))")[0]) ==
          ("Lam", ("const", "Nat"), ("Lam", ("const", "Nat"), ("var", 0))), "shadowing bug")
    imm = to_db(parse_sexprs(
        "(fn Nat (Sort 0) (fn zero Nat (IndG Nat (Params) (fn k Nat) (Cases (Case zero zero)) (Indices) zero)))"
    )[0])
    check(imm[2][2][1] == ("const", "Nat") and imm[2][2][4][1] == ("Case", ("const", "zero"), ("var", 0)), "label capture")
    sc = to_db(parse_sexprs("(fn x Nat (succ (succ x)))")[0])
    ok_args = parse_sexprs(
        "((Ref ChannelProto) zero (fn f (Pi x Nat Nat) (fn w (Sigma m Nat (Id Nat m (App (Ref spec) zero)))"
        " (Pair (App f (App (App (Ref add) (Ref bias)) (Fst w))) (Refl (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))"
        " (Pair (succ zero) (Refl (succ zero))))"
    )[0]
    check(py_eval_protocol(ok_args, lambda k: k + 1, sc) == ("Ok", 4), "oracle positive self-test failed")
    check(py_eval_protocol(ok_args, lambda k: k + 2, sc) == ("Rejected", "endpoints"), "oracle version-shift failed")
    bad_body = parse_sexprs(
        "((Ref ChannelProto) zero (fn f (Pi x Nat Nat) (fn w (Sigma m Nat (Id Nat m (App (Ref spec) zero)))"
        " (Pair (App f (Fst w)) (Refl (App f (Fst w)))))) (Pair (succ zero) (Refl (succ zero))))"
    )[0]
    check(py_eval_protocol(bad_body, lambda k: k + 1, sc) == ("Rejected", "endpoints"), "oracle must reject wrong body term")
    bad_no_boost = parse_sexprs(
        "((Ref ChannelProto) (succ zero) (fn f (Pi x Nat Nat) (fn w (Sigma m Nat (Id Nat m (App (Ref spec) (succ zero)))) zero))"
        " (Pair (succ (succ zero)) (Refl (succ (succ zero)))) (fn y Nat y))"
    )[0]
    check(py_eval_protocol(bad_no_boost, lambda k: k + 1, sc) == ("Rejected", "domain"), "oracle must reject missing boost lambda")
    bad_proto = parse_sexprs("((fn f Nat (fn t Nat Nat)) zero (fn f (Pi x Nat Nat) (fn w Nat zero)) (Pair zero (Refl zero)))")[0]
    check(py_eval_protocol(bad_proto, lambda k: k + 1, sc) == ("Rejected", "domain"), "oracle must reject wrong proto domain")


# --- Surface hygiene & verification ---

def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def check_hygiene(forms, section, allow_eq_heads):
    for sym in walk_symbols(tuple(forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in {section}")
        check(sym != "interface" and not sym.startswith("interface:"),
              f"computed_protocol must not reference {sym!r} in {section}")
    for tok in forms:
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            check(isinstance(head, S) and head.text in allow_eq_heads,
                  f"disallowed '=' definition {head!r} in {section}")
            check(not head.text.startswith(PROTECTED_PREFIXES), f"{section} shadows stdlib {head.text!r}")
            check(head.text not in PROTECTED_BUILTINS, f"{section} shadows builtin {head.text!r}")


def verify_surface():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    check_hygiene(header_forms, "header", ALLOWED_HEADER_EQS)
    check_hygiene(summary_forms, "summary", frozenset())

    eqs, binds, i = {}, {}, 0
    while i < len(header_forms):
        tok = header_forms[i]
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            head = tok[1][0].text
            check(head not in eqs, f"duplicate '=' clause for {head!r}")
            eqs[head] = tok[2]
            i += 1
        elif tok == S("!") and i + 1 < len(header_forms) and isinstance(header_forms[i + 1], tuple):
            form = header_forms[i + 1]
            if form[0] == S("bind!") and len(form) == 3 and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]
            elif form[0] == S("import-as!"):
                check(form == (S("import-as!"), S("&self"), S("mathematics"), S("math")), f"unexpected import: {form!r}")
            else:
                raise AssertionError(f"unexpected header directive: {form!r}")
            i += 2
        else:
            raise AssertionError(f"unexpected header form: {tok!r}")

    check(set(eqs) == ALLOWED_HEADER_EQS, f"unexpected helper set: {sorted(eqs)}")
    check("module:install" in set(walk_symbols(eqs["make-mod"])), "make-mod must call module:install")
    for hname, req_syms, forbid in (
        ("observe-app", {"type:infer", "type:normal", "Sigma", "Id", "Pair", "Refl", "car-atom", "not", "=="},
         {"if", "case", "True", "False"}),
        ("apply-late", {"foldl-atom", "App", "&head", "&scale"}, {"if", "case"}),
        ("infer-verdict", {"apply-late", "type:infer", "verdict"}, {"if", "case"}),
    ):
        body_syms = set(walk_symbols(eqs[hname]))
        check(req_syms <= body_syms and not (forbid & body_syms), f"helper {hname} suspect: {eqs[hname]!r}")
    exp_verdict = parse_sexprs(
        "(case $res (((Rejected $why $_q) (Rejected $why)) ((Residual $why $_q) (Residual $why))"
        " ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other))))"
    )[0]
    check(eqs["verdict"] == exp_verdict, f"unexpected verdict body: {eqs['verdict']!r}")

    req = {"&v1", "&v2", "&head", "&scale", "&early", "&open-call", "&boost", "&lam-proto",
           "&body0", "&body1-lam", "&body1-ref", "&w1", "&w1-conv", "&w2", "&w3",
           "&late-v1", "&late-v2", "&bad-v1-cross", "&bad-v2-cross",
           "&bad-unrelated-bare", "&bad-unrelated-refl", "&bad-wrong-index-ann",
           "&bad-wrong-dom-nat", "&bad-wrong-dom-idx", "&bad-wrong-boost-dom",
           "&bad-boost-proof", "&bad-lam-unrelated", "&bad-lam-dom-idx", "&bad-proto-dom"}
    check(set(binds) == req, f"unexpected bindings diff: missing={sorted(req - set(binds))} extra={sorted(set(binds) - req)}")

    exp_summary = parse_sexprs("""
!(let* (($r1 (math:reviewer &v1))
        ($r2 (math:reviewer &v2)))
   (ComputedProtocol
     (V1Accepted (map-atom &late-v1 $a (observe-app $r1 (apply-late $a))))
     (V2Accepted (map-atom &late-v2 $a (observe-app $r2 (apply-late $a))))
     (VersionShift
       (V2InputInV1 (infer-verdict $r1 &bad-v1-cross))
       (V1InputInV2 (infer-verdict $r2 &bad-v2-cross)))
     (NegativeControls
       (UnrelatedBare   (infer-verdict $r1 &bad-unrelated-bare))
       (UnrelatedRefl   (infer-verdict $r1 &bad-unrelated-refl))
       (WrongIndexAnn   (infer-verdict $r1 &bad-wrong-index-ann))
       (WrongDomNat     (infer-verdict $r1 &bad-wrong-dom-nat))
       (WrongDomIdx     (infer-verdict $r1 &bad-wrong-dom-idx))
       (WrongBoostDom   (infer-verdict $r1 &bad-wrong-boost-dom))
       (BoostProof      (infer-verdict $r1 &bad-boost-proof))
       (LamUnrelated    (infer-verdict $r1 &bad-lam-unrelated))
       (LamDomIdx       (infer-verdict $r1 &bad-lam-dom-idx))
       (ProtoDom        (infer-verdict $r1 &bad-proto-dom)))))
""")
    check(summary_forms == exp_summary, f"unexpected summary AST: {summary_forms!r}")


def parse_obs(entry):
    check(isinstance(entry, tuple) and len(entry) == 4 and entry[0] == S("Obs")
          and entry[1] == (S("Written"), S("App"))
          and isinstance(entry[2], tuple) and len(entry[2]) == 2 and entry[2][0] == S("Normal")
          and entry[3] == (S("Checked"), S("True")),
          f"bad Obs entry: {entry!r}")
    return peano_to_int(entry[2][1])


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and rows[0][0] == S("ComputedProtocol") and len(rows[0]) == 5,
          f"unexpected summary output: {rows!r}")
    sec = {s[0].text: s[1:] for s in rows[0][1:]}
    check([parse_obs(x) for x in sec["V1Accepted"][0]] == [4, 4, 8, 4, 5], f"V1Accepted: {sec['V1Accepted']!r}")
    check([parse_obs(x) for x in sec["V2Accepted"][0]] == [5, 9, 5, 6], f"V2Accepted: {sec['V2Accepted']!r}")
    vs = {kv[0].text: kv[1] for kv in sec["VersionShift"]}
    check(vs == {"V2InputInV1": (S("Rejected"), S("endpoints")), "V1InputInV2": (S("Rejected"), S("endpoints"))},
          f"VersionShift mismatch: {vs!r}")
    nc = {kv[0].text: kv[1] for kv in sec["NegativeControls"]}
    check(nc == {
        "UnrelatedBare": (S("Rejected"), S("endpoints")),
        "UnrelatedRefl": (S("Rejected"), S("type-mismatch")),
        "WrongIndexAnn": (S("Rejected"), S("type-mismatch")),
        "WrongDomNat": (S("Rejected"), S("domain")),
        "WrongDomIdx": (S("Rejected"), S("domain")),
        "WrongBoostDom": (S("Rejected"), S("domain")),
        "BoostProof": (S("Rejected"), S("type-mismatch")),
        "LamUnrelated": (S("Rejected"), S("endpoints")),
        "LamDomIdx": (S("Rejected"), S("domain")),
        "ProtoDom": (S("Rejected"), S("domain")),
    }, f"NegativeControls mismatch: {nc!r}")


def verify_coupled_oracle(binary):
    """Independently verify full decl ASTs, native type:infer/normal, version shifts, negative controls & helper probes."""
    probe = example_parts()[0] + """
(= (_o-decls $m)
   (let (Answers ($ds)) (module:query $m (quote (type:declarations))) (cdr-atom $ds)))

(= (_o-apply $args)
   (let $base (let* (($h &head) ($s &scale)) (quote (App $h $s)))
     (foldl-atom $args $base $acc $arg (quote (App $acc $arg)))))

(= (_o-full $rev $args)
   (let* (($t (_o-apply $args))
          ((Judged $_1 $_2 (Typed $T)) (App $rev (quote (type:infer $t))))
          ((Judged $_3 $_4 (Normal $NT $nv)) (App $rev (quote (type:normal $t)))))
     (FullRow (car-atom $t) (not (== $t $nv)) $T $NT $nv)))

(= (_o-infer-tag $rev $args)
   (let* (($t (_o-apply $args))
          ((Judged $_1 $_2 $res) (App $rev (quote (type:infer $t)))))
     (case $res (((Rejected $why $_q) (Rejected $why)) ($o $o)))))

(= (_o-fake-ev $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma Nat (Id Nat (idx 0) (succ zero))))) (Judged "k" $q $p)))
      ((type:normal $_x) (let $p (quote (Normal (Sigma Nat (Id Nat (idx 0) (succ zero))) (Pair (succ zero) (Refl zero))))
                           (Judged "k" $q $p))))))

(= (_o-fake-ty $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma Nat (Id Nat (idx 0) zero)))) (Judged "k" $q $p)))
      ((type:normal $_x) (let $p (quote (Normal (Sigma Nat (Id Nat (idx 0) (succ zero))) (Pair (succ zero) (Refl (succ zero)))))
                           (Judged "k" $q $p))))))

(= (_o-fake-nm $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma Nat (Id Nat (idx 0) (succ zero))))) (Judged "k" $q $p)))
      ((type:normal $_x) (let $p (quote (Normal (Sigma Nat (Id Nat (idx 0) zero)) (Pair (succ zero) (Refl (succ zero)))))
                           (Judged "k" $q $p))))))

(= (_o-fake-sig $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma Nat (Id Nat (idx 0) (succ zero))))) (Judged "k1" $q $p)))
      ((type:normal $_x) (let $p (quote (Normal (Sigma Nat (Id Nat (idx 0) (succ zero))) (Pair (succ zero) (Refl (succ zero)))))
                           (Judged "k2" $q $p))))))

(= (_o-fake-ok $q)
   (case $q
     (((type:infer $_x) (let $p (quote (Typed (Sigma Nat (Id Nat (idx 0) (succ zero))))) (Judged "k" $q $p)))
      ((type:normal $_x) (let $p (quote (Normal (Sigma Nat (Id Nat (idx 0) (succ zero))) (Pair (succ zero) (Refl (succ zero)))))
                           (Judged "k" $q $p))))))

(= (_o-fake-res $q) (Judged "k" $q (Residual domain-required $q)))

!(let* (((Signature $s1) (math:stamp &v1))
        ((Signature $s2) (math:stamp &v2))
        ($r1 (math:reviewer &v1))
        ($r2 (math:reviewer &v2))
        ($t0 (_o-apply (car-atom &late-v1)))
        ($ann-wit (quote (Ann (Sigma m Nat (Id Nat m (App (Ref spec) (succ zero))))
                              (Pair (succ (succ zero)) (Refl (succ (succ zero)))))))
        ((Judged $_a1 $_a2 $ann-inf) (App $r1 (quote (type:infer $ann-wit))))
        ($non-dep (quote (Pair (succ zero) (Refl (succ zero)))))
        ($fake-ev  (fn q (_o-fake-ev q)))
        ($fake-ty  (fn q (_o-fake-ty q)))
        ($fake-nm  (fn q (_o-fake-nm q)))
        ($fake-sig (fn q (_o-fake-sig q)))
        ($fake-ok  (fn q (_o-fake-ok q)))
        ($fake-res (fn q (_o-fake-res q))))
   (Oracle
     (Bindings
       (Head &head) (Scale &scale) (Early &early) (OpenCall &open-call) (Boost &boost) (LamProto &lam-proto)
       (LateV1 &late-v1) (LateV2 &late-v2)
       (BadV1Cross &bad-v1-cross) (BadV2Cross &bad-v2-cross)
       (BadUnrelBare &bad-unrelated-bare) (BadUnrelRefl &bad-unrelated-refl)
       (BadWrongIdxAnn &bad-wrong-index-ann) (BadWrongDomNat &bad-wrong-dom-nat)
       (BadWrongDomIdx &bad-wrong-dom-idx) (BadWrongBoostDom &bad-wrong-boost-dom)
       (BadBoostProof &bad-boost-proof) (BadLamUnrel &bad-lam-unrelated)
       (BadLamDomIdx &bad-lam-dom-idx) (BadProtoDom &bad-proto-dom))
     (Decls (_o-decls &v1) (_o-decls &v2))
     (Stamps $s1 $s2)
     (AnnWitnessInf (car-atom $ann-inf))
     (DirectV1 (map-atom &late-v1 $a (_o-full $r1 $a)))
     (DirectV2 (map-atom &late-v2 $a (_o-full $r2 $a)))
     (AllV1InV2 (map-atom &late-v1 $a (_o-infer-tag $r2 $a)))
     (AllV2InV1 (map-atom &late-v2 $a (_o-infer-tag $r1 $a)))
     (NegativesInV1
       (_o-infer-tag $r1 &bad-v1-cross)
       (_o-infer-tag $r1 &bad-unrelated-bare)
       (_o-infer-tag $r1 &bad-unrelated-refl)
       (_o-infer-tag $r1 &bad-wrong-index-ann)
       (_o-infer-tag $r1 &bad-wrong-dom-nat)
       (_o-infer-tag $r1 &bad-wrong-dom-idx)
       (_o-infer-tag $r1 &bad-wrong-boost-dom)
       (_o-infer-tag $r1 &bad-boost-proof)
       (_o-infer-tag $r1 &bad-lam-unrelated)
       (_o-infer-tag $r1 &bad-lam-dom-idx)
       (_o-infer-tag $r1 &bad-proto-dom))
     (NegativesInV2
       (_o-infer-tag $r2 &bad-v2-cross)
       (_o-infer-tag $r2 &bad-unrelated-bare)
       (_o-infer-tag $r2 &bad-unrelated-refl)
       (_o-infer-tag $r2 &bad-wrong-dom-nat)
       (_o-infer-tag $r2 &bad-wrong-dom-idx)
       (_o-infer-tag $r2 &bad-lam-unrelated)
       (_o-infer-tag $r2 &bad-lam-dom-idx)
       (_o-infer-tag $r2 &bad-proto-dom))
     (HelperProbes
       (== (apply-late (quote (a b c))) (_o-apply (quote (a b c))))
       (observe-app $r1 $t0)
       (take (search (observe-app $r1 $non-dep)) 5)
       (observe-app $fake-ev (quote (App f x)))
       (observe-app $fake-ty (quote (App f x)))
       (observe-app $fake-nm (quote (App f x)))
       (observe-app $fake-sig (quote (App f x)))
       (observe-app $fake-ok (quote (Pair (succ zero) (Refl (succ zero)))))
       (observe-app $fake-ok (quote (NotApp x)))
       (infer-verdict $r1 (car-atom &late-v1))
       (infer-verdict $r1 &bad-v1-cross)
       (infer-verdict $r1 &bad-wrong-dom-nat)
       (infer-verdict $fake-res (car-atom &late-v1))
       (verdict (quote (Residual domain-required q)))
       (verdict (quote (Rejected domain q)))
       (verdict (quote (Typed Nat)))
       (verdict Foo))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}
    B = {entry[0].text: entry[1] for entry in data["Bindings"]}

    # 1. Stamps, exposed call head with empty suffix, and FULL de Bruijn ASTs of every module decl + &lam-proto.
    s1, s2 = data["Stamps"]
    check(s1 != s2, "&v1 and &v2 must have distinct signatures")
    check(B["Head"] == (S("Ref"), S("invoke")), f"&head mismatch: {B['Head']!r}")
    scale_db = to_db(B["Scale"])
    check(scale_db == to_db(parse_sexprs("(fn x Nat (succ (succ x)))")[0]), "&scale mismatch")
    check(B["Early"] == (B["Scale"],), "&early mismatch")
    check(B["OpenCall"] == (S("Call"), B["Head"], B["Early"], ()), f"&open-call must have empty suffix: {B['OpenCall']!r}")
    check(to_db(B["LamProto"]) == EXP_LAM_PROTO_BD, "&lam-proto AST mismatch")

    check(len(data["Decls"]) == 2, "expected 2 decl lists")
    for (vname, spec_src), decls in zip([("v1", "(fn k Nat (succ k))"), ("v2", "(fn k Nat (succ (succ k)))")], data["Decls"]):
        check([d[1].text for d in decls] == ["Nat", "add", "bias", "spec", "ChannelProto", "invoke"], f"{vname} decls")
        by_name = {d[1].text: d[2] for d in decls}
        check(by_name["add"][0] == S("Definition") and to_db(by_name["add"][1]) == EXP_ADD_TY
              and to_db(by_name["add"][2]) == EXP_ADD_BD, f"{vname} add AST mismatch")
        check(by_name["bias"][0] == S("Definition") and by_name["bias"][1] == S("Nat")
              and peano_to_int(by_name["bias"][2]) == 1, f"{vname} bias mismatch")
        check(by_name["spec"][0] == S("Definition") and to_db(by_name["spec"][1]) == EXP_SPEC_TY
              and to_db(by_name["spec"][2]) == to_db(parse_sexprs(spec_src)[0]), f"{vname} spec mismatch")
        check(by_name["ChannelProto"][0] == S("Definition") and to_db(by_name["ChannelProto"][1]) == EXP_PROTO_TY
              and to_db(by_name["ChannelProto"][2]) == EXP_CHANNEL_BD, f"{vname} ChannelProto AST mismatch")
        check(by_name["invoke"][0] == S("Definition") and to_db(by_name["invoke"][1]) == EXP_INVOKE_TY
              and to_db(by_name["invoke"][2]) == EXP_INVOKE_BD, f"{vname} invoke AST mismatch")

    # 2. Full diversity checks on BOTH &late-v1 and &late-v2 + distinctiveness & role fidelity of every &bad-* control.
    lv1, lv2 = B["LateV1"], B["LateV2"]
    ref_ch, lam_p = (S("Ref"), S("ChannelProto")), B["LamProto"]
    check([(x[0], peano_to_int(x[1]), len(x)) for x in lv1] == [
        (ref_ch, 0, 4), (ref_ch, 0, 4), (ref_ch, 1, 5), (lam_p, 0, 4), (lam_p, 1, 4),
    ], f"&late-v1 diversity mismatch: {lv1!r}")
    check([(x[0], peano_to_int(x[1]), len(x)) for x in lv2] == [
        (ref_ch, 0, 4), (ref_ch, 1, 5), (lam_p, 0, 4), (lam_p, 1, 4),
    ], f"&late-v2 diversity mismatch: {lv2!r}")
    conv_refl_arg = lv1[1][3][2][1]
    conv_non_canon = False
    try:
        peano_to_int(conv_refl_arg)
    except AssertionError:
        conv_non_canon = True
    check(conv_non_canon and eval_closed_nat(conv_refl_arg) == 1, f"lv1[1] must use non-canonical Refl: {conv_refl_arg!r}")

    check(B["BadV1Cross"] == lv2[0] and B["BadV2Cross"] == lv1[0], "cross-version controls must match opposing valid inputs")
    bad_keys = ["BadV1Cross", "BadV2Cross", "BadUnrelBare", "BadUnrelRefl", "BadWrongIdxAnn",
                "BadWrongDomNat", "BadWrongDomIdx", "BadWrongBoostDom", "BadBoostProof",
                "BadLamUnrel", "BadLamDomIdx", "BadProtoDom"]
    check(len({B[k] for k in bad_keys}) == len(bad_keys), "all &bad-* controls must be pairwise distinct")
    check(data["AnnWitnessInf"] == (S("Typed"),), "&bad-wrong-index-ann witness must itself typecheck in &v1")
    check(B["BadWrongBoostDom"][:4] == lv1[2][:4] and B["BadBoostProof"][:4] == lv1[2][:4],
          "boost negative controls must share valid args 0..3 with lv1[2]")

    def check_full_row(row, exp_val, label):
        check(isinstance(row, tuple) and len(row) == 6 and row[0] == S("FullRow"), f"{label} bad row: {row!r}")
        head, diff, inf_T, norm_T, nv = row[1], row[2], row[3], row[4], row[5]
        check(head == S("App") and diff == S("True"), f"{label}: written application must differ from normal answer")
        for ty_name, ty in (("infer", inf_T), ("normal", norm_T)):
            check(isinstance(ty, tuple) and len(ty) == 3 and ty[0] == S("Sigma") and ty[1] == S("Nat")
                  and isinstance(ty[2], tuple) and len(ty[2]) == 4
                  and ty[2][:3] == (S("Id"), S("Nat"), (S("idx"), 0))
                  and peano_to_int(ty[2][3]) == exp_val, f"{label} {ty_name} type mismatch: {ty!r}")
        check(isinstance(nv, tuple) and len(nv) == 3 and nv[0] == S("Pair")
              and peano_to_int(nv[1]) == exp_val
              and isinstance(nv[2], tuple) and len(nv[2]) == 2 and nv[2][0] == S("Refl")
              and peano_to_int(nv[2][1]) == exp_val, f"{label} normal answer mismatch: {nv!r}")

    # 3. Native differential: check every positive & cross-version case against independent Python oracle.
    for vname, spec_fn, llist, key in (("v1", lambda k: k + 1, lv1, "DirectV1"),
                                       ("v2", lambda k: k + 2, lv2, "DirectV2")):
        rows_v = data[key][0]
        check(len(rows_v) == len(llist), f"{vname} row count mismatch")
        for idx, (args_ast, row) in enumerate(zip(llist, rows_v)):
            pred = py_eval_protocol(args_ast, spec_fn, scale_db)
            check(pred[0] == "Ok", f"{vname}#{idx} Python oracle unexpectedly rejected: {pred}")
            check_full_row(row, pred[1], f"{vname}#{idx}")

    for idx, (args_ast, got) in enumerate(zip(lv1, data["AllV1InV2"][0])):
        check(py_eval_protocol(args_ast, lambda k: k + 2, scale_db) == ("Rejected", "endpoints")
              and got == (S("Rejected"), S("endpoints")), f"v1#{idx} in v2 mismatch: {got!r}")
    for idx, (args_ast, got) in enumerate(zip(lv2, data["AllV2InV1"][0])):
        check(py_eval_protocol(args_ast, lambda k: k + 1, scale_db) == ("Rejected", "endpoints")
              and got == (S("Rejected"), S("endpoints")), f"v2#{idx} in v1 mismatch: {got!r}")

    # 4. Negative controls in BOTH v1 and v2 match independent Python oracle's exact rejection reason!
    neg_v1_keys = ["BadV1Cross", "BadUnrelBare", "BadUnrelRefl", "BadWrongIdxAnn", "BadWrongDomNat",
                   "BadWrongDomIdx", "BadWrongBoostDom", "BadBoostProof", "BadLamUnrel", "BadLamDomIdx", "BadProtoDom"]
    check(len(data["NegativesInV1"]) == len(neg_v1_keys), "NegativesInV1 count")
    for kname, got in zip(neg_v1_keys, data["NegativesInV1"]):
        pred = py_eval_protocol(B[kname], lambda k: k + 1, scale_db)
        check(pred[0] == "Rejected" and got == (S("Rejected"), S(pred[1])),
              f"v1 negative {kname} mismatch: got={got!r} exp={pred!r}")

    neg_v2_keys = ["BadV2Cross", "BadUnrelBare", "BadUnrelRefl", "BadWrongDomNat",
                   "BadWrongDomIdx", "BadLamUnrel", "BadLamDomIdx", "BadProtoDom"]
    check(len(data["NegativesInV2"]) == len(neg_v2_keys), "NegativesInV2 count")
    for kname, got in zip(neg_v2_keys, data["NegativesInV2"]):
        pred = py_eval_protocol(B[kname], lambda k: k + 2, scale_db)
        check(pred[0] == "Rejected" and got == (S("Rejected"), S(pred[1])),
              f"v2 negative {kname} mismatch: got={got!r} exp={pred!r}")

    # 5. Anti-spoofing helper probes (apply-late, observe-app 8 probes, infer-verdict 4 probes, verdict 4 probes).
    hp = data["HelperProbes"]
    one = (S("succ"), S("zero"))
    obs_false = (S("Obs"), (S("Written"), S("App")), (S("Normal"), one), (S("Checked"), S("False")))
    check(hp[0] == S("True"), f"apply-late probe failed: {hp[0]!r}")
    check(parse_obs(hp[1]) == 4, f"observe-app valid probe failed: {hp[1]!r}")
    check(hp[2] == (S("Page"), (), S("complete")), f"observe-app must reject non-dependent pair: {hp[2]!r}")
    check(hp[3] == obs_false, f"observe-app must fail bad Refl: {hp[3]!r}")
    check(hp[4] == obs_false, f"observe-app must fail mismatched infer type: {hp[4]!r}")
    check(hp[5] == obs_false, f"observe-app must fail mismatched normal type: {hp[5]!r}")
    check(hp[6] == obs_false, f"observe-app must fail mismatched Judged signatures: {hp[6]!r}")
    check(hp[7] == (S("Obs"), (S("Written"), S("Pair")), (S("Normal"), one), (S("Checked"), S("False"))),
          f"observe-app must detect written == normal: {hp[7]!r}")
    check(hp[8] == (S("Obs"), (S("Written"), S("NotApp")), (S("Normal"), one), (S("Checked"), S("True"))),
          f"observe-app must report actual head NotApp: {hp[8]!r}")
    check(hp[9:13] == (S("Typed"), (S("Rejected"), S("endpoints")), (S("Rejected"), S("domain")),
                       (S("Residual"), S("domain-required"))), f"infer-verdict probes mismatch: {hp[9:13]!r}")
    check(hp[13:] == ((S("Residual"), S("domain-required")), (S("Rejected"), S("domain")), S("Typed"), S("Foo")),
          f"verdict probes mismatch: {hp[13:]!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== COMPUTED-PROTOCOL EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  computed_protocol.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    self_test_oracle()
    verify_surface()
    verify_example(binary)
    verify_coupled_oracle(binary)
    print("PASS: computed_protocol (Ref & lambda computed Pi, v1/v2 shift, unrelated proofs vs wrong-domain lambdas)")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
