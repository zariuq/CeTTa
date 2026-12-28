"""Verify examples/relay/branch_questions.metta via compact independent QTree predictor & AST checks."""
import argparse
from pathlib import Path
from check_computed_protocol import eval_closed_nat, peano_to_int, to_db
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/branch_questions.metta"
DISALLOWED = frozenset({"add-atom", "remove-atom", "add-reduct", "add-atoms", "remove-all-atoms",
                        "change-state!", "new-state", "import!"})
BUILTINS = frozenset({"if", "case", "==", "and", "or", "not", "let", "let*", "fn", "quote", "bind!",
                      "map-atom", "foldl-atom", "car-atom", "cdr-atom", "get-metatype"})

EXP_ADD_TY = to_db(parse_sexprs("(Pi a Nat (Pi b Nat Nat))")[0])
EXP_ADD = to_db(parse_sexprs("(fn a (fn b (IndG Nat (Params) (fn k Nat) (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih))))) (Indices) a)))")[0])
EXP_QTREE_CTORS = [
    ("leaf", to_db(parse_sexprs("(Pi expected Nat (QTree zero))")[0])),
    ("step", to_db(parse_sexprs("(Pi d Nat (Pi req Nat (Pi next (QTree d) (QTree (succ d)))))")[0])),
    ("branch", to_db(parse_sexprs("(Pi d Nat (Pi children (Pi choice Nat (QTree d)) (QTree (succ d))))")[0])),
]
EXP_ASKTYPE_TY = to_db(parse_sexprs("(Pi d Nat (Pi q (QTree d) (Sort 0)))")[0])
EXP_ASKTYPE_BD = to_db(parse_sexprs(
    "(fn d Nat (fn q (QTree d) (IndG QTree (Params) (fn k (fn t (Sort 0))) (Cases"
    " (Case leaf (fn exp (Sigma out Nat (Id Nat out exp))))"
    " (Case step (fn k (fn req (fn nx (fn ih (Pi w (Sigma m Nat (Id Nat m req)) ih))))))"
    " (Case branch (fn k (fn ch (fn ih (Pi choice Nat (App ih choice))))))) (Indices d) q)))"
)[0])
EXP_ANSWER_TY = to_db(parse_sexprs("(Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q)))")[0])
EXP_ANSWER_BD = to_db(parse_sexprs(
    "(fn d Nat (fn q (QTree d) (IndG QTree (Params) (fn k (fn t (App (App (Ref AskType) k) t))) (Cases"
    " (Case leaf (fn exp (Pair exp (Refl exp))))"
    " (Case step (fn k (fn req (fn nx (fn ih (fn w (Sigma m Nat (Id Nat m req)) ih))))))"
    " (Case branch (fn k (fn ch (fn ih (fn choice Nat (App ih choice))))))) (Indices d) q)))"
)[0])
EXP_DIR_STEP = to_db(parse_sexprs("(fn w (fn c (Pair (succ c) (Refl (succ c)))))")[0])
EXP_HELPERS = {
    t[1][0].text: t for t in parse_sexprs("""
(= (apply-args $h $args) (foldl-atom $args $h $acc $x (quote (App $acc $x))))
(= (verdict $res) (case $res (((Checked $_t) Checked) ((Rejected $why $_q) (Rejected $why))
   ((Residual $why $_q) (Residual $why)) ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))
(= (check-in $rev $term $ty) (let (Judged $_k $_q $res) (App $rev (quote (type:check $term $ty))) (verdict $res)))
(= (spine-obs $rev $h $args) (let (Judged $_k $_q (Spine $path $_out $stop)) (App $rev (quote (type:spine $h $args)))
   (Shape (map-atom $path $s (car-atom $s)) (case $stop (((Rejected $why $_d) (Rejected $why)) ($other $other))))))
(= (eval-q $rev $h $args)
   (let* (($term (apply-args $h $args))
          ((Judged $k1 $_q1 (Spine $path $_out Done)) (App $rev (quote (type:spine $h $args))))
          ((Judged $k2 $_q2 (Normal (Sigma Nat (Id Nat (idx 0) $rhs)) (Pair $val (Refl $ev))))
           (App $rev (quote (type:normal $term)))))
     (QObs (Steps (map-atom $path $s (car-atom $s))) (Normal $val)
           (Consistent (and (== $k1 $k2) (and (== $val $rhs) (== $val $ev)))))))
""")
}
EXP_SUMMARY = parse_sexprs("""
!(BranchQuestions
   (Accepted (Leaf (eval-q &rev &head &args-leaf)) (Step (eval-q &rev &head &args-step))
     (StepConv (eval-q &rev &head &args-step-conv)) (Branch0 (eval-q &rev &head &args-br0))
     (Branch2 (eval-q &rev &head &args-br2)) (Nested (eval-q &rev &head &args-nest)))
   (DirectChecks (DirStepOk (check-in &rev &dir-step &ty-step))
     (DirStepOnBranch (check-in &rev &dir-step &ty-branch)) (DirBadWitness (check-in &rev &bad-dir-wit &ty-step)))
   (NegativeSpines (ExtraArg (spine-obs &rev &head &bad-extra)) (WrongIndex (spine-obs &rev &head &bad-wrong-idx))
     (WrongWitStep (spine-obs &rev &head &bad-wrong-wit-step)) (WrongWitBr (spine-obs &rev &head &bad-wrong-wit-br))
     (SwappedOrder (spine-obs &rev &head &bad-swap))))
""")


# --- Compact independent Python QTree interpreter & spine/answer predictor ---

def int_to_db(n):
    t = ("const", "zero")
    for _ in range(n):
        t = ("succ", t)
    return t


def is_nat_db(term, depth):
    tag = term[0]
    if tag == "const":
        return term[1] == "zero"
    if tag == "var":
        return 0 <= term[1] < depth
    if tag == "succ" and len(term) == 2:
        return is_nat_db(term[1], depth)
    if tag == "App" and len(term) == 3 and term[1][0] == "App" and term[1][1] == ("Ref", "add"):
        return is_nat_db(term[1][2], depth) and is_nat_db(term[2], depth)
    return False


def eval_nat_db(term, env):
    tag = term[0]
    if tag == "const" and term[1] == "zero":
        return 0
    if tag == "var" and 0 <= term[1] < len(env) and env[term[1]] is not None:
        return env[term[1]]
    if tag == "succ" and len(term) == 2:
        return 1 + eval_nat_db(term[1], env)
    if tag == "App" and len(term) == 3 and term[1][0] == "App" and term[1][1] == ("Ref", "add"):
        return eval_nat_db(term[1][2], env) + eval_nat_db(term[2], env)
    raise AssertionError(f"unsupported Nat db expr: {term!r}")


def tree_depth(tree_db, depth=0):
    """Recursively validate a QTree AST and return its exact depth, or None if ill-typed."""
    tag = tree_db[0]
    if tag == "leaf" and len(tree_db) == 2:
        return 0 if is_nat_db(tree_db[1], depth) else None
    if tag == "step" and len(tree_db) == 4:
        try:
            d = eval_nat_db(tree_db[1], ())
        except AssertionError:
            return None
        if not is_nat_db(tree_db[2], depth) or tree_depth(tree_db[3], depth) != d:
            return None
        return d + 1
    if tag == "branch" and len(tree_db) == 3:
        try:
            d = eval_nat_db(tree_db[1], ())
        except AssertionError:
            return None
        lam = tree_db[2]
        if lam[0] != "Lam" or lam[1] != ("const", "Nat") or tree_depth(lam[2], depth + 1) != d:
            return None
        return d + 1
    return None


def py_predict_answer(args_ast):
    """Independently predict (steps_tags, stop_status, final_nat_or_None) for (Ref answer) on args_ast."""
    check(len(args_ast) >= 2, f"need (d, tree, ...): {args_ast!r}")
    d = eval_closed_nat(args_ast[0])
    tree, env = to_db(args_ast[1]), ()
    steps = [S("Input")]
    if tree_depth(tree) != d:
        return tuple(steps), (S("Rejected"), S("type-mismatch")), None
    steps.append(S("Input"))
    rem = list(args_ast[2:])
    while True:
        tag = tree[0]
        if tag == "leaf":
            return (tuple(steps), S("NotFunction"), None) if rem else (tuple(steps), S("Done"), eval_nat_db(tree[1], env))
        if not rem:
            return tuple(steps), S("Done"), None
        x = rem.pop(0)
        if tag == "step":
            req = eval_nat_db(tree[2], env)
            if isinstance(x, tuple) and len(x) == 3 and x[0] == S("Ann"):
                exp_sig = ("Sigma", ("const", "Nat"), ("Id", ("const", "Nat"), ("var", 0), int_to_db(req)))
                if to_db(x[1]) != exp_sig:
                    return tuple(steps), (S("Rejected"), S("type-mismatch")), None
                x = x[2]
            if not (isinstance(x, tuple) and len(x) == 3 and x[0] == S("Pair")
                    and isinstance(x[2], tuple) and len(x[2]) == 2 and x[2][0] == S("Refl")):
                return tuple(steps), (S("Rejected"), S("type-mismatch")), None
            try:
                m, r = eval_closed_nat(x[1]), eval_closed_nat(x[2][1])
            except AssertionError:
                return tuple(steps), (S("Rejected"), S("type-mismatch")), None
            if m != r or m != req:
                return tuple(steps), (S("Rejected"), S("endpoints")), None
            steps.append(S("Opened"))
            tree = tree[3]
        elif tag == "branch":
            try:
                choice = eval_closed_nat(x)
            except AssertionError:
                return tuple(steps), (S("Rejected"), S("type-mismatch")), None
            steps.append(S("Opened"))
            env = (choice,) + env
            tree = tree[2][2]
        else:
            raise AssertionError(f"unknown QTree ctor: {tree!r}")


def self_test_predictor():
    """Regression checks on tree_depth & py_predict_answer (ill-typed subtree, bad Pair, Ann, convertible choice)."""
    check(py_predict_answer(parse_sexprs("((succ (succ zero)) (step (succ zero) zero (leaf zero)))")[0]) ==
          ((S("Input"),), (S("Rejected"), S("type-mismatch")), None), "ill-typed subtree must fail")
    check(py_predict_answer(parse_sexprs("((succ zero) (step zero zero (leaf zero)) (Pair (Refl zero) (Refl zero)))")[0]) ==
          ((S("Input"), S("Input")), (S("Rejected"), S("type-mismatch")), None), "bad Pair must fail cleanly")
    check(py_predict_answer(parse_sexprs("((succ zero) (step zero (succ zero) (leaf zero)) (Ann (Sigma m Nat (Id Nat m (succ zero))) (Pair (succ zero) (Refl (succ zero)))))")[0]) ==
          ((S("Input"), S("Input"), S("Opened")), S("Done"), 0), "Ann witness must pass")
    check(py_predict_answer(parse_sexprs("((succ zero) (branch zero (fn c Nat (leaf c))) (Fst (Pair (succ zero) zero)))")[0]) ==
          ((S("Input"), S("Input"), S("Opened")), S("Done"), 1), "convertible branch choice must pass")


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
    check(not any(s == "interface" or s.startswith("interface:") for s in all_syms), "no interface:* work allowed")
    eqs, binds, decls, imports, i = {}, {}, set(), 0, 0
    while i < len(hdr):
        t = hdr[i]
        if isinstance(t, tuple) and len(t) == 3 and t[0] == S("="):
            check(isinstance(t[1], tuple) and t[1] and isinstance(t[1][0], S), f"bad '=': {t!r}")
            h = t[1][0].text
            check(h not in eqs and h in EXP_HELPERS and h not in BUILTINS, f"bad '=' def {h!r}")
            eqs[h] = t; i += 1
        elif isinstance(t, tuple) and len(t) == 3 and t[0] == S(":") and isinstance(t[1], S):
            check(t[1].text not in decls, f"duplicate decl {t[1].text}"); decls.add(t[1].text); i += 1
        elif t == S("!") and i + 1 < len(hdr) and isinstance(hdr[i + 1], tuple):
            f = hdr[i + 1]
            if f[0] == S("bind!") and len(f) == 3 and isinstance(f[1], S):
                check(f[1].text not in binds, f"dup bind! {f[1].text}"); binds[f[1].text] = f[2]
            elif f == (S("import-as!"), S("&self"), S("mathematics"), S("math")):
                imports += 1
            else:
                raise AssertionError(f"unexpected directive: {f!r}")
            i += 2
        else:
            raise AssertionError(f"unexpected header form: {t!r}")
    check(imports == 1 and decls == {"add", "QTree", "AskType", "answer"}, f"bad imports/decls: {imports}, {sorted(decls)}")
    check(eqs == EXP_HELPERS, f"helper AST mismatch: {sorted(eqs)}")
    req_binds = {"&m", "&rev", "&head", "&type-head", "&t-leaf", "&t-step", "&t-branch", "&t-nested", "&t-depth1",
                 "&w1", "&w2", "&w2-conv", "&w3", "&ty-step", "&ty-branch", "&dir-step", "&bad-dir-wit",
                 "&args-leaf", "&args-step", "&args-step-conv", "&args-br0", "&args-br2", "&args-nest",
                 "&bad-extra", "&bad-wrong-idx", "&bad-wrong-wit-step", "&bad-wrong-wit-br", "&bad-swap"}
    check(set(binds) == req_binds, f"bindings diff: missing={sorted(req_binds - set(binds))} extra={sorted(set(binds) - req_binds)}")
    check(binds["&m"] == (S("math:freeze"),) and binds["&rev"] == (S("math:reviewer"), S("&m")), "&m/&rev must use real freeze/reviewer")
    check(summ == EXP_SUMMARY, f"unexpected summary AST: {summ!r}")


def check_opened_sigma(step, exp_req, label):
    check(isinstance(step, tuple) and len(step) == 3 and step[0] == S("Opened")
          and isinstance(step[2], tuple) and len(step[2]) == 3 and step[2][0] == S("Pi")
          and isinstance(step[2][1], tuple) and len(step[2][1]) == 3 and step[2][1][:2] == (S("Sigma"), S("Nat"))
          and isinstance(step[2][1][2], tuple) and len(step[2][1][2]) == 4
          and step[2][1][2][:3] == (S("Id"), S("Nat"), (S("idx"), 0))
          and peano_to_int(step[2][1][2][3]) == exp_req, f"{label} expected Opened Sigma({exp_req}): {step!r}")


def check_opened_nat(step, label):
    check(isinstance(step, tuple) and len(step) == 3 and step[0] == S("Opened")
          and isinstance(step[2], tuple) and len(step[2]) == 3 and step[2][:2] == (S("Pi"), S("Nat")),
          f"{label} expected Opened Pi Nat: {step!r}")


def verify_example_and_oracle(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and len(rows[0]) == 4 and rows[0][0] == S("BranchQuestions"), f"bad output: {rows!r}")
    sec = {s[0].text: {kv[0].text: kv[1] for kv in s[1:]} for s in rows[0][1:]}
    check(set(sec) == {"Accepted", "DirectChecks", "NegativeSpines"}, f"sections: {sorted(sec)}")
    check(sec["DirectChecks"] == {
        "DirStepOk": S("Checked"), "DirStepOnBranch": (S("Rejected"), S("type-mismatch")),
        "DirBadWitness": (S("Rejected"), S("endpoints")),
    }, f"DirectChecks: {sec['DirectChecks']!r}")

    probe = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0] + """
(= (_o-decls $m) (let (Answers ($ds)) (module:query $m (quote (type:declarations))) (cdr-atom $ds)))
!(let* (((Signature $sig) (math:stamp &m))
        ($ds (_o-decls &m))
        ($da (let* (($t &ty-step) ($d &dir-step)) (quote (Ann $t $d))))
        ($w2 &w2) ($hd &head) ($ast &args-step) ($abr0 &args-br0) ($abr2 &args-br2) ($td1 &t-depth1)
        ($sp-dir (App &rev (quote (type:spine $da ($w2 (succ zero))))))
        ($nm-dir (App &rev (quote (type:normal (App (App $da $w2) (succ zero))))))
        ($sp-st  (App &rev (quote (type:spine $hd $ast))))
        ($sp-br0 (App &rev (quote (type:spine $hd $abr0))))
        ($sp-br2 (App &rev (quote (type:spine $hd $abr2))))
        ($ok-d1  (check-in &rev (quote (App (App (Ref answer) (succ zero)) $td1))
                                (quote (App (App (Ref AskType) (succ zero)) $td1)))))
   (Oracle
     (Stamp $sig) (Decls $ds)
     (Core &head &type-head &dir-step &bad-dir-wit &ty-step &ty-branch &t-leaf &t-step &t-branch &t-nested &t-depth1)
     (PosArgs &args-leaf &args-step &args-step-conv &args-br0 &args-br2 &args-nest)
     (NegArgs &bad-extra &bad-wrong-idx &bad-wrong-wit-step &bad-wrong-wit-br &bad-swap)
     (DirSpine $sp-dir) (DirNorm $nm-dir) (StepSpine $sp-st) (Br0Spine $sp-br0) (Br2Spine $sp-br2) (Depth1Ok $ok-d1)
     (Probes (verdict (quote (Residual domain-required q))) (verdict (quote (Rejected endpoints q)))
             (verdict Foo) (== (apply-args (quote h) (quote (a b))) (quote (App (App h a) b))))))"""
    orows = [parse_row(r) for r in run(binary, probe)]
    check(len(orows) == 1 and orows[0][0] == S("Oracle"), f"bad Oracle: {orows!r}")
    od = {kv[0].text: kv[1:] for kv in orows[0][1:]}

    sig, decls = od["Stamp"][0], od["Decls"][0]
    for jkey in ("DirSpine", "DirNorm", "StepSpine", "Br0Spine", "Br2Spine"):
        j = od[jkey][0]
        check(isinstance(j, tuple) and len(j) == 4 and j[0] == S("Judged") and j[1] == sig, f"{jkey} stamp mismatch: {j!r}")
    check([d[1].text for d in decls] == ["Nat", "add", "QTree", "AskType", "answer"], f"decls: {decls!r}")
    by_n = {d[1].text: d[2] for d in decls}
    check(by_n["add"][0] == S("Definition") and to_db(by_n["add"][1]) == EXP_ADD_TY and to_db(by_n["add"][2]) == EXP_ADD, "add mismatch")
    check(by_n["QTree"][0] == S("Inductive") and by_n["QTree"][1] == 0
          and to_db(by_n["QTree"][2]) == to_db(parse_sexprs("(Pi d Nat (Sort 0))")[0])
          and by_n["QTree"][3][0] == S("Constructors")
          and [(c[0].text, to_db(c[1])) for c in by_n["QTree"][3][1:]] == EXP_QTREE_CTORS, f"QTree: {by_n['QTree']!r}")
    check(by_n["AskType"][0] == S("Definition") and to_db(by_n["AskType"][1]) == EXP_ASKTYPE_TY
          and to_db(by_n["AskType"][2]) == EXP_ASKTYPE_BD, "AskType mismatch")
    check(by_n["answer"][0] == S("Definition") and to_db(by_n["answer"][1]) == EXP_ANSWER_TY
          and to_db(by_n["answer"][2]) == EXP_ANSWER_BD, "answer mismatch")

    hd, thd, ds, bdw, tyst, tybr, tlf, tst, tbr, tns, td1 = od["Core"]
    two_db = int_to_db(2)
    check(hd == (S("Ref"), S("answer")) and thd == (S("Ref"), S("AskType")) and to_db(ds) == EXP_DIR_STEP
          and to_db(bdw) != EXP_DIR_STEP
          and to_db(tyst) == ("App", ("App", ("Ref", "AskType"), two_db), to_db(tst))
          and to_db(tybr) == ("App", ("App", ("Ref", "AskType"), two_db), to_db(tbr)), "Core mismatch")

    pos_names = ["Leaf", "Step", "StepConv", "Branch0", "Branch2", "Nested"]
    p_args = od["PosArgs"]
    check(set(sec["Accepted"]) == set(pos_names) and len(p_args) == len(pos_names), "PosArgs keys/count")
    check(peano_to_int(p_args[0][0]) == 0 and len(p_args[0]) == 2 and to_db(p_args[0][1]) == to_db(tlf) and to_db(tlf)[0] == "leaf", "Leaf")
    check(peano_to_int(p_args[1][0]) == 2 and to_db(p_args[1][1]) == to_db(tst) and to_db(tst)[0] == "step"
          and peano_to_int(p_args[1][2][2][1]) == 2, "Step canonical Refl")
    check(peano_to_int(p_args[2][0]) == 2 and to_db(p_args[2][1]) == to_db(tst) and p_args[2][3] == p_args[1][3], "StepConv subject/choice")
    conv_r = p_args[2][2][2][1]
    is_lit = False
    try:
        peano_to_int(conv_r); is_lit = True
    except AssertionError:
        pass
    check(not is_lit and eval_closed_nat(conv_r) == 2, f"StepConv must use non-canonical Refl: {conv_r!r}")
    check(peano_to_int(p_args[3][0]) == 2 and to_db(p_args[3][1]) == to_db(tbr) and to_db(tbr)[0] == "branch"
          and peano_to_int(p_args[4][0]) == 2 and to_db(p_args[4][1]) == to_db(tbr)
          and peano_to_int(p_args[3][2]) == 0 and peano_to_int(p_args[4][2]) == 2, "Branch0/Branch2 diversity")
    check(peano_to_int(p_args[5][0]) == 2 and to_db(p_args[5][1]) == to_db(tns)
          and to_db(tns)[0] == "branch" and to_db(tns)[2][2][0] == "branch" and "add" in set(walk_syms(tns)), "Nested")

    for name, args_ast in zip(pos_names, p_args):
        steps, stop, val = py_predict_answer(args_ast)
        check(stop == S("Done") and val is not None, f"pos {name} failed predictor")
        got = sec["Accepted"][name]
        check(isinstance(got, tuple) and len(got) == 4 and got[0] == S("QObs") and got[1] == (S("Steps"), steps)
              and isinstance(got[2], tuple) and len(got[2]) == 2 and got[2][0] == S("Normal") and peano_to_int(got[2][1]) == val
              and got[3] == (S("Consistent"), S("True")), f"Accepted {name} mismatch: got={got!r} exp={(steps, val)}")

    neg_names = ["ExtraArg", "WrongIndex", "WrongWitStep", "WrongWitBr", "SwappedOrder"]
    n_args = od["NegArgs"]
    check(set(sec["NegativeSpines"]) == set(neg_names) and len(n_args) == len(neg_names)
          and len({tuple(to_db(a) for a in x) for x in n_args}) == len(neg_names), "NegArgs keys/distinct")
    exp_neg_shapes = [
        ((S("Input"), S("Input"), S("Opened"), S("Opened")), S("NotFunction")),
        ((S("Input"),), (S("Rejected"), S("type-mismatch"))),
        ((S("Input"), S("Input")), (S("Rejected"), S("endpoints"))),
        ((S("Input"), S("Input"), S("Opened")), (S("Rejected"), S("endpoints"))),
        ((S("Input"), S("Input")), (S("Rejected"), S("type-mismatch"))),
    ]
    check(n_args[0][:4] == p_args[1] and len(n_args[0]) == 5, "ExtraArg must extend Step")
    check(peano_to_int(n_args[1][0]) == 2 and to_db(n_args[1][1]) == to_db(td1), "WrongIndex must supply &t-depth1 at 2")
    check(to_db(n_args[2][1]) == to_db(tst) and n_args[2][3] == p_args[1][3], "WrongWitStep must target &t-step")
    check(n_args[3][:3] == p_args[4][:3] and n_args[3][3] == p_args[3][3], "WrongWitBr must reuse Branch0 witness on Branch2")
    check(to_db(n_args[4][1]) == to_db(tst) and n_args[4][2] == S("zero") and n_args[4][3][0] == S("Pair"), "SwappedOrder role")
    for name, args_ast, exp_sh in zip(neg_names, n_args, exp_neg_shapes):
        steps, stop, _ = py_predict_answer(args_ast)
        check((steps, stop) == exp_sh and sec["NegativeSpines"][name] == (S("Shape"), steps, stop),
              f"NegativeSpines {name}: got={sec['NegativeSpines'][name]!r} pred={(steps, stop)!r} exp={exp_sh!r}")

    # Direct bare method spine/normal + both Opened domains across Step (Sigma 2 -> Nat), Br0 (Nat -> Sigma 1), Br2 (Nat -> Sigma 3).
    dsp, dnm = od["DirSpine"][0][3], od["DirNorm"][0][3]
    check(dsp[0] == S("Spine") and [x[0] for x in dsp[1]] == [S("Opened"), S("Opened")] and dsp[3] == S("Done"), f"DirSpine: {dsp!r}")
    check(isinstance(dnm, tuple) and len(dnm) == 3 and dnm[0] == S("Normal")
          and isinstance(dnm[1], tuple) and len(dnm[1]) == 3 and dnm[1][:2] == (S("Sigma"), S("Nat"))
          and isinstance(dnm[1][2], tuple) and len(dnm[1][2]) == 4
          and dnm[1][2][:3] == (S("Id"), S("Nat"), (S("idx"), 0)) and peano_to_int(dnm[1][2][3]) == 2
          and isinstance(dnm[2], tuple) and len(dnm[2]) == 3 and dnm[2][0] == S("Pair") and peano_to_int(dnm[2][1]) == 2
          and isinstance(dnm[2][2], tuple) and len(dnm[2][2]) == 2 and dnm[2][2][0] == S("Refl")
          and peano_to_int(dnm[2][2][1]) == 2, f"DirNorm: {dnm!r}")
    st_p, br0_p, br2_p = od["StepSpine"][0][3][1], od["Br0Spine"][0][3][1], od["Br2Spine"][0][3][1]
    check_opened_sigma(st_p[2], 2, "Step[2]"); check_opened_nat(st_p[3], "Step[3]")
    check_opened_nat(br0_p[2], "Br0[2]");      check_opened_sigma(br0_p[3], 1, "Br0[3]")
    check_opened_nat(br2_p[2], "Br2[2]");      check_opened_sigma(br2_p[3], 3, "Br2[3]")
    check(od["Depth1Ok"] == (S("Checked"),), f"depth-1 subject must typecheck at index 1: {od['Depth1Ok']!r}")
    check(od["Probes"] == ((S("Residual"), S("domain-required")), (S("Rejected"), S("endpoints")), S("Foo"), S("True")), f"Probes: {od['Probes']!r}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=ROOT / "cetta")
    ap.add_argument("--bench", action="store_true"); ap.add_argument("--runs", type=int, default=3)
    args = ap.parse_args(); check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    self_test_predictor(); verify_surface(); verify_example_and_oracle(binary)
    print("PASS: branch_questions (QTree indexed family, Sort-0 IndG type fold, distinct index-2 subjects & controls)")
    if args.bench:
        ex_lines = run(binary, EXAMPLE); txt = EXAMPLE.read_text()
        ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], args.runs, ex_lines)
        print(f"BENCH branch_questions.metta: {len(txt.splitlines())} lines ({len(txt.encode())} B) | {ins/1e6:.2f}M ins | proc_RSS {rss/1024:.1f} MiB | proc_sec {dt:.3f}s")


if __name__ == "__main__":
    main()
