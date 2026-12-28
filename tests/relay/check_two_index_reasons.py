"""Verify examples/relay/two_index_reasons.metta via an independent Python oracle and executable controls."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/two_index_reasons.metta"

DISALLOWED_SYMS = frozenset({
    "add-atom", "remove-atom", "add-reduct", "add-atoms",
    "remove-all-atoms", "change-state!", "new-state",
})
PROTECTED_PREFIXES = (
    "interface:", "math:", "module:", "type:", "theory:", "scope:",
    "principle:", "reasons:", "judgment:", "eqs:", "tel:", "pattern:", "induction:",
)


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains_pred(expr, pred):
    if pred(expr):
        return True
    return isinstance(expr, tuple) and any(contains_pred(part, pred) for part in expr)


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def peano_to_int(expr):
    n = 0
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 2 and cur[0] == S("succ"):
        n += 1
        cur = cur[1]
    check(cur == S("zero"), f"expected Peano Nat, got {expr!r}")
    return n


def eval_nat(expr, env, defs):
    if expr == S("zero"):
        return 0
    if isinstance(expr, S) and expr.text in env:
        return env[expr.text]
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_nat(expr[1], env, defs)
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("Ref") and isinstance(expr[1], S):
        val = defs[expr[1].text]
        check(isinstance(val, int), f"expected Nat Ref {expr[1].text!r}")
        return val
    if isinstance(expr, tuple) and len(expr) == 3 and expr[0] == S("Ref") and isinstance(expr[1], S):
        fn = defs[expr[1].text]
        check(callable(fn), f"expected function Ref {expr[1].text!r}")
        return fn(eval_nat(expr[2], env, defs))
    raise AssertionError(f"unexpected Nat AST: {expr!r}")


def eval_gauge(expr, defs, env=None):
    """Independent reference evaluator for Gauge Nat subjects returning (actual_index, value)."""
    env = {} if env is None else env
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad Gauge term: {expr!r}")
    tag = expr[0].text
    if tag == "seed":
        check(len(expr) == 4 and expr[1] == S("Nat"), f"bad seed: {expr!r}")
        idx = eval_nat(expr[2], env, defs)
        val = eval_nat(expr[3], env, defs)
        return idx, val + 1
    if tag == "step":
        check(len(expr) == 4 and expr[1] == S("Nat"), f"bad step: {expr!r}")
        idx = eval_nat(expr[2], env, defs)
        child_idx, child_val = eval_gauge(expr[3], defs, env)
        check(child_idx == idx, f"step child index mismatch: {child_idx} != {idx}")
        return idx + 1, child_val + 1
    if tag == "fork":
        check(len(expr) == 5 and expr[1] == S("Nat"), f"bad fork: {expr!r}")
        idx = eval_nat(expr[2], env, defs)
        _probe = eval_nat(expr[3], env, defs)
        fn_child = expr[4]
        check(isinstance(fn_child, tuple) and len(fn_child) == 4 and fn_child[0] == S("fn")
              and isinstance(fn_child[1], S) and fn_child[1].text not in {"zero", "succ", "Nat"}
              and fn_child[2] == S("Nat"), f"bad fork child: {fn_child!r}")
        # Method passes idx (not probe) into the recursive induction hypothesis: (succ (App ih idx)).
        child_env = dict(env)
        child_env[fn_child[1].text] = idx
        child_idx, child_val = eval_gauge(fn_child[3], defs, child_env)
        check(child_idx == idx, f"fork child index mismatch: {child_idx} != {idx}")
        return idx + 1, child_val + 1
    raise AssertionError(f"unknown Gauge constructor {tag!r}")


def eval_gauge_fold(required_idx_ast, subject_ast, defs):
    """Evaluate a Gauge fold at required_idx_ast; raises AssertionError on index mismatch."""
    req_idx = eval_nat(required_idx_ast, {}, defs)
    act_idx, val = eval_gauge(subject_ast, defs)
    check(act_idx == req_idx, f"index mismatch: subject index {act_idx} != required index {req_idx}")
    return val


def unpack_apps(expr):
    args = []
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 3 and cur[0] == S("App"):
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    return cur, args


def check_hygiene(forms, section):
    for sym in walk_symbols(tuple(forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in {section}")
    for tok in forms:
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            if isinstance(head, S):
                check(not head.text.startswith(PROTECTED_PREFIXES), f"{section} shadows stdlib {head.text!r}")


def extract_surface():
    """Verify hygiene across header + summary, real summary calls, and extract exposed ASTs."""
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    check_hygiene(header_forms, "header")
    check_hygiene(summary_forms, "summary")

    binds = {}
    for i, tok in enumerate(header_forms):
        if tok == S("!") and i + 1 < len(header_forms):
            form = header_forms[i + 1]
            if isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]
    req = {"&start", "&rev-f", "&rev-right", "&rev-both", "&head", "&subject", "&x", "&bad-zero", "&bad-one"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")

    summary_syms = set(walk_symbols(tuple(summary_forms)))
    for sym in ("interface:layer", "interface:carry-layer", "math:reviewer",
                "&start", "&rev-f", "&rev-right", "&rev-both", "&x", "&bad-zero", "&bad-one"):
        check(sym in summary_syms, f"summary missing real call/binding {sym!r}")
    check("if" not in summary_syms, "disallowed conditional branch 'if' in summary")

    head_q = binds["&head"]
    check(isinstance(head_q, tuple) and len(head_q) == 2 and head_q[0] == S("quote")
          and isinstance(head_q[1], tuple) and len(head_q[1]) == 6
          and head_q[1][:2] == (S("IndG"), S("Gauge"))
          and isinstance(head_q[1][5], tuple) and len(head_q[1][5]) == 2 and head_q[1][5][0] == S("Indices"),
          f"&head must be a 6-element quoted IndG Gauge with Indices (no subject): {head_q!r}")
    subj_q = binds["&subject"]
    check(isinstance(subj_q, tuple) and len(subj_q) == 2 and subj_q[0] == S("quote"), "&subject must be quoted")
    return head_q[1][5][1], subj_q[1]


def verify_example(binary, req_idx_ast, subject_ast):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and rows[0][0] == S("TwoIndexReasons") and len(rows[0]) == 5,
          f"unexpected summary output: {rows!r}")
    _, origin, revisions, start_vals, wrong_idx = rows[0]

    # Independent Python predictions across all 4 modules and both wrong indices.
    d_start = {"left": 0, "right": 0, "f": lambda x: 1}
    d_rev_f = {"left": 0, "right": 0, "f": lambda x: x}
    d_rev_r = {"left": 0, "right": 1, "f": lambda x: 1}
    d_both = {"left": 0, "right": 1, "f": lambda x: x}

    exp_start = eval_gauge_fold(req_idx_ast, subject_ast, d_start)
    exp_rev_f = eval_gauge_fold(req_idx_ast, subject_ast, d_rev_f)
    exp_rev_r = eval_gauge_fold(req_idx_ast, subject_ast, d_rev_r)
    check((exp_start, exp_rev_f, exp_rev_r) == (3, 2, 3),
          f"oracle sanity mismatch: {(exp_start, exp_rev_f, exp_rev_r)}")

    # Negative self-controls on Python oracle: &rev-both, index 0, and index 1 must all reject.
    for label, idx_ast, defs in (
        ("rev-both", req_idx_ast, d_both),
        ("bad-zero", S("zero"), d_start),
        ("bad-one", (S("succ"), S("zero")), d_start),
    ):
        failed = False
        try:
            eval_gauge_fold(idx_ast, subject_ast, defs)
        except AssertionError:
            failed = True
        check(failed, f"independent Python oracle failed to reject mismatched index case {label!r}")

    check(origin == (
        S("Origin"),
        (S("ByF"), S("Layer")),
        (S("ByLR"), S("Layer")),
        (S("SameNext"), S("True")),
        (S("DiffProofs"), S("True")),
        (S("ByEmpty"), (S("Pending"), S("selection"))),
        (S("ByLeftOnly"), (S("Pending"), S("selection"))),
        (S("ByRightOnly"), (S("Pending"), S("selection"))),
    ), f"unexpected Origin: {origin!r}")

    def kv_map(seq):
        return {entry[0].text: entry[1:] for entry in seq}

    check(revisions[0] == S("Revisions") and len(revisions) == 4, f"bad Revisions: {revisions!r}")
    rev_map = kv_map(revisions[1:])

    rf = kv_map(rev_map["RevF"])
    check(rf["FromF"] == ((S("Rejected"), S("interface")),) and rf["FromLR"] == (S("Layer"),)
          and rf["SameCarriedNext"] == (S("True"),), f"bad RevF: {rev_map['RevF']!r}")
    check((peano_to_int(rf["Native"][0]), peano_to_int(rf["Carried"][0])) == (exp_rev_f, exp_rev_f),
          f"RevF value mismatch: {rf!r}")

    rr = kv_map(rev_map["RevRight"])
    check(rr["FromF"] == (S("Layer"),) and rr["FromLR"] == ((S("Rejected"), S("interface")),)
          and rr["SameCarriedNext"] == (S("True"),), f"bad RevRight: {rev_map['RevRight']!r}")
    check((peano_to_int(rr["Native"][0]), peano_to_int(rr["Carried"][0])) == (exp_rev_r, exp_rev_r),
          f"RevRight value mismatch: {rr!r}")

    rb = kv_map(rev_map["RevBoth"])
    check(rb["FromF"] == (S("SourceRefused"),) and rb["FromLR"] == (S("SourceRefused"),)
          and rb["Native"] == ((S("Rejected"), S("type-mismatch")),), f"bad RevBoth: {rev_map['RevBoth']!r}")

    check(start_vals[0] == S("StartValues"), f"bad StartValues: {start_vals!r}")
    sv = kv_map(start_vals[1:])
    check(tuple(peano_to_int(sv[k][0]) for k in ("Native", "StepByF", "StepByLR")) == (exp_start,) * 3,
          f"StartValues mismatch: {sv!r}")

    check(wrong_idx == (
        S("WrongIndices"),
        (S("BadZero"), (S("Native"), (S("Rejected"), S("type-mismatch"))),
         (S("LayerF"), S("SourceRefused")), (S("LayerLR"), S("SourceRefused"))),
        (S("BadOne"), (S("Native"), (S("Rejected"), S("type-mismatch"))),
         (S("LayerF"), S("SourceRefused")), (S("LayerLR"), S("SourceRefused"))),
    ), f"unexpected WrongIndices: {wrong_idx!r}")


def verify_executable_oracle(binary, req_idx_ast):
    """Independently drive exposed bindings via probe-local helpers (no example helpers)."""
    step_subj_src = "(step Nat (Ref f (Ref left)) (seed Nat (Ref f (Ref left)) (succ (Ref f (Ref left)))))"
    step_subj_ast, = parse_sexprs(step_subj_src)
    rec_fork_src = "(fork Nat zero (succ (succ (succ zero))) (fn m Nat (seed Nat zero (succ (succ m)))))"
    rec_fork_ast, = parse_sexprs(rec_fork_src)
    valid0_src = "(seed Nat zero (succ zero))"
    valid1_src = "(step Nat zero (seed Nat zero (succ zero)))"
    valid0_ast, = parse_sexprs(valid0_src)
    valid1_ast, = parse_sexprs(valid1_src)

    probe = example_parts()[0] + f"""
(= (_o-apply $h $s)
   (let (IndG $fam $ps $m $cs $is) $h (quote (IndG $fam $ps $m $cs $is $s))))

(= (_o-with-idx $h $idx $s)
   (let (IndG $fam $ps $m $cs $_is) $h (quote (IndG $fam $ps $m $cs (Indices $idx) $s))))

(= (_o-norm $rev $t)
   (let (Judged $_k $_g $r) (App $rev (quote (type:normal $t)))
     (case $r (((Normal Nat $v) $v) ((Rejected $why $_q) (Rejected $why)) ($o $o)))))

(= (_o-eq-fn $rev $rhs)
   (let (Judged $_k $_g $r) (App $rev (quote (type:equal (Pi x Nat Nat) (Ref f) $rhs)))
     (if (== (get-metatype $r) Expression) (car-atom $r) $r)))

!(let* (($t &x)
        ($s &subject)
        ($x-rebuilt (_o-apply &head $s))
        ($rs (math:reviewer &start))
        ($rf (math:reviewer &rev-f))
        ($rr (math:reviewer &rev-right))
        ($rb (math:reviewer &rev-both))
        ((Judged $_i1 $_i2 $ind-s) (App $rs (quote (type:induction Gauge))))
        ((Judged $_i3 $_i4 $ind-f) (App $rf (quote (type:induction Gauge))))
        ((Judged $_i5 $_i6 $ind-r) (App $rr (quote (type:induction Gauge))))
        ((Judged $_i7 $_i8 $ind-b) (App $rb (quote (type:induction Gauge))))
        ($by-f  (interface:layer &start $t (Using (f)) 2000000))
        ($by-lr (interface:layer &start $t (Using (left right)) 2000000))
        ($wide  (interface:layer &start $t 2000000))
        ($by-0  (interface:layer &start $t (Using ()) 2000000))
        ($by-l  (interface:layer &start $t (Using (left)) 2000000))
        ($by-r  (interface:layer &start $t (Using (right)) 2000000))
        ((Layer $kf $srcf $Tf $out-f  (Using $nf  $rf-rows $pf))  $by-f)
        ((Layer $kl $srcl $Tl $out-lr (Using $nlr $rl-rows $plr)) $by-lr)
        ((Layer $_kw $_sw $_Tw $out-wide $_pw) $wide)
        ($c-lr-revf (interface:carry-layer &start &rev-f     $t $by-lr 2000000))
        ($c-f-revr  (interface:carry-layer &start &rev-right $t $by-f  2000000))
        ($c-f-revf  (interface:carry-layer &start &rev-f     $t $by-f  2000000))
        ($c-lr-revr (interface:carry-layer &start &rev-right $t $by-lr 2000000))
        ($c-f-both  (car-atom (interface:carry-layer &start &rev-both $t $by-f  2000000)))
        ($c-lr-both (car-atom (interface:carry-layer &start &rev-both $t $by-lr 2000000)))
        ($c-wide-f  (interface:carry-layer &start &rev-f     $t $wide  2000000))
        ($c-wide-r  (interface:carry-layer &start &rev-right $t $wide  2000000))
        ((Layer $kc1 $_1 $_2 $out-c-lr (Using $nc1 $_rc1 $pc1)) $c-lr-revf)
        ((Layer $kc2 $_4 $_5 $out-c-f  (Using $nc2 $_rc2 $pc2)) $c-f-revr)
        ($back-lr   (== $by-lr (interface:carry-layer &rev-f     &start $t $c-lr-revf 2000000)))
        ($back-f    (== $by-f  (interface:carry-layer &rev-right &start $t $c-f-revr  2000000)))
        ($replay-f-ok   (== $by-f  (interface:replay-layer &start $t $by-f  2000000)))
        ($replay-lr-ok  (== $by-lr (interface:replay-layer &start $t $by-lr 2000000)))
        ($replay-cross  (interface:replay-layer &rev-f $t $by-lr 2000000))
        ($forged (quote (Layer $kl $srcl $Tl (succ (succ (succ zero))) (Using $nlr $rl-rows $plr))))
        ($carry-forged (interface:carry-layer &start &rev-f $t $forged 2000000))
        ($swap-f-in-lr (interface:replay-layer &start $t (quote (Layer $kl $srcl $Tl $out-lr (Using $nlr $rl-rows $pf))) 2000000))
        ($swap-lr-in-f (interface:replay-layer &start $t (quote (Layer $kf $srcf $Tf $out-f  (Using $nf  $rf-rows $plr))) 2000000))
        ($dup-using    (interface:layer &start $t (Using (f f)) 2000000))
        ($bad-using    (interface:layer &start $t (Using (bogus)) 2000000))
        ((Prepared $_ps $ps) (interface:prepare-layer &start &head 0))
        ((Prepared $_pf $pf-run) (interface:prepare-layer &rev-f &head 0))
        ((Prepared $_pr $pr-run) (interface:prepare-layer &rev-right &head 0))
        ((Prepared $_pb $pb-run) (interface:prepare-layer &rev-both &head 0))
        ((Step $_p1 $_i1 $_t1 $prep-s) (App $ps $s))
        ((Step $_p2 $_i2 $_t2 $prep-f) (App $pf-run $s))
        ((Step $_p3 $_i3 $_t3 $prep-r) (App $pr-run $s))
        ($prep-b (car-atom (App $pb-run $s)))
        ($step-t (_o-apply &head (quote {step_subj_src})))
        ($step-f  (interface:layer &start $step-t (Using (f)) 2000000))
        ($step-lr (interface:layer &start $step-t (Using (left right)) 2000000))
        ($step-c-lr (interface:carry-layer &start &rev-f     $step-t $step-lr 2000000))
        ($step-c-f  (interface:carry-layer &start &rev-right $step-t $step-f  2000000))
        ((Layer $_ks1 $_a $_b $step-out-lr $_c) $step-c-lr)
        ((Layer $_ks2 $_d $_e $step-out-f  $_f) $step-c-f)
        ($rec-fork-t (_o-with-idx &head (quote (succ zero)) (quote {rec_fork_src})))
        ($bad0-t (_o-with-idx &head zero $s))
        ($bad1-t (_o-with-idx &head (quote (succ zero)) $s))
        ($ok0-t  (_o-with-idx &head zero (quote {valid0_src})))
        ($ok1-t  (_o-with-idx &head (quote (succ zero)) (quote {valid1_src}))))
   (Oracle
     (XMatchesHead (== $t $x-rebuilt))
     (BadBindingsMatch (and (== &bad-zero $bad0-t) (== &bad-one $bad1-t)))
     (SameIndAll4 (and (== $ind-s $ind-f) (and (== $ind-s $ind-r) (== $ind-s $ind-b))))
     (IndDesc $ind-s)
     (DefChecks
       (Start (_o-norm $rs (quote (Ref left))) (_o-norm $rs (quote (Ref right)))
              (_o-eq-fn $rs (quote (fn x (succ zero)))))
       (RevF  (_o-norm $rf (quote (Ref left))) (_o-norm $rf (quote (Ref right)))
              (_o-eq-fn $rf (quote (fn x x))))
       (RevR  (_o-norm $rr (quote (Ref left))) (_o-norm $rr (quote (Ref right)))
              (_o-eq-fn $rr (quote (fn x (succ zero)))))
       (Both  (_o-norm $rb (quote (Ref left))) (_o-norm $rb (quote (Ref right)))
              (_o-eq-fn $rb (quote (fn x x)))))
     (Minimality $by-0 $by-l $by-r)
     (PacketChecks
       $nf (interface:visible $rf-rows)
       $nlr (sort-atom (interface:visible $rl-rows))
       (== $srcf $t) (== $srcl $t) (== $Tf Nat) (== $Tl Nat)
       (== $kf $kl) (not (== $kc1 $kf)) (not (== $kc2 $kf)) (not (== $kc1 $kc2))
       $nc1 $nc2 (== $plr $pc1) (== $pf $pc2))
     (SameNextAll (and (== $out-f $out-lr)
                       (and (== $out-f $out-wide)
                            (and (== $out-f $out-c-f)
                                 (and (== $out-f $out-c-lr)
                                      (and (== $out-f $prep-s)
                                           (and (== $out-f $prep-f) (== $out-f $prep-r))))))))
     (DiffProofs (not (== $pf $plr)))
     (OutF $out-f)
     (StartVals (_o-norm $rs $t) (_o-norm $rs $out-f) (_o-norm $rs $out-lr))
     (RevFVals  (_o-norm $rf $t) (_o-norm $rf $out-c-lr))
     (RevRVals  (_o-norm $rr $t) (_o-norm $rr $out-c-f))
     (BothNative (_o-norm $rb $t))
     (CarryRejects $c-f-revf $c-lr-revr $c-f-both $c-lr-both $c-wide-f $c-wide-r $prep-b)
     (RoundTrips $back-lr $back-f $replay-f-ok $replay-lr-ok)
     (TamperChecks $replay-cross $carry-forged $swap-f-in-lr $swap-lr-in-f $dup-using $bad-using)
     (RecForkVal (_o-norm $rs $rec-fork-t))
     (StepCtor (car-atom $step-f) (car-atom $step-lr) (car-atom $step-c-lr) (car-atom $step-c-f)
               (interface:carry-layer &start &rev-f $step-t $step-f 2000000)
               (interface:carry-layer &start &rev-right $step-t $step-lr 2000000)
               (_o-norm $rs $step-t) (_o-norm $rf $step-out-lr) (_o-norm $rr $step-out-f))
     (WrongAndNonVacuous
       (_o-norm $rs &bad-zero)
       (car-atom (interface:layer &start &bad-zero (Using (f)) 2000000))
       (car-atom (interface:layer &start &bad-zero (Using (left right)) 2000000))
       (_o-norm $rs $ok0-t) (car-atom (interface:layer &start $ok0-t (Using ()) 2000000))
       (_o-norm $rs &bad-one)
       (car-atom (interface:layer &start &bad-one (Using (f)) 2000000))
       (car-atom (interface:layer &start &bad-one (Using (left right)) 2000000))
       (_o-norm $rs $ok1-t) (car-atom (interface:layer &start $ok1-t (Using ()) 2000000)))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}

    # 1. Surface bindings, higher-order indexed family, and exact definitions across all 4 installed signatures.
    check(data["XMatchesHead"] == (S("True"),), "&x must equal &head applied to &subject")
    check(data["BadBindingsMatch"] == (S("True"),), "&bad-zero and &bad-one must match &head at indices 0 and 1")
    check(data["SameIndAll4"] == (S("True"),), "Gauge induction descriptor must match across all 4 signatures")
    check(contains_pred(
        data["IndDesc"][0],
        lambda e: isinstance(e, tuple) and len(e) == 3 and e[0] == S("fork")
        and e[2] == (S("Fields"), S("Data"), S("Data"), (S("Each"), S("Child"))),
    ), f"Gauge fork must have higher-order (Each Child) field: {data['IndDesc'][0]!r}")

    def_rows = {r[0].text: (peano_to_int(r[1]), peano_to_int(r[2]), r[3]) for r in data["DefChecks"]}
    check(def_rows == {
        "Start": (0, 0, S("Equal")), "RevF": (0, 0, S("Equal")),
        "RevR": (0, 1, S("Equal")), "Both": (0, 1, S("Equal")),
    }, f"installed module definitions mismatch: {def_rows!r}")

    # 2. Direct minimality, Using-packet metadata, stamps, and exact proof-article preservation across carry.
    check(data["Minimality"] == ((S("Pending"), S("selection")),) * 3,
          f"minimality failed for (), (left), (right): {data['Minimality']!r}")
    check(data["PacketChecks"] == (
        (S("f"),), (S("f"),),
        (S("left"), S("right")), (S("left"), S("right")),
        S("True"), S("True"), S("True"), S("True"),
        S("True"), S("True"), S("True"), S("True"),
        (S("left"), S("right")), (S("f"),),
        S("True"), S("True"),
    ), f"PacketChecks mismatch: {data['PacketChecks']!r}")

    # 3. All valid routes produce identical one-step next expression; inspect exact 4-arg fork App spine.
    check(data["SameNextAll"] == (S("True"),), "all valid layer/carry/prepare routes must produce identical next expr")
    check(data["DiffProofs"] == (S("True"),), "Using (f) and Using (left right) must yield distinct proof articles")
    method_head, app_args = unpack_apps(data["OutF"][0])
    ref_f_left = (S("Ref"), S("f"), (S("Ref"), S("left")))
    check(len(app_args) == 4 and app_args[0] == ref_f_left and app_args[1] == (S("succ"), S("zero")),
          f"unexpected outer 4-arg fork spine: method={method_head!r} args={app_args!r}")
    ih_arg = app_args[3]
    check(isinstance(ih_arg, tuple) and len(ih_arg) == 3 and ih_arg[:2] == (S("Lam"), S("Nat"))
          and isinstance(ih_arg[2], tuple) and len(ih_arg[2]) == 7
          and ih_arg[2][:2] == (S("IndG"), S("Gauge")) and ih_arg[2][5] == (S("Indices"), ref_f_left),
          f"4th fork argument must be unreduced recursive IndG Gauge at (Ref f (Ref left)): {ih_arg!r}")

    # 4. Direct executable values against independent Python oracle (including anti-nonrecursive fork test).
    check([peano_to_int(v) for v in data["StartVals"]] == [3, 3, 3], f"StartVals mismatch: {data['StartVals']!r}")
    check([peano_to_int(v) for v in data["RevFVals"]] == [2, 2], f"RevFVals mismatch: {data['RevFVals']!r}")
    check([peano_to_int(v) for v in data["RevRVals"]] == [3, 3], f"RevRVals mismatch: {data['RevRVals']!r}")
    check(data["BothNative"] == ((S("Rejected"), S("type-mismatch")),), f"BothNative mismatch: {data['BothNative']!r}")
    d_start = {"left": 0, "right": 0, "f": lambda x: 1}
    exp_rec_fork = eval_gauge_fold((S("succ"), S("zero")), rec_fork_ast, d_start)
    check(exp_rec_fork == 4 and peano_to_int(data["RecForkVal"][0]) == exp_rec_fork,
          f"RecForkVal mismatch (ensures Case fork actually applies ih to idx): got={data['RecForkVal']!r} exp={exp_rec_fork}")

    # 5. Selective carry rejections, wide-layer fragility, round-trips, and tamper/cross-proof-swap controls.
    check(data["CarryRejects"] == (
        (S("Rejected"), S("interface")),
        (S("Rejected"), S("interface")),
        S("SourceRefused"),
        S("SourceRefused"),
        (S("Rejected"), S("article")),
        (S("Rejected"), S("article")),
        S("SourceRefused"),
    ), f"unexpected CarryRejects: {data['CarryRejects']!r}")
    check(data["RoundTrips"] == (S("True"), S("True"), S("True"), S("True")),
          f"round-trip/replay failed: {data['RoundTrips']!r}")
    check(data["TamperChecks"] == (
        S("ChangedSignature"),
        (S("OriginRefused"), (S("Rejected"), S("article"))),
        (S("Rejected"), S("article")),
        (S("Rejected"), S("article")),
        (S("Outside"), S("definitions")),
        (S("Outside"), S("definitions")),
    ), f"unexpected TamperChecks: {data['TamperChecks']!r}")

    # 6. Fresh unseen second constructor (step) at the same index with value shift [4, 3, 4].
    d_rev_f = {"left": 0, "right": 0, "f": lambda x: x}
    d_rev_r = {"left": 0, "right": 1, "f": lambda x: 1}
    exp_step = [eval_gauge_fold(req_idx_ast, step_subj_ast, d) for d in (d_start, d_rev_f, d_rev_r)]
    check(exp_step == [4, 3, 4], f"step oracle sanity mismatch: {exp_step}")
    sc = data["StepCtor"]
    check(sc[:6] == (
        S("Layer"), S("Layer"), S("Layer"), S("Layer"),
        (S("Rejected"), S("interface")), (S("Rejected"), S("interface")),
    ), f"StepCtor carry split mismatch: {sc[:6]!r}")
    check([peano_to_int(v) for v in sc[6:]] == exp_step, f"StepCtor values mismatch: {sc[6:]!r}")

    # 7. Two distinct wrong indices (&bad-zero, &bad-one) tested under both Using sets + non-vacuous Layer controls.
    exp_ok0 = eval_gauge_fold(S("zero"), valid0_ast, d_start)
    exp_ok1 = eval_gauge_fold((S("succ"), S("zero")), valid1_ast, d_start)
    check((exp_ok0, exp_ok1) == (2, 3), f"non-vacuous oracle mismatch: {(exp_ok0, exp_ok1)}")
    wnv = data["WrongAndNonVacuous"]
    check((wnv[0], wnv[1], wnv[2], peano_to_int(wnv[3]), wnv[4],
           wnv[5], wnv[6], wnv[7], peano_to_int(wnv[8]), wnv[9]) == (
        (S("Rejected"), S("type-mismatch")), S("SourceRefused"), S("SourceRefused"), exp_ok0, S("Layer"),
        (S("Rejected"), S("type-mismatch")), S("SourceRefused"), S("SourceRefused"), exp_ok1, S("Layer"),
    ), f"WrongAndNonVacuous mismatch: {wnv!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== TWO-INDEX-REASONS EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  two_index_reasons.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    req_idx_ast, subject_ast = extract_surface()
    verify_example(binary, req_idx_ast, subject_ast)
    verify_executable_oracle(binary, req_idx_ast)
    print("PASS: two_index_reasons example, independent Python oracle, selective carry-layer & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
