"""Verify examples/relay/changing_fold.metta via an independent Python oracle and executable controls."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/changing_fold.metta"

DISALLOWED_SYMS = frozenset({"add-atom", "remove-atom", "add-reduct"})
PROTECTED_PREFIXES = ("interface:", "math:", "module:")


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains(expr, target):
    if expr == target:
        return True
    return isinstance(expr, tuple) and any(contains(part, target) for part in expr)


def contains_pred(expr, pred):
    if pred(expr):
        return True
    return isinstance(expr, tuple) and any(contains_pred(part, pred) for part in expr)


def has_ref(expr, name):
    return contains_pred(
        expr, lambda e: isinstance(e, tuple) and len(e) >= 2 and e[0] == S("Ref") and e[1] == S(name)
    )


def has_indg_child(expr, depth_expr, subject_pred=None):
    def match(e):
        if not (isinstance(e, tuple) and len(e) == 7 and e[:2] == (S("IndG"), S("HTree"))
                and e[5] == (S("Indices"), depth_expr)):
            return False
        return True if subject_pred is None else subject_pred(e[6])
    return contains_pred(expr, match)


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


def eval_nat(expr, env):
    if expr == S("zero"):
        return 0
    if isinstance(expr, S) and expr.text in env:
        return env[expr.text]
    if isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("succ"):
        return 1 + eval_nat(expr[1], env)
    raise AssertionError(f"unexpected Nat AST: {expr!r}")


def eval_htree(expr, f_fn, g_fn, env=None, expected_depth=2):
    """Independent reference evaluator for depth-indexed HTree Nat subjects."""
    env = {} if env is None else env
    check(isinstance(expr, tuple) and expr and isinstance(expr[0], S), f"bad HTree term: {expr!r}")
    tag = expr[0].text
    if tag == "leaf":
        check(expected_depth == 0 and len(expr) == 3 and expr[1] == S("Nat"), f"bad leaf: {expr!r}")
        return eval_nat(expr[2], env)
    if tag == "tag":
        check(expected_depth == 0 and len(expr) == 3 and expr[1] == S("Nat"), f"bad tag: {expr!r}")
        return g_fn(eval_nat(expr[2], env))
    if tag == "wrap":
        check(expected_depth >= 1 and len(expr) == 4 and expr[1] == S("Nat"), f"bad wrap: {expr!r}")
        check(eval_nat(expr[2], env) == expected_depth - 1, f"wrap index mismatch: {expr!r}")
        return 1 + eval_htree(expr[3], f_fn, g_fn, env, expected_depth - 1)
    if tag == "fan":
        check(expected_depth >= 1 and len(expr) == 5 and expr[1] == S("Nat"), f"bad fan: {expr!r}")
        check(eval_nat(expr[2], env) == expected_depth - 1, f"fan index mismatch: {expr!r}")
        probe = eval_nat(expr[3], env)
        fn_child = expr[4]
        check(isinstance(fn_child, tuple) and len(fn_child) == 4 and fn_child[0] == S("fn")
              and isinstance(fn_child[1], S) and fn_child[1].text not in {"zero", "succ", "Nat"}
              and fn_child[2] == S("Nat"), f"bad fan child: {fn_child!r}")
        child_env = dict(env)
        child_env[fn_child[1].text] = probe
        return f_fn(eval_htree(fn_child[3], f_fn, g_fn, child_env, expected_depth - 1))
    raise AssertionError(f"unknown HTree constructor {tag!r}")


def app_head(expr):
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 3 and cur[0] == S("App"):
        cur = cur[1]
    return cur


def extract_subjects():
    """Verify header hygiene (no mutation/stdlib shadowing) and extract bound subject ASTs."""
    header_forms = parse_sexprs(example_parts()[0], source=f"{EXAMPLE}:header")
    for sym in walk_symbols(tuple(header_forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in header")
    binds = {}
    for i, tok in enumerate(header_forms):
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            if isinstance(head, S):
                check(not head.text.startswith(PROTECTED_PREFIXES), f"header shadows stdlib {head.text!r}")
        if tok == S("!") and i + 1 < len(header_forms):
            form = header_forms[i + 1]
            if isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]
    req = {"&before", "&after", "&head", "&subject", "&sibling", "&child-fan", "&child-tag", "&incompatible"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")
    head_q = binds["&head"]
    check(isinstance(head_q, tuple) and len(head_q) == 2 and head_q[0] == S("quote")
          and isinstance(head_q[1], tuple) and len(head_q[1]) == 6
          and head_q[1][:2] == (S("IndG"), S("HTree"))
          and isinstance(head_q[1][5], tuple) and head_q[1][5][0] == S("Indices"),
          f"&head must be a 6-element quoted IndG HTree including Indices (no subject): {head_q!r}")
    out = {}
    for name in ("&subject", "&sibling", "&child-fan", "&child-tag"):
        q = binds[name]
        check(isinstance(q, tuple) and len(q) == 2 and q[0] == S("quote"), f"{name} must be quoted")
        out[name[1:]] = q[1]
    return out


def verify_example(binary, subjects):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and rows[0][0] == S("ChangingFold") and len(rows[0]) == 4,
          f"unexpected summary output: {rows!r}")
    _, plans, checks, subj_next = rows[0]

    check(plans == (
        S("PreparedPlans"),
        (S("DiffSigs"), S("True")),
        (S("SameHead"), S("True")),
        (S("SameType"), S("True")),
        (S("SameArms"), S("True")),
        (S("IncompatiblePrepare"), S("OperationRefused")),
        (S("IncompatibleNative"), (S("Rejected"), S("not-function"))),
    ), f"unexpected PreparedPlans: {plans!r}")

    f_before, g_before = (lambda n: n + 1), (lambda n: n)
    f_after, g_after = (lambda n: n + 2), (lambda n: n + 3)

    # Self-control on Python depth-indexed oracle.
    depth1_tree, = parse_sexprs("(wrap Nat zero (leaf Nat zero))")
    rejected_py = False
    try:
        eval_htree(depth1_tree, f_before, g_before, expected_depth=2)
    except AssertionError:
        rejected_py = True
    check(rejected_py, "independent oracle failed to reject depth-1 subject at depth 2")
    check(eval_htree(depth1_tree, f_before, g_before, expected_depth=1) == 1, "depth-1 oracle mismatch")

    check(checks[0] == S("SubjectChecks") and len(checks) == 5, f"unexpected SubjectChecks: {checks!r}")
    seen = {}
    for entry in checks[1:]:
        check(isinstance(entry, tuple) and len(entry) == 7 and entry[0] == S("Case"), f"bad Case row: {entry!r}")
        label = entry[1].text
        fields = {kv[0].text: kv[1] for kv in entry[2:]}
        check(fields["SameNext"] == S("True"), f"{label}: expected identical one-step next expression")
        bn = peano_to_int(fields["BeforeNative"])
        bp = peano_to_int(fields["BeforePrepared"])
        an = peano_to_int(fields["AfterNative"])
        ap = peano_to_int(fields["AfterPrepared"])
        exp_b = eval_htree(subjects[label], f_before, g_before)
        exp_a = eval_htree(subjects[label], f_after, g_after)
        check((bn, bp) == (exp_b, exp_b), f"{label} before mismatch: got={(bn, bp)} exp={exp_b}")
        check((an, ap) == (exp_a, exp_a), f"{label} after mismatch: got={(an, ap)} exp={exp_a}")
        seen[label] = (bn, an)

    check(seen == {"subject": (3, 4), "sibling": (3, 3), "child-fan": (3, 4), "child-tag": (3, 6)},
          f"unexpected value transitions: {seen!r}")

    check(subj_next[0] == S("SubjectNext") and len(subj_next) == 2, f"bad SubjectNext: {subj_next!r}")
    out_expr = subj_next[1]
    check(has_ref(app_head(out_expr), "f"), f"&subject outer method step must retain (Ref f ...): {out_expr!r}")
    check(has_indg_child(out_expr, (S("succ"), S("zero"))),
          f"&subject next expression must retain unreduced depth-1 IndG HTree child: {out_expr!r}")
    return out_expr


def verify_executable_oracle(binary, subjects, expected_subj_out):
    """Independently drive exposed bindings via probe-local helpers (never calling example helpers)."""
    fresh_src = "(fan Nat (succ zero) (succ (succ zero)) (fn k Nat (wrap Nat zero (tag Nat k))))"
    fresh_ast, = parse_sexprs(fresh_src)
    probe = example_parts()[0] + f"""
(= (_oracle-apply $h $s)
   (let (IndG $fam $ps $m $cs $is) $h (quote (IndG $fam $ps $m $cs $is $s))))

(= (_oracle-norm $rev $t)
   (let (Judged $_k $_g $r) (App $rev (quote (type:normal $t)))
     (case $r (((Normal Nat $v) $v) ((Rejected $why $_q) (Rejected $why)) ($o $o)))))

(= (_oracle-sig $f-decl $g-decl)
   (module:install (quote (Source
     (Record (: HTree (Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
       (Constructors
         (leaf (Pi A (Sort 0) (Pi val A (HTree A zero))))
         (tag  (Pi A (Sort 0) (Pi val A (HTree A zero))))
         (wrap (Pi A (Sort 0) (Pi d Nat (Pi child (HTree A d) (HTree A (succ d))))))
         (fan  (Pi A (Sort 0) (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (HTree A d)) (HTree A (succ d)))))))))))
     (Record $f-decl)
     (Record $g-decl)))))

!(let* (($rb (math:reviewer &before))
        ($ra (math:reviewer &after))
        ($ri (math:reviewer &incompatible))
        ((Judged $_ib1 $_ib2 $ind-b) (App $rb (quote (type:induction HTree))))
        ((Judged $_ia1 $_ia2 $ind-a) (App $ra (quote (type:induction HTree))))
        ((Judged $_ii1 $_ii2 $ind-i) (App $ri (quote (type:induction HTree))))
        ((Prepared (Dispatch $sb $hb $tb $ab) $pb) (interface:prepare-layer &before &head 0))
        ((Prepared (Dispatch $sa $ha $ta $aa) $pa) (interface:prepare-layer &after &head 0))
        ($inc-prep (interface:prepare-layer &incompatible &head 0))
        ($inc-prep-tag (case $inc-prep
          (((OperationRefused (Judged $_k $_g (Rejected $why $_q))) (OperationRefused $why))
           ($o $o))))
        ($inc-native (_oracle-norm $ri (_oracle-apply &head &subject)))
        ((Judged $_if1 $_if2 $inc-f-ty) (App $ri (quote (type:infer (Ref f)))))
        ((Judged $_ig1 $_ig2 $inc-g-ty) (App $ri (quote (type:infer (Ref g)))))
        ($fresh (quote {fresh_src}))
        ($subjs (cons-atom &subject (cons-atom &sibling
                  (cons-atom &child-fan (cons-atom &child-tag (cons-atom $fresh ()))))))
        ((Step $kb-s $in-s $_Ts $outb-s) (App $pb &subject))
        ((Step $ka-s $_in2 $_Ts2 $outa-s) (App $pa &subject))
        ((Step $_kb-cf $_icf $_Tcf $outb-cf) (App $pb &child-fan))
        ((Step $_ka-cf $_icf2 $_Tcf2 $outa-cf) (App $pa &child-fan))
        ((Step $_kb-ct $_ict $_Tct $outb-ct) (App $pb &child-tag))
        ((Step $_ka-ct $_ict2 $_Tct2 $outa-ct) (App $pa &child-tag))
        ((Step $_kb-sb $_isb $_Tsb $outb-sb) (App $pb &sibling))
        ((Step $_ka-sb $_isb2 $_Tsb2 $outa-sb) (App $pa &sibling))
        ((Step $_kb-fr $_ifr $_Tfr $outb-fr) (App $pb $fresh))
        ((Step $_ka-fr $_ifr2 $_Tfr2 $outa-fr) (App $pa $fresh))
        ($lay (interface:layer &before $in-s 2000000))
        ((Layer $lstamp $lsrc $ltype $lrhs $lproof) $lay)
        ($bad-lay (quote (Layer $lstamp $lsrc $ltype (succ (succ (succ zero))) $lproof)))
        ($replay-ok (== $lay (interface:replay-layer &before $in-s $lay 2000000)))
        ($replay-bad (interface:replay-layer &before $in-s $bad-lay 2000000))
        ($replay-cross (interface:replay-layer &after $in-s $lay 2000000))
        ($f-only (_oracle-sig
          (quote (: f (Definition (Pi n Nat Nat) (fn n (succ (succ n))))))
          (quote (: g (Definition (Pi n Nat Nat) (fn n n))))))
        ($g-only (_oracle-sig
          (quote (: f (Definition (Pi n Nat Nat) (fn n (succ n)))))
          (quote (: g (Definition (Pi n Nat Nat) (fn n (succ (succ (succ n)))))))))
        ($bad-g (_oracle-sig
          (quote (: f (Definition (Pi n Nat Nat) (fn n (succ n)))))
          (quote (: g (Definition Bool True)))))
        ($rf (math:reviewer $f-only))
        ($rg (math:reviewer $g-only))
        ((Prepared $_pf $pf) (interface:prepare-layer $f-only &head 0))
        ((Prepared $_pg $pg) (interface:prepare-layer $g-only &head 0))
        ($wrong1 (quote (wrap Nat zero (leaf Nat zero))))
        ((Judged $_w1 $_w2 $wrong1-ok) (App $rb (quote (type:check $wrong1 (HTree Nat (succ zero))))))
        ($wrong1-at2 (car-atom (App $pb $wrong1)))
        ($with-opq (module:install (quote (Source
          (Record (: HTree (Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
            (Constructors
              (leaf (Pi A (Sort 0) (Pi val A (HTree A zero))))
              (tag  (Pi A (Sort 0) (Pi val A (HTree A zero))))
              (wrap (Pi A (Sort 0) (Pi d Nat (Pi child (HTree A d) (HTree A (succ d))))))
              (fan  (Pi A (Sort 0) (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (HTree A d)) (HTree A (succ d)))))))))))
          (Record (: f (Definition (Pi n Nat Nat) (fn n (succ n)))))
          (Record (: g (Definition (Pi n Nat Nat) (fn n n))))
          (Record (: opq (Opaque (HTree Nat (succ zero)) (wrap Nat zero (leaf Nat zero)))))))))
        ((Prepared $_po $po) (interface:prepare-layer $with-opq &head 0))
        ((Step $_ko $_io $_To $out-opq) (App $po (quote (wrap Nat (succ zero) (Ref opq)))))
        ((Judged $_on1 $_on2 (Normal Nat $norm-opq)) (math:review $with-opq (quote (type:normal $out-opq)))))
   (Oracle
     (SameIndAll3 (and (== $ind-b $ind-a) (== $ind-b $ind-i)))
     (IndDesc $ind-b)
     (PlanAgreement (and (not (== $sb $sa)) (and (== $hb $ha) (and (== $tb $ta) (== $ab $aa)))))
     (StepSigDiff (not (== $kb-s $ka-s)))
     (StepMatchesPlan (and (== $kb-s $sb) (== $ka-s $sa)))
     (AllSameNext (and (== $outb-s $outa-s)
                       (and (== $outb-sb $outa-sb)
                            (and (== $outb-cf $outa-cf)
                                 (and (== $outb-ct $outa-ct) (== $outb-fr $outa-fr))))))
     (BeforeNative (map-atom $subjs $s (_oracle-norm $rb (_oracle-apply &head $s))))
     (BeforePrepared (map-atom $subjs $s (let (Step $_k $_i $_T $o) (App $pb $s) (_oracle-norm $rb $o))))
     (AfterNative (map-atom $subjs $s (_oracle-norm $ra (_oracle-apply &head $s))))
     (AfterPrepared (map-atom $subjs $s (let (Step $_k $_i $_T $o) (App $pa $s) (_oracle-norm $ra $o))))
     (IncPrepare $inc-prep-tag)
     (IncNative $inc-native)
     (IncFTy $inc-f-ty)
     (IncGTy $inc-g-ty)
     (SubjOut $outb-s)
     (ChildFanOut $outb-cf)
     (ChildTagOut $outb-ct)
     (LayerMatchesPrepared (== $outb-s $lrhs))
     (ReplayLayerOk $replay-ok)
     (ReplayLayerBad $replay-bad)
     (ReplayLayerCross $replay-cross)
     (FOnlyNative (map-atom $subjs $s (_oracle-norm $rf (_oracle-apply &head $s))))
     (FOnlyPrepared (map-atom $subjs $s (let (Step $_k $_i $_T $o) (App $pf $s) (_oracle-norm $rf $o))))
     (GOnlyNative (map-atom $subjs $s (_oracle-norm $rg (_oracle-apply &head $s))))
     (GOnlyPrepared (map-atom $subjs $s (let (Step $_k $_i $_T $o) (App $pg $s) (_oracle-norm $rg $o))))
     (BadGPrepare (car-atom (interface:prepare-layer $bad-g &head 0)))
     (Wrong1Checked $wrong1-ok)
     (Wrong1Refused $wrong1-at2)
     (OpaqueNorm $norm-opq)))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1] for kv in rows[0][1:]}

    # 1. Identical higher-order indexed HTree across &before, &after, &incompatible.
    check(data["SameIndAll3"] == S("True"), "HTree induction descriptor must be identical across all 3 signatures")
    check(contains_pred(
        data["IndDesc"],
        lambda e: isinstance(e, tuple) and len(e) == 3 and e[0] == S("fan")
        and e[2] == (S("Fields"), S("Data"), S("Data"), (S("Each"), S("Child"))),
    ), f"HTree fan constructor must have higher-order (Each Child) field: {data['IndDesc']!r}")

    # 2. Prepared plan agreement & Step properties across &before and &after.
    check(data["PlanAgreement"] == S("True"), "Dispatch plans must have distinct sigs and identical head/type/arms")
    check(data["StepSigDiff"] == S("True"), "Step signatures must differ between &before and &after")
    check(data["StepMatchesPlan"] == S("True"), "Step stamps must match their Dispatch signature")
    check(data["AllSameNext"] == S("True"), "all 5 subjects must share exact one-step next expr across revisions")
    check(data["SubjOut"] == expected_subj_out, "direct prepare-layer output must match summary SubjectNext")

    # 3. Direct executable evaluation of &before, &after, f-only, and g-only (including fresh unseen subject).
    all_trees = [subjects["subject"], subjects["sibling"], subjects["child-fan"], subjects["child-tag"], fresh_ast]
    exp_before = [eval_htree(t, lambda n: n + 1, lambda n: n) for t in all_trees]
    exp_after = [eval_htree(t, lambda n: n + 2, lambda n: n + 3) for t in all_trees]
    exp_f_only = [eval_htree(t, lambda n: n + 2, lambda n: n) for t in all_trees]
    exp_g_only = [eval_htree(t, lambda n: n + 1, lambda n: n + 3) for t in all_trees]
    check((exp_before, exp_after, exp_f_only, exp_g_only) == (
        [3, 3, 3, 3, 4], [4, 3, 4, 6, 8], [4, 3, 4, 3, 5], [3, 3, 3, 6, 7],
    ), f"oracle sanity failed: {(exp_before, exp_after, exp_f_only, exp_g_only)}")
    for key, exp in (
        ("BeforeNative", exp_before), ("BeforePrepared", exp_before),
        ("AfterNative", exp_after), ("AfterPrepared", exp_after),
        ("FOnlyNative", exp_f_only), ("FOnlyPrepared", exp_f_only),
        ("GOnlyNative", exp_g_only), ("GOnlyPrepared", exp_g_only),
    ):
        got = [peano_to_int(v) for v in data[key]]
        check(got == exp, f"{key} mismatch: got={got} exp={exp}")

    # 4. Direct verification of &incompatible (f : Bool, g : Pi Nat Nat, refused by both prepare-layer & native).
    check(data["IncPrepare"] == (S("OperationRefused"), S("not-function")),
          f"&incompatible prepare-layer mismatch: {data['IncPrepare']!r}")
    check(data["IncNative"] == (S("Rejected"), S("not-function")),
          f"&incompatible native mismatch: {data['IncNative']!r}")
    check(data["IncFTy"] == (S("Typed"), S("Bool")), f"&incompatible f must have type Bool: {data['IncFTy']!r}")
    check(data["IncGTy"] == (S("Typed"), (S("Pi"), S("Nat"), S("Nat"))),
          f"&incompatible g must retain type Pi Nat Nat: {data['IncGTy']!r}")

    # 5. Child-only separation: wrap's outer method has no Ref; recursive depth-1 IndG carries the inner child.
    one = (S("succ"), S("zero"))
    check(not contains(app_head(data["ChildFanOut"]), S("Ref")), f"ChildFanOut outer method mentions Ref: {data['ChildFanOut']!r}")
    check(has_indg_child(data["ChildFanOut"], one, lambda s: isinstance(s, tuple) and s and s[0] == S("fan")),
          f"ChildFanOut must recurse on depth-1 fan child: {data['ChildFanOut']!r}")
    check(not contains(app_head(data["ChildTagOut"]), S("Ref")), f"ChildTagOut outer method mentions Ref: {data['ChildTagOut']!r}")
    check(has_indg_child(data["ChildTagOut"], one, lambda s: isinstance(s, tuple) and s and s[0] == S("wrap") and contains(s, S("tag"))),
          f"ChildTagOut must recurse on depth-1 wrap(tag) child: {data['ChildTagOut']!r}")

    # 6. Full Transform interface:layer + replay-layer exact agreement, forged-article & cross-signature rejection.
    check(data["LayerMatchesPrepared"] == S("True"), "interface:layer RHS must match prepared Step output")
    check(data["ReplayLayerOk"] == S("True"), "interface:replay-layer must accept genuine Layer")
    check(data["ReplayLayerBad"] == (S("Rejected"), S("article")),
          f"forged Layer must be rejected with (Rejected article), got {data['ReplayLayerBad']!r}")
    check(data["ReplayLayerCross"] == S("ChangedSignature"),
          f"cross-signature replay-layer must return ChangedSignature, got {data['ReplayLayerCross']!r}")

    # 7. Additional negative & neutral controls.
    check(data["BadGPrepare"] == S("OperationRefused"), f"g:Bool must fail prepare-layer: {data['BadGPrepare']!r}")
    check(data["Wrong1Checked"] == (S("Checked"), (S("HTree"), S("Nat"), (S("succ"), S("zero")))),
          f"depth-1 wrap must check at HTree Nat 1: {data['Wrong1Checked']!r}")
    check(data["Wrong1Refused"] == S("SourceRefused"), f"depth-1 wrap must fail at depth-2 runner: {data['Wrong1Refused']!r}")
    opq_norm = data["OpaqueNorm"]
    check(isinstance(opq_norm, tuple) and len(opq_norm) == 2 and opq_norm[0] == S("succ")
          and isinstance(opq_norm[1], tuple) and opq_norm[1][:2] == (S("IndG"), S("HTree"))
          and opq_norm[1][6] == (S("Ref"), S("opq")),
          f"expected (succ (IndG HTree ... (Ref opq))), got {opq_norm!r}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== CHANGING-FOLD EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  changing_fold.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    subjects = extract_subjects()
    subj_out = verify_example(binary, subjects)
    verify_executable_oracle(binary, subjects, subj_out)
    print("PASS: changing_fold example, independent Python oracle, prepare-layer/layer agreement & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
