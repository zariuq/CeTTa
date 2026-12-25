#!/usr/bin/env python3
"""Exercise persistent Transform HOL proof handles through the public CeTTa library."""
import argparse
import os
from pathlib import Path
import re
import shutil
import sys

from test_host import Checks, truth_spelled

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support"))
from engine_features import languages


def let(bindings, body):
    return "let* (" + " ".join(f"(${name} ({operation}))" for name, operation in bindings) + ") " + body


def run_graph(checks, language):
    base = [
        ("s","hol:tcalc"), ("d","hol:view $s dag"),
        ("l","hol:view $d flat"), ("f","hol:view $l frames"),
        ("b",'hol:graph-type $s "bool" ()'), ("p",'hol:graph-var $l "p" $b'),
        ("q",'hol:graph-var $f "q" $b'), ("a",'hol:graph-tyvar $s "A"'),
        ("x",'hol:graph-var $s "x" $a'), ("y",'hol:graph-var $d "y" $a'),
    ]
    proof = [
        ("hp","hol:infer $d ASSUME ($p)"),
        ("rp","hol:infer $l REFL ($p)"),
        ("mp","hol:infer $f EQ_MP ($rp $hp)"),
        ("tr","hol:infer $d TRANS ($rp $rp)"),
        ("rx","hol:infer $f REFL ($x)"),
        ("abs","hol:infer $l ABS ($x $rx)"),
        ("lam","hol:graph-lam $s $x $x"), ("red","hol:graph-app $s $lam $x"),
        ("beta","hol:infer $f BETA ($red)"),
        ("bb",'hol:graph-type $s "fun" ($b $b)'), ("fn",'hol:graph-var $s "fn" $bb'),
        ("rf","hol:infer $d REFL ($fn)"), ("mk","hol:infer $l MK_COMB ($rf $rp)"),
        ("ded","hol:infer $f DEDUCT ($hp $mp)"),
        ("inst","hol:infer $d INST ($hp $q $p)"),
        ("ity","hol:infer $l INST_TYPE ($rx $b $a)"),
    ]
    values = base + proof
    def equal(bindings, body, expected="true"):
        checks.equals(language, let(bindings,body), expected)

    equal(values, "(hol:graph-same (hol:graph-concl $mp) $p)")
    equal(values, "(hol:graph-same (hol:graph-concl $inst) $q)")
    equal(values, "(axiom-support (hol:support $tr))", "(axiom-support ())")
    grants = [("s",'hol:tcalc open'),("b",'hol:graph-type $s "bool" ()'),("p",'hol:graph-var $s "p" $b'),
              ("a",'hol:graph-axiom $s "one" $p'),("bth",'hol:graph-axiom $s "two" $p'),
              ("frame","hol:view $s frames"),("u","hol:infer $frame DEDUCT ($a $bth)")]
    equal(grants, "(let ($ia) (hol:support $a) (let ($ib) (hol:support $bth) "
                  "(case (hol:support $u) ((($first $second) "
                  "(if (== $ia $ib) False (if (== $first $ia) (== $second $ib) False)))))))")
    equal(values, "(case (hol:graph-hyps $inst) ((($h) (hol:graph-same $h $q))))")
    equal(values, "(case (hol:graph-ports $tr) (((TRANS $u $v) (if (hol:graph-same $u $rp) (hol:graph-same $v $rp) False))))")
    equal(values, "(case (hol:graph-ports $ity) (((INST_TYPE $prior $new $old) "
                  "(if (hol:graph-same $prior $rx) (if (hol:graph-same $new $b) (hol:graph-same $old $a) False) False))))")
    equal(values, "(case (hol:graph-dest-eq (hol:graph-concl $beta)) ((($lhs $rhs) "
                  "(if (hol:graph-same $lhs $red) (hol:graph-same $rhs $x) False))))")
    equal(values, "(case (hol:graph-dest-app $red) ((($operator $arg) "
                  "(if (hol:graph-same $operator $lam) (hol:graph-same $arg $x) False))))")
    equal(values, "(case (hol:graph-dest-lam $lam) ((($v $body) "
                  "(if (hol:graph-same $v $x) (hol:graph-same $body $x) False))))")
    equal(values, "(hol:graph-same (hol:graph-type-of $red) $a)")
    equal(values, "(hol:graph-aconv $s $lam (hol:graph-lam $f $y $y))")
    stats = checks.query(language, let(values,"(hol:graph-stats $s)"))
    match = re.fullmatch(r"\((\d+) (\d+) (\d+)\)",stats)
    checks.check(match and int(match[1]) == 12 and int(match[2]) >= 12 and int(match[3]) >= 10,
                 "theorems issued, steps and exposed syntax", stats)
    if os.environ.get("TCALC_HOL_TRANSPORT") != "worker":
        # A refused inference is a step that issues nothing.
        attempted = checks.query(language, let(values + [("no", "hol:infer $f ASSUME ($x)")], "(hol:graph-stats $s)"))
        issued, steps, syntax = map(int, match.groups())
        checks.check(steps == issued and attempted == f"({issued} {steps + 1} {syntax})",
                     "a refused inference counts as a step", attempted)
    for tail, operation in [
        ([], "hol:infer $f ASSUME ($x)"),
        ([], "hol:infer $d REFL ($a)"),
        ([], "hol:infer $l REFL (1)"),
        ([("u","hol:tcalc"), ("ub",'hol:graph-type $u "bool" ()'),
          ("up",'hol:graph-var $u "p" $ub')], "hol:infer $d REFL ($up)"),
        ([("ru","hol:infer $d REFL ($q)")], "hol:infer $f TRANS ($rp $ru)"),
        ([("nonredex","hol:graph-app $s $lam $y")], "hol:infer $f BETA ($nonredex)"),
        ([("openrhs","hol:graph-eq $s $p $q")], "hol:graph-define $s $openrhs"),
        ([], 'hol:graph-typedef $d "not_a_type" "bad_abs" "bad_rep" $hp'),
        ([], "hol:graph-dest-app $p"),
    ]:
        answer = checks.query(language,let(values + tail, "(" + operation + ")"))
        checks.check(answer.startswith("(hol:refused "), "invalid proof handle/operation refused",answer)
    # A rejected framed primitive cannot poison the next independent frame.
    equal(values+[("no","hol:infer $f ASSUME ($x)"),("yes","hol:infer $f ASSUME ($q)")],
          "(hol:graph-same (hol:graph-concl $yes) $q)")
    equal(base+[("u","hol:tcalc"),("ub",'hol:graph-type $u "bool" ()')],
          "(hol:graph-same $b $ub)","false")
    declarations = base + [
        ("typeok",'hol:graph-new-type $s "fresh_ty" 0'),
        ("fresh",'hol:graph-type $s "fresh_ty" ()'),
        ("constok",'hol:graph-new-const $d "closed_c" $b'),
        ("c",'hol:graph-const $l "closed_c" $b'),
        ("witness","hol:infer $f REFL ($c)"),
        ("v",'hol:graph-var $s "defined_c" $b'),
        ("equ","hol:graph-eq $s $v $c"),
        ("def","hol:graph-define $s $equ"),
        ("td",'hol:graph-typedef $d "subset" "abs_fn" "rep_fn" $witness'),
    ]
    equal(declarations,'(hol:graph-type-arity $s "fresh_ty")',"0")
    equal(declarations,'(hol:graph-same (hol:graph-const-type $s "defined_c") $b)')
    equal(declarations,'(case (hol:graph-ports $def) (((DEFINE $input) (hol:graph-same $input $equ))))')
    equal(declarations,'(case $td ((($ta $trp) (case (hol:graph-ports $trp) '
                       '(((TYPEDEF_REP $cause) (hol:graph-same $cause $witness)))))))')
    # "fun" is HOL's built-in arrow. A user type literally named "->" has its own identity.
    other_arrow = declarations + [("arrowDefs",'hol:graph-typedef $l "->" "abs_arrow" "rep_arrow" $witness')]
    equal(other_arrow, '(hol:graph-type-arity $s "->")', "0")
    equal(other_arrow, '(hol:graph-type-arity $s "fun")', "2")
    answer = checks.query(language,let(declarations,'(hol:graph-typedef $l "fun" "abs_arrow" "rep_arrow" $witness)'))
    checks.check(answer.startswith("(hol:refused "), "reserved HOL arrow name refused",answer)
    answer = checks.query(language,let(declarations,'(hol:graph-new-type $s "fresh_ty" 0)'))
    checks.check(answer.startswith("(hol:refused "), "duplicate type refused",answer)
    answer = checks.query(language,let(base,'(hol:graph-axiom $s "arbitrary" $p)'))
    checks.check(answer.startswith("(hol:refused "), "sealed axiom refused",answer)
    allow = [("s","hol:tcalc open"),("b",'hol:graph-type $s "bool" ()'),
             ("p",'hol:graph-var $s "p" $b'),("theorem",'hol:graph-axiom $s "arbitrary" $p')]
    equal(allow,"(case (hol:graph-ports $theorem) (((AXIOM $arg) (hol:graph-same $arg $p))))")
    diamond = [("s","hol:tcalc"),("d","hol:view $s dag"),("l","hol:view $s flat"),
               ("f","hol:view $s frames"),("b",'hol:graph-type $s "bool" ()'),
               ("p",'hol:graph-var $s "p" $b'),("t0","hol:infer $d REFL ($p)")]
    for i in range(1,49):
        mode = ("l","f","d")[(i-1)%3]
        diamond.append((f"t{i}",f"hol:infer ${mode} TRANS ($t{i-1} $t{i-1})"))
    equal(diamond,"(case (hol:graph-ports $t48) (((TRANS $a $b1) "
          "(if (hol:graph-same $a $t47) (hol:graph-same $b1 $t47) False))))")
    equal(diamond,"(hol:graph-same $t0 $t48)","false")
    diamond_stats = checks.query(language,let(diamond,"(hol:graph-stats $s)"))
    match = re.fullmatch(r"\((\d+) (\d+) (\d+)\)",diamond_stats)
    checks.check(match and int(match[1]) == 49 and int(match[2]) >= 49 and int(match[3]) == 2,
                 "forty-eight repeated-parent firings retain two exposed syntax nodes",diamond_stats)
    kept = base+[("r","hol:infer $d REFL ($p)"),("top","hol:infer $l TRANS ($r $r)"),
                 ("swept","hol:collect $s")]
    equal(kept, "(case $swept ((($dead $ports $stmts $lists $words $bytes) "
                "(case (hol:graph-ports $top) (((TRANS $lft $rgt) "
                "(if (hol:graph-same $lft $r) (hol:graph-same $rgt $r) False)))))))")
    if os.environ.get("TCALC_HOL_TRANSPORT") != "worker":
        # A non-boolean term, a wrong proposition, and inequalities of different
        # types all reach the Transform matcher on genuine, session-owned operands.
        steps=base + [
            ("id1", "hol:graph-lam $s $x $x"), ("id2", "hol:graph-lam $s $y $y"),
            ("e1","hol:graph-eq $s $id1 $id1"), ("e2","hol:graph-eq $s $id2 $id2"),
            ("h2","hol:infer $l ASSUME ($e2)"), ("hq","hol:infer $f ASSUME ($q)"),
            ("nb","hol:infer $f ASSUME ($id1)"),
            ("req","hol:infer $d REFL ($e1)"), ("yes","hol:infer $f EQ_MP ($req $h2)"),
            ("no","hol:infer $l EQ_MP ($req $hq)"),
            ("t1","hol:infer $l REFL ($id1)"), ("t2","hol:infer $d REFL ($id2)"),
            ("tq","hol:infer $d REFL ($q)"), ("wrong","hol:infer $d TRANS ($t1 $tq)"),
            ("ft","hol:graph-type-of $id1"), ("other","hol:graph-var $s another $ft"),
            ("ro","hol:infer $d REFL ($other)"), ("mismatch","hol:infer $l TRANS ($t1 $ro)"),
            ("bt","hol:graph-type $s fun ($b $b)"), ("bt2","hol:graph-type $s fun ($b $bt)"),
            ("decl","hol:graph-new-const $s same_type_as_equality $bt2"),
            ("op","hol:graph-const $s same_type_as_equality $bt2"),
            ("ap","hol:graph-app $s $op $q"), ("fake","hol:graph-app $s $ap $q"),
            ("evidence","hol:infer $d ASSUME ($fake)"),
            ("impostor","hol:infer $l EQ_MP ($evidence $hq)"),
            ("good","hol:infer $f TRANS ($t1 $t2)"),
        ]
        equal(steps,
              "(physical (hol:graph-physical-stats $s) (hol:graph-same (hol:graph-concl $yes) $e1) "
              "(case (hol:graph-dest-eq (hol:graph-concl $good)) ((($lh $rh) "
              "(if (hol:graph-same $lh $id1) (hol:graph-same $rh $id2) False)))) $nb $no $wrong $mismatch $impostor)",
              '(physical ((ASSUME 3 1) (EQ_MP 1 2) (TRANS 1 2)) true true '
              '(hol:refused "Transform refused this HOL operation") '
              '(hol:refused "Transform refused this HOL operation") '
              '(hol:refused "Transform refused this HOL operation") '
              '(hol:refused "Transform refused this HOL operation") '
              '(hol:refused "Transform refused this HOL operation"))')
        union=[
            ("s","hol:tcalc open"),("g","hol:view $s dag"),("f","hol:view $s frames"),
            ("l","hol:view $s flat"),("b","hol:graph-type $s bool ()"),
            ("p","hol:graph-var $s p $b"),("q","hol:graph-var $s q $b"),("r","hol:graph-var $s r $b"),
            ("a1","hol:graph-axiom $s one $p"),("a2","hol:graph-axiom $s two $r"),
            ("hp","hol:infer $g ASSUME ($p)"),("hq","hol:infer $g ASSUME ($q)"),
            ("hr","hol:infer $g ASSUME ($r)"),
            ("eq1","hol:infer $g DEDUCT ($a1 $hq)"),("eq2","hol:infer $f DEDUCT ($a2 $hp)"),
            ("prop","hol:infer $f EQ_MP ($eq2 $hr)"),("u","hol:infer $l EQ_MP ($eq1 $prop)"),
            ("back","hol:infer $l DEDUCT ($hq $a1)"),("t","hol:infer $g TRANS ($eq1 $back)"),
        ]
        equal(union,
              "(case (hol:graph-hyps $u) ((($i $j $k) "
              "(let ($one) (hol:support $a1) (let ($two) (hol:support $a2) "
              "(let ($first $second) (hol:support $u) (let ($only) (hol:support $t) "
              "(let ($h) (hol:graph-hyps $t) (unions (hol:graph-same $i $p) (hol:graph-same $j $q) "
              "(hol:graph-same $k $r) (== $first $one) (== $second $two) (== $only $one) "
              "(hol:graph-same $h $q))))))))))",
              "(unions true true true true true true true)")
    return stats, diamond_stats


def observed_history(checks, language):
    bindings=[
        ("s","hol:tcalc open"),("d","hol:view $s dag"),("f","hol:view $s frames"),
        ("l","hol:view $s flat"),("b",'hol:graph-type $s "bool" ()'),
        ("x",'hol:graph-var $s "x x" $b'),("y",'hol:graph-var $s "y" $b'),
        ("z",'hol:graph-var $s "z" $b'),("id1","hol:graph-lam $s $x $x"),
        ("id2","hol:graph-lam $s $y $y"),("red","hol:graph-app $s $id1 $x"),
        ("bad","hol:graph-app $s $id1 $z"),("beta","hol:infer $l BETA ($red)"),
        ("refusal","hol:infer $f BETA ($bad)"),("p","hol:infer $d ASSUME ($x)"),
        ("a",'hol:graph-axiom $s "grant 1" $x'),("bth",'hol:graph-axiom $s "grant 2" $x'),
        ("u","hol:infer $f DEDUCT ($a $bth)"),("sy","hol:infer $l INST ($p $y $x)"),
        ("rr","hol:infer $d REFL ($z)"),("tr","hol:infer $f TRANS ($rr $rr)"),
        ("decl",'hol:graph-new-type $s "a type" 2'),
    ]
    return checks.query(language,let(bindings,
        '(observed (hol:graph-aconv $s $id1 $id2) (hol:graph-id $beta) $refusal '
        '(hol:graph-type-arity $s "a type") (hol:support $u) '
        '(hol:graph-same (hol:graph-concl $sy) $y) '
        '(case (hol:graph-hyps $sy) ((($h) (hol:graph-id $h)))) '
        '(case (hol:graph-ports $tr) (((TRANS $left $right) (ordered (hol:graph-id $left) (hol:graph-id $right))))) '
        '(hol:graph-id $tr))'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta",required=True,type=Path)
    parser.add_argument("--worker",default=os.environ.get("TCALC_HOL_BIN","hol_tcalc"))
    parser.add_argument("--compare-worker", action="store_true",
                        help="also compare addressed proof observations with the independent Transform process")
    parser.add_argument("--language",choices=["he","petta","prime"],action="append")
    args = parser.parse_args()
    transport=os.environ.get("TCALC_HOL_TRANSPORT", "native")
    worker=shutil.which(args.worker)
    if transport=="worker":
        if not worker:
            parser.error("--worker must name a built hol_tcalc for worker mode")
        os.environ["TCALC_HOL_BIN"]=str(Path(worker).resolve())
    else:
        os.environ["TCALC_HOL_BIN"]=str(args.cetta.resolve().parent / "absent-hol-tcalc-for-test")
    checks = Checks(args.cetta.resolve())
    tested = args.language or languages(args.cetta.resolve())
    for language in tested:
        print(language,run_graph(checks,language),flush=True)
        example = checks.run(["--lang", language, "examples/hol_graph_tactics.metta"])
        checks.check(example.returncode == 0, f"{language} graph tactics example exits", example)
        lines = [truth_spelled(line) for line in example.stdout.splitlines()]
        answers = [
            "(alpha-reflexivity (requested-conclusion true) (hypotheses ()))",
            "(two-step-search (requested-conclusion true) (ordered-parents true) "
            "(selected-hypotheses true) (reverse-answers ()) (false-reflexivity-answers ()))",
        ]
        expected = ["true", *answers] if language == "petta" else ["[()]", *[f"[{a}]" for a in answers]]
        checks.check(lines == expected, f"{language} graph tactics goals, parents and refusals", lines)
        bindings = checks.run(["--lang", language, "examples/hol_binding_places.metta"])
        places = [truth_spelled(line) for line in bindings.stdout.splitlines()]
        answer = ("(places (left true (child (child root fn) arg)) (right true (child root arg)) "
                  "(shadow true (child root body)) (free hol:no-binding) (use (arg body)) "
                  "(owner (child (child root fn) arg)) (protected true) (candidate revisit) bad-port-refused)")
        edit = ("(rewire (changed true) (shared-sibling true) (issued true) unproved-equality-refused "
                "(owner true (child (child root fn) arg)) "
                "sibling-refused old-link-refused shadow-refused type-refused root-refused)")
        expected = ["true", "true", answer, edit] if language == "petta" else ["[()]", "[()]", f"[{answer}]", f"[{edit}]"]
        checks.check(bindings.returncode == 0 and places == expected,
                     f"{language} shared binding occurrences, scope and place lookup", places)
        defined = checks.run(["--lang", language, "examples/hol_defined_type.metta"])
        checks.check(defined.returncode == 0, f"{language} defines an inhabited type", defined)
        result = "(defined-type (arity 0) (hypotheses ()) (axiom-support ()) (both-laws true))"
        expected = ["true", result] if language == "petta" else ["[()]", f"[{result}]"]
        checks.check([truth_spelled(line) for line in defined.stdout.splitlines()] == expected,
                     f"{language} definitions, both new theorem handles and exact support", defined)
    if args.compare_worker:
        if not worker:
            parser.error("--compare-worker requires a built hol_tcalc")
        for language in tested:
            os.environ["TCALC_HOL_TRANSPORT"]="native"
            os.environ["TCALC_HOL_BIN"]=str(args.cetta.resolve().parent / "absent-hol-tcalc-for-test")
            direct=observed_history(checks,language)
            os.environ["TCALC_HOL_TRANSPORT"]="worker"
            os.environ["TCALC_HOL_BIN"]=str(Path(worker).resolve())
            reference=observed_history(checks,language)
            checks.check(direct.startswith("(observed true ") and direct==reference,
                         f"{language} independent projection of the same mixed history", (direct,reference))
    os.environ["TCALC_HOL_TRANSPORT"]="worker"
    os.environ["TCALC_HOL_BIN"]=str(args.cetta.resolve().parent / "absent-hol-tcalc-for-test")
    failed = checks.query("petta","hol:tcalc")
    checks.check(failed.startswith("(hol:error ") and "cannot start" in failed, "missing worker is refused", failed)
    checks.equals("petta",'let $k (hol:kernel) (hol:same-payload (hol:refl $k (v "x" (V "A"))) '
                  '(hol:refl $k (v "x" (V "A"))))',"true")
    print(f"Transform HOL graph gate passed {checks.count} checks")


if __name__ == "__main__":
    main()
