#!/usr/bin/env python3
"""Exercise persistent Transform HOL proof handles through the public CeTTa library."""
import argparse
import os
from pathlib import Path
import re
import shutil

from test_host import Checks, truth_spelled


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
                 "actual proof issuance, Transform rule firings, exposed syntax", stats)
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
    return stats, diamond_stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta",required=True,type=Path)
    parser.add_argument("--worker",default=os.environ.get("TCALC_HOL_BIN","hol_tcalc"))
    parser.add_argument("--language",choices=["he","petta","prime"],action="append")
    args = parser.parse_args()
    worker = shutil.which(args.worker)
    if not worker:
        parser.error("supply the built Transform hol_tcalc executable with --worker or TCALC_HOL_BIN")
    os.environ["TCALC_HOL_BIN"] = str(Path(worker).resolve())
    checks = Checks(args.cetta.resolve())
    for language in args.language or ["petta","he","prime"]:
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
        defined = checks.run(["--lang", language, "examples/hol_defined_type.metta"])
        checks.check(defined.returncode == 0, f"{language} defines an inhabited type", defined)
        result = "(defined-type (arity 0) (hypotheses ()) (axiom-support ()) (both-laws true))"
        expected = ["true", result] if language == "petta" else ["[()]", f"[{result}]"]
        checks.check([truth_spelled(line) for line in defined.stdout.splitlines()] == expected,
                     f"{language} definitions, both new theorem handles and exact support", defined)
    os.environ["TCALC_HOL_BIN"] = str(Path(worker).resolve().with_name("absent-hol-tcalc-for-test"))
    failed = checks.query("petta","hol:tcalc")
    checks.check(failed.startswith("(hol:error ") and "cannot start" in failed, "missing worker is refused", failed)
    checks.equals("petta",'let $k (hol:kernel) (hol:same-payload (hol:refl $k (v "x" (V "A"))) '
                  '(hol:refl $k (v "x" (V "A"))))',"true")
    print(f"Transform HOL graph gate passed {checks.count} checks")


if __name__ == "__main__":
    main()
