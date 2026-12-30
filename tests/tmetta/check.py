#!/usr/bin/env python3
"""End-to-end observations of transform-native MeTTa configurations."""

import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess


def bag(text):
    assert text.startswith("[") and text.endswith("]"), text
    items, start, depth, quoted, escaped = [], 1, 0, False, False
    for index, char in enumerate(text[1:-1], 1):
        if escaped:
            escaped = False
        elif char == "\\" and quoted:
            escaped = True
        elif char == '"':
            quoted = not quoted
        elif not quoted:
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
            elif char == "," and depth == 0:
                items.append(text[start:index].strip())
                start = index + 1
    last = text[start:-1].strip()
    if last:
        items.append(last)
    return Counter(items)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="./cetta")
    args = parser.parse_args()
    binary = str(Path(args.binary).resolve())
    fixtures = Path(__file__).resolve().parent
    count = 0

    def run(source, expected, profile="native", extra=(), incomplete=None, ordered=None,
            environment=None, trace=None):
        nonlocal count
        result = subprocess.run([binary, "--lang", "tmetta", "--profile", profile,
            *extra, "--expr", source], text=True, capture_output=True, timeout=90,
            env=dict(os.environ, **environment) if environment else None)
        if trace is not None:
            assert trace in result.stderr, (source, result.stderr)
        if incomplete:
            assert result.returncode != 0 and incomplete in result.stderr, result
            assert not result.stdout.strip(), result
        else:
            assert result.returncode == 0, result.stderr
            if ordered is not None:
                assert result.stdout.strip() == ordered, (source, result.stdout)
            observed = [bag(line) for line in result.stdout.splitlines() if line.strip()]
            assert observed == [Counter(values) for values in expected], (source, observed, expected, result.stderr)
        count += 1
        return result.stderr

    def equation(source, expected, events, *, profile="eager", mode="eager",
                 extra=(), incomplete=None):
        for setting, want in (("0", []), (mode, events)):
            trace = run(source, expected, profile, extra, incomplete, environment={
                "CETTA_PREPARED_PURE_NATIVE": setting,
                "CETTA_PREPARED_PURE_DEBUG": "events",
            })
            got = []
            for line in trace.splitlines():
                if line.startswith("tmetta.route.v1\t"):
                    _, kind, arity, head = line.split("\t")
                    got.append(f"{kind} {bytes.fromhex(head).decode()}/{int(arity)}")
            assert got == want, (source, setting, want, got)

    # Values at entry do not establish the demand of a recursive call.
    # Holding an operand or changing its declaration keeps the source path.
    shift = "(= (shift $x) (+ $x 10)) "
    mixed = shift + ("!(shift 3) !(shift (+ 1 4)) !(shift (hold (+ 2 3))) "
                     "!(case (shift 2) ((12 found) ($_ miss))) "
                     "!(let $rows (collapse (shift 5)) (superpose $rows)) "
                     "!(let $i (superpose (2 3 2)) (shift $i))")
    suffix = [["(+ (+ 2 3) 10)"], ["found"], ["15"], ["12", "13", "12"]]
    equation(mixed, [["13"], ["15"]] + suffix,
             ["compiled shift/1"] + ["native shift/1"] * 7)
    equation(mixed, [["13"], ["(+ (+ 1 4) 10)"]] + suffix, [], profile="native")
    equation("(: shift (-> Atom Atom)) " + shift + "!(shift (+ 1 4))",
             [["(+ (+ 1 4) 10)"]], [])
    equation(shift + "!(shift 4) !(add-atom &self (quote (: + (-> Atom Atom Atom)))) "
             "!(shift 4)", [["14"], ["()"], ["14"]], ["compiled shift/1", "native shift/1"])
    equation("(= (square $n) (* $n $n)) !(square 4000000000) !(square 3)",
             [["16000000000000000000"], ["9"]],
             ["compiled square/1", "declined square/1", "native square/1"])
    equation("(= (d $x) (+ $x 3)) (= (calc $x) (* (d $x) 2)) "
             "!(calc 4) !(bind! + -) !(calc 4)", [["14"], ["()"], ["2"]],
             ["compiled calc/1", "native calc/1"])
    equation("(= (inc $x) (+ $x 1)) (= (apply2 $f $x) ($f ($f $x))) !(apply2 inc 5)",
             [["7"]], ["compiled apply2/2", "native apply2/2"])
    equation("(= (f $x) (+ $x 3)) (= (score $x) (* (f $x) 2)) !(score 5) "
             "!(remove-atom &self (quote (= (f $x) (+ $x 3)))) "
             "!(add-atom &self (quote (= (f $x) (+ $x 4)))) !(score 5) "
             "!(add-atom &self (quote (= (f $x) (+ $x 4)))) !(score 5)",
             [["16"], ["()"], ["()"], ["18"], ["()"], ["18", "18"]],
             ["compiled score/1", "native score/1"] * 2)
    total = "(= (total $n $k) (if (== $n 0) $k (total (- $n 1) (+ $n $k)))) "
    equation(total + "!(total 100 0) !(total 4 2)", [["5050"], ["12"]],
             ["compiled total/2", "native total/2", "native total/2"], mode="work")
    equation(total + "!(total 100 0)", [], [], extra=("--fuel", "12"),
             incomplete="fuel-exhausted")

    two = "(= (two) (superpose (0 1))) (= (dup $x) (Pair $x $x)) "
    run("!(+ 1 2)", [["3"]])
    run(two + "!(dup (two))", [["(Pair (two) (two))"]])
    run(two + "!(dup (two))", [["(Pair 0 0)", "(Pair 1 1)"]], profile="eager")
    run(two + "!(let $x (two) (Pair $x $x))", [["(Pair 0 0)", "(Pair 1 1)"]])
    pairs = [f"(Pair {a} {b})" for a in range(2) for b in range(2)]
    run(two + "!(let $x (two) (let $y (two) (Pair $x $y)))", [pairs])
    run("(= (old) (chain (add-atom &self (= (new-rule) 42)) $_ (new-rule))) "
        "!(old) !(new-rule)", [["42"], ["42"]])
    run(two + "!(let $code (hold (let $x (two) $x)) "
        "(let $a (run $code) (let $b (run $code) (Pair $a $b))))", [pairs])
    # Repeated links and cycles give fewer distinct paths than witnesses.
    # Enumerate independently of any MeTTa evaluator or index.
    edges = [(i, (7 * i + j) % 257) for i in range(257) for j in (1, 3, 7, 7)]
    graph = " ".join(f"(link n{x} n{y})" for x, y in edges)
    paths = [f"(path n{a} n{b} n{c})" for x, a in edges if x == 0
             for y, b in edges if y == a for z, c in edges if z == b]
    for profile in ("native", "eager"):
        # A body already selected keeps its place. A later call reads afresh.
        run("(= (f) a) !(let* (($first (f)) "
            "($_ (transform &self (take (= (f) a)) (= (f) b))) ($second (f))) "
            "(g $first $second))", [["(g a b)"]], profile)
        run("(= (self-edit) (let $_ (add-atom &self (hold (= (self-edit) b))) a)) "
            "!(self-edit) !(self-edit)", [["a"], ["a", "b"]], profile)
        run("(= (dye) (let $_ (remove-atom &self (hold (= (dye) red))) red)) "
            "(= (dye) red) !(dye) !(dye)", [["red", "red"], ["red"]], profile)
        run("(= (h) x) !(let* (($code (hold (h))) "
            "($_ (remove-atom &self (hold (= (h) x))))) (run $code))", [["(h)"]], profile)
        run("(= (h) x) !(lam (h)) !(lam (add-atom &self touched)) "
            "!(count (reify (match &self touched seen)))",
            [["(lam (h))"], ["(lam (add-atom &self touched))"], ["0"]], profile)
        run("(= (h) x) (= (App (lam (ctx $body (idx 0))) $x) (run (ctx $body $x))) "
            "!(let* (($thunk (lam (h))) ($_ (transform &self (take (= (h) x)) (= (h) y)))) "
            "(App $thunk (hold ())))", [["y"]], profile)
        run("!(run (ctx $F (idx 0)))", [], profile, incomplete="suspended")
        # A mark inside a binding field belongs to its body.
        writes = "(= (h) (let $_ (add-atom &self leaked) x)) "
        observed = " !(count (reify (match &self leaked yes)))"
        run(writes + "!(lam (run (h))) !(lam (hold (h)))" + observed,
            [["(lam (run (h)))"], ["(lam (hold (h)))"], ["0"]], profile)
        run("(: lam (-> Val Expr)) (: x Val) " + writes + "!(lam (h))" + observed,
            [["(lam (h))"], ["0"]], profile)
        run("(= (App (lam (ctx $body (idx 0))) $x) (run (ctx $body $x))) "
            "!(let $f (lam (hold (add-atom &self leaked))) (App $f (hold ())))" + observed,
            [["(add-atom &self leaked)"], ["0"]], profile)
        pair = "(pair x ok)" if profile == "eager" else "(pair (h) ok)"
        run("!(count (reify (run (pair (ctx $F a) ok))))", [["1"]], profile,
            incomplete="suspended" if profile == "eager" else None)
        run("!(count (reify (run (pair (hold (ctx $F a)) ok)))) "
            "!(count (reify (lam (run (ctx $F (idx 0))))))", [["1"], ["1"]], profile)
        run("(= (h) x) !(unify (lam (ctx $F (idx 0))) (lam (h)) "
            "(pair (ctx $F a) ok) bad)", [[pair]], profile)
        run("(= (h) x) "
            "(= (AppPair (lam (ctx $body (idx 0))) $x) (run (pair (ctx $body $x) ok))) "
            "(= (LetPair (lam (ctx $body (idx 0))) $x) "
            "   (let $q (hold (pair (ctx $body $x) ok)) (run $q))) "
            "!(AppPair (lam (h)) (hold ())) !(LetPair (lam (h)) (hold ()))",
            [[pair], [pair]], profile)
        run("!(let $y (copy_term (P $x $x)) (chain (unify $x a) $_ "
            "(unify $y (P b b) correct wrong))) "
            "!(let $y (copy_term (P $x $x)) (unify $y (P a b) wrong correct))",
            [["correct"], ["correct"]], profile)
        run("(= (f a) answer) (= (arg) a) !(f (arg)) "
            "!(count (reify (match &self (= (f (arg)) $rhs) $rhs))) !(f (run (arg)))",
            [["answer" if profile == "eager" else "(f (arg))"], ["0"], ["answer"]], profile)
        run("(= (f red) (amb same same)) (= (f red) (amb same same)) "
            "!(count (reify (f red))) !(count (reify (match &self (= (f red) $rhs) $rhs))) "
            "!(count (reify (let $body (match &self (= (f red) $rhs) $rhs) (run $body))))",
            [["4"], ["2"], ["4"]], profile)
        run("(= (empty-f) (empty)) !(count (reify (empty-f))) !(count (reify (missing))) "
            "!(count (reify (match &self (= (empty-f) $rhs) $rhs)))", [["0"], ["1"], ["1"]], profile)
        run(graph + " !(match &self (, (link n0 $a) (link $a $b) (link $b $c)) (path $a $b $c))",
            [paths], profile)
        run("!(let* (($s (new-space)) ($_ (add-atom $s (job 1))) "
            "($p (hold (take (job $x)))) ($q (hold (done $x)))) "
            "(reflect (transform $s $p $q)))", [["(done 1)"]], profile)
        run("(: always (AbtSignature always (Fields first second) Bind0)) "
            "(: (Strategy always) (seq first)) (: always (-> Atom Number Atom)) "
            "(= (always $x $y) $x) !(always (+ 1 1) (+ 2 3)) "
            "!(count (reify (always 42 (empty))))", [["(+ 1 1)"], ["0"]], profile)
        run("!(let* (($x 2) ($y (+ $x 3))) (* $x $y)) !(let* () 4) "
            "!(let $x 7 (let* (($y $x) ($x 9)) (Pair $x $y)))",
            [["10"], ["4"], ["(Pair 9 7)"]], profile)
        run("!(let $x old (let $p (quote (let* (($y $x) ($x new)) (Pair $x $y))) (eval $p))) "
            "!(let $x old (let $p (quote (case 2 (($x $x)))) (eval $p)))",
            [["(Pair new old)"], ["2"]], profile)
        run("!(case (superpose (a b)) ((a 1) (b 2))) "
            "!(case (empty) ((Empty yes) ($x no))) !(case a (($x fst) ($y snd))) "
            "!(case (amb (empty) red) ((Empty no) (red yes))) "
            "!(case (amb (empty) (empty)) ((Empty once)))",
            [["1", "2"], ["yes"], ["fst"], ["yes"], ["once"]], profile)
        run("!(case (pair 1 2) (((pair $x $x) nope) ((pair $x $y) (hit $y)))) "
            "!(let $x outer (let $y good (case (pair inner 1) (((pair $x 1) (pair $x $y)))))) "
            "!(case (empty) (($x wild) (Empty literal)))",
            [["(hit 2)"], ["(pair inner good)"], ["wild"]], profile)
        run("!(case (case a ((a (empty)))) ((Empty good))) "
            "!(count (reify (case (amb a b) ((a (empty)) (b (empty)) ($x bad))))) "
            "!(case (count (reify (amb red red))) ((2 ok))) "
            "!(count (reify (case (amb a a) ((a (amb 1 1))))))",
            [["good"], ["0"], ["ok"], ["4"]], profile)
        run("!(case (+ $x 1) ((Empty bad) ($y $y)))", [], profile, incomplete="suspended")
        run("!(== red blue) !(== red red) !(== (+ 1 1) 2) !(== 1 1.0) "
            "!(chain (== $x red) $_ (unify $x blue)) !(unify $x red $x no) "
            "!(unify (P red a) (P blue $x) (run (empty)) (unify $x green $x no))",
            [["False"], ["True"], ["True"], ["False"], ["True"], ["red"], ["green"]], profile)
        run("!(get-type 1) !(get-type (+ 1 2)) !(get-type fresh-name) "
            "!(get-metatype $x) !(get-metatype (+ 1 2))",
            [["Number"], ["Number"], ["%Undefined%"], ["Variable"], ["Expression"]], profile)
        run("!(add-atom &self (: color Shade)) !(get-type color) "
            "!(remove-atom &self (: color Shade)) !(get-type color)",
            [["()"], ["Shade"], ["()"], ["%Undefined%"]], profile)
        run("(= (with-demand $x) $x) !(add-atom &self (: with-demand (-> Number Number))) "
            "!(with-demand (+ 1 2)) !(remove-atom &self (: with-demand (-> Number Number))) "
            "!(with-demand (+ 1 2))",
            [["()"], ["3"], ["()"], ["3" if profile == "eager" else "(+ 1 2)"]], profile)
        run("!(add-atom &self (= (echo-edit $x) $x)) !(echo-edit 7) "
            "!(remove-atom &self (= (echo-edit $y) $y)) !(echo-edit 7)",
            [["()"], ["7"], ["()"], ["(echo-edit 7)"]], profile)
        run("!(bind! &s (new-space)) !(add-atom &s (= (f) 42)) "
            "!(count (transform &s (take (= (f) 42)) ok)) !(get-atoms &s)",
            [["()"], ["()"], ["1"], ["ok"]], profile)
        run("(edge a b) (edge a b) (edge b c) (edge b c) "
            "(= (via $x) (match &self (, (edge $x $y) (edge $y $z)) (path $x $y $z))) "
            "!(via a) !(count (reify (via bad)))", [["(path a b c)"] * 4, ["0"]], profile)
        run("!(bind! &l (new-space)) !(bind! &r (new-space)) "
            "!(add-atom &l (edge a b)) !(add-atom &r (edge b c)) "
            "!(match (| &l &r) (, (edge a $y) (edge $y $z)) (path a $y $z))",
            [["()"]] * 4 + [["(path a b c)"]], profile)
        run("(f a) (f b) (tag b) !(match &self (, (,) (, (f $x) (tag $x))) $x) "
            "!(match &self (, (| (f $x) (tag $x)) (tag $x)) $x) "
            "!(count (reify (match &self (, (f $x) (|)) $x)))",
            [["b"], ["b", "b"], ["0"]], profile)
        run("!(bind! &s (new-space)) !(add-atom &s (p $x)) !(add-atom &s (capture ($x) (q $x))) "
            "!(match &s (, (p red) (p blue)) free) "
            "!(count (reify (match &s (, (q red) (q blue)) clash)))",
            [["()"]] * 3 + [["free"], ["0"]], profile)
        # A later read can resolve an earlier residual. Neither reordering
        # nor trying the incompatible closure first may lose a solution.
        for value, expected in (("a", "2"), ("b", "1"), ("c", "0")):
            run(f"(f (lam {value})) (solution (Contextual 2 (lam (lam a)))) "
                "(solution (Contextual 2 (lam (lam a)))) (solution (Contextual 2 (lam (lam b)))) "
                "!(count (reify (match &self (, (f (lam (ctx $F (idx 0) (idx 0)))) (solution $F)) yes))) "
                "!(count (reify (match &self (, (solution $F) (f (lam (ctx $F (idx 0) (idx 0))))) yes)))",
                [[expected], [expected]], profile)
        run("!(let* (($pat (quote (, (f $x) (g $x)))) ($s (new-space)) "
            "($_ (add-atom $s (f 7))) ($_ (add-atom $s (g 7)))) (match $s $pat $x))",
            [["7"]], profile)
        run("!(bind! &s (new-space)) !(add-atom &s (request a)) !(add-atom &s (edge a b)) "
            "(= (serve $space) (transform $space (, (take (request $x)) (read (edge $x $y))) "
            "   (answer $x $y))) !(reflect (serve &s)) !(get-atoms &s)",
            [["()"]] * 3 + [["(answer a b)"], ["(edge a b)", "(answer a b)"]], profile)
        run("!(union-atom (1 2) (3)) !(union-atom () (1)) !(union-atom (1) ()) "
            "!(let $l (union-atom (a $z) (b $z)) (unify $z 5 $l no))",
            [["(1 2 3)"], ["(1)"], ["(1)"], ["(a 5 b 5)"]], profile)
        run("!(cons-atom 1 (2 3)) !(decons-atom (1 2 3)) "
            "!(== (lam (idx 0)) (ABTBind lam (Binders x) x)) "
            "!(== (ABTBind lam (Binders x) x) (ABTBind lam (Binders y) y)) "
            "!(== (ABTBind lam (Binders x) y) (ABTBind lam (Binders y) y))",
            [["(1 2 3)"], ["(1 (2 3))"], ["True"], ["True"], ["False"]], profile)
        run("!(map-atom (1 2 3) $x (* $x 2)) !(filter-atom (1 2 3 4) $x (> $x 2)) "
            "!(foldl-atom (1 2 3) 0 $x $y (+ (* $x 10) $y)) !(map-atom () $x bad) "
            "!(filter-atom () $x True) !(foldl-atom () (+ 2 3) $x $y bad)",
            [["(2 4 6)"], ["(3 4)"], ["123"], ["()"], ["()"], ["5"]], profile)
        run("!(let $x 9 (let $body (hold (map-atom (1 2) $x (+ 1 $x))) (run $body))) "
            "!(let $x 9 (let $body (hold (foldl-atom (1 2) 0 $x $y (+ $x $y))) (run $body)))",
            [["(2 3)"], ["3"]], profile)
        run("!(map-atom (1 2) $x (amb $x (* $x 10))) !(filter-atom (a b) $v (amb True False)) "
            "!(map-atom (1 2) $x (let $y $x (amb $x $y)))",
            [["(1 2)", "(1 20)", "(10 2)", "(10 20)"], ["(a b)", "(a)", "(b)", "()"],
             ["(1 2)"] * 4], profile)
        run("!(filter-atom (a b) $v $pending)", [], profile, incomplete="suspended")
        run("!(import! &self tmetta) (= (twice $x) (* $x 2)) (= (big $x) (> $x 2)) "
            "!(seq:map twice (1 2 3)) !(seq:filter big (1 2 3 4)) !(seq:foldl + 0 (1 2 3)) "
            "!(answers:sorted (superpose (b a b))) "
            "(= (color-choice $x) (amb blue red)) !(seq:map color-choice (1 2))",
            [["()"], ["(2 4 6)"], ["(3 4)"], ["6"], ["(a b b)"],
             ["(blue blue)", "(blue red)", "(red blue)", "(red red)"]], profile)
        run("!(let $y 1 (tuple:from (serialize canonical (reify (superpose (b a b)))))) "
            "!(chain (unify $r red) $_ (tuple:from (serialize canonical (reify (amb red blue)))))",
            [["(a b b)"], ["(blue red)"]], profile)
        binders = ('(: obj (AbtSignatures (AbtNames (SymbolPrefix "?")) '
                   '(AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body))) '
                   '(AbtSignature Bind (Fields args body) (BindTelescope args (Scope body) Names)))) ')
        run(binders + "!(unify 1 1) !(unify (Abs ?x ?x) (Abs ?y ?y)) !(let $x 2 $x) "
            "!(== (Abs ?x ?x) (Abs ?y ?z)) "
            "!(== (Bind (?x ?y) (f ?x ?y)) (Bind (?a ?b) (f ?a ?b))) "
            "!(count (reify (unify (Bind (?x ?y) (f ?x ?y)) (Bind (?a ?b) (f ?b ?a)))))",
            [["True"], ["True"], ["2"], ["False"], ["True"], ["0"]], profile)
        run(binders +
            "!(unify (Abs ?x (ctx $F ?x)) (Abs ?y (g ?y)) (ctx $F 5) bad) "
            "!(unify (Abs ?x $x) (Abs ?y ?y) leak safe) "
            "!(unify (Abs ?x (g $z ?x)) (Abs ?y (g 3 ?y)) $z bad) "
            "!(unify (Bind (?x ?y) (ctx $F ?y ?x)) (Bind (?a ?b) (pair ?a ?b)) (ctx $F 7 9) bad) "
            "!(unify (Bind (?x ?y) (ctx $F ?x)) (Bind (?a ?b) ?b) leak safe) "
            "!(unify (Abs ?x (Abs ?x (ctx $F ?x))) (Abs ?a (Abs ?b ?a)) leak safe) "
            "!(unify (Abs ?x (lam (ctx $F ?x (idx 0)))) "
            "        (Abs ?y (lam (body (idx 0) ?y))) (ctx $F u v) bad)",
            [["(g 5)"], ["safe"], ["3"], ["(pair 9 7)"], ["safe"], ["safe"], ["(body v u)"]], profile)
        run(binders + "!(unify (Abs ?x (ctx $F ?x ?x)) (Abs ?y ?y))",
            [], profile, incomplete="suspended")
        run(binders +
            "!(let $z ?x (unify (Abs ?x $z) (Abs ?y ?y) leak safe)) "
            "!(let $z ?x (unify (Abs ?x $z) (Abs ?y ?x) free fail)) "
            "!(let $z ?x (== (Abs ?x $z) (Abs ?y ?y))) "
            "!(let $z ?x (let $body (quote (Abs ?x $z)) (== $body (Abs ?y ?x)))) "
            "!(unify (Abs ?x (ctx $F ?x)) (Abs ?y (g ?x)) "
            "        (== (Abs ?x (ctx $F ?x)) (Abs ?z (g ?x))) fail)",
            [["safe"], ["free"], ["False"], ["True"], ["True"]], profile)
        # Quotation must see the whole object scope even when a nested
        # lexical form introduces its own pattern variables.
        run(binders + "!(let $z ?x (let $q (quote (Abs ?x (case a ((a $z))))) "
            "(== $q (Abs ?y (case a ((a ?x)))))))", [["True"]], profile)
        run("(: All (AbtSignature All (Fields domain body) (Bind1 body))) "
            "(: Ty Sort) (: p (-> Sort Prop)) (: All (-> Sort Atom Prop)) "
            "!(get-type Ty) !(get-type (p Ty)) !(get-type (All Ty (p (idx 0)))) "
            "!(check Prop (All Ty (p (idx 0)))) "
            "!(unify (All Ty (ctx $F (idx 0))) (All Ty (p (idx 0))) (ctx $F Ty) bad)",
            [["Sort"], ["Prop"], ["Prop"], ["(All Ty (p (idx 0)))"], ["(p Ty)"]], profile)
        run("(: T Type) (: mk (-> Number T)) (: use (-> T Number)) (= (use (mk $n)) $n) "
            "!(get-type (mk 2)) !(use (mk 2)) !(use (mk True))",
            [["T"], ["2"], ["(Error True (TypeMismatch Number Bool))"]], profile)
        run("(: Foo Type) (: Bar Type) (: a Foo) (: b Bar) "
            "(: same-in (-> $t $t Atom)) (= (same-in $x $y) $y) !(same-in a b)",
            [["(Error b (TypeMismatch Foo Bar))"]], profile)
        run("(: same (-> Number Number)) (: same (-> Bool Bool)) (= (same $x) $x) "
            "!(get-type same) !(same True) !(same 5) !(same (amb 1 False))",
            [["(-> Number Number)", "(-> Bool Bool)"], ["True"], ["5"], ["1", "False"]], profile)
        run("(: by-arity (-> Number Number)) (: by-arity (-> Atom Bool Bool)) "
            "(= (by-arity $x $y) $y) !(by-arity foo True)", [["True"]], profile)
        # Only the surviving declaration supplies demand at the second field.
        run("(: sx (-> Number Atom Atom)) (: sx (-> Bool Number Atom)) (= (sx $x $y) $y) "
            "!(sx 2 (+ 1 1)) !(sx True (+ 1 1))", [["(+ 1 1)"], ["2"]], profile)
        run("(: check-range (-> Number Number)) (: check-range (-> Bool Bool)) "
            "(= (check-range $x) True) !(check-range True) !(check-range 3)",
            [["True"], ["(Error True (TypeMismatch Number Bool))"]], profile)
        run("(: log-it (-> Number Number)) (: log-it (-> Number Atom)) "
            "(= (log-it $x) (chain (add-atom &self body-seen) $_ $x)) "
            "!(log-it (chain (add-atom &self arg-seen) $_ 7)) "
            "!(count (reify (match &self body-seen hit))) !(count (reify (match &self arg-seen hit)))",
            [["7"], ["1"], ["1"]], profile)
        run("(: fact (-> Number Number)) (= (fact $n) (if (== $n 0) 1 (* $n (fact (- $n 1))))) "
            "!(fact 5)", [["120"]], profile)
        choose = ("(: choose (AbtSignature choose (Fields first second) Bind0)) "
                  "(= (choose $x $y) $x) ")
        run(choose + "(: (Strategy choose) (seq first)) "
            "!(choose (+ 1 2) (empty)) !(choose (hold (+ 1 2)) (empty)) "
            "!(count (reify (choose 3 (run (empty)))))", [["3"], ["(+ 1 2)"], ["0"]], profile)
        run("(: (Strategy choose) (seq first)) "
            "(: choose (AbtSignature choose (Fields second first) Bind0)) "
            "(= (choose $x $y) $y) !(choose (empty) (+ 1 2))", [["3"]], profile)
        for word, error in (("missing", "UnknownField"), ("first first", "RepeatedField")):
            decl = f"(: (Strategy choose) (seq {word}))"
            run(choose + decl + " !(choose a b)", [[f"(Error {decl} {error})"]], profile)
        see = "!(see (add-atom &s tick) (count (reify (get-atoms &s)))) "
        run("(: see (AbtSignature see (Fields write observe) Bind0)) "
            "(= (see $w $o) $o) !(bind! &s (new-space)) "
            "!(add-atom &self (: (Strategy see) (seq observe write))) " + see +
            "!(remove-atom &self (: (Strategy see) (seq observe write))) "
            "!(add-atom &self (: (Strategy see) (seq write observe))) " + see,
            [["()"], ["()"], ["0"], ["()"], ["()"], ["2"]], profile)
        # The first read reserves the first A. A take must use the other
        # A, even with an unrelated element between them. The public reader
        # schedules the newest surviving occurrence first.
        for ports, survivors in (("(read A) (take A)", "after, middle, A"),
                                 ("(take A) (read A)", "after, A, middle"),
                                 ("(take A) (take A)", "after, middle")):
            run("!(bind! &s (new-space)) !(add-atom &s A) !(add-atom &s middle) !(add-atom &s A) "
                f"!(count (transform &s (, {ports}) after)) !(get-atoms &s)",
                [["()"]] * 4 + [["1"], survivors.split(", ")], profile,
                ordered="[()]\n" * 4 + f"[1]\n[{survivors}]")
        run("!(bind! &s (new-space)) !(add-atom &s A) "
            "!(count (transform &s (, (read A) (take A)) after)) !(get-atoms &s)",
            [["()"], ["()"], ["0"], ["A"]], profile)
        query = ("(edge a b) (edge a b) "
                 "(= (q $tag) (match &self (edge $tag $y) $y)) "
                 "(= (q $tag) (match &self (edge $tag $y) $y)) ")
        run(query + "!(count (reify (q $x))) "
            "!(let $bag (reify (q $x)) "
            "  (count (reify (chain (unify $x z) $_ (reflect $bag)))))",
            [["4"], ["0"]], profile)
        run(query + "!(let $bag (reify (q $x)) "
            "  (let $value (reflect $bag) (Pair $x $value)))", [["(Pair a b)"] * 4], profile)
        run(two + "!(hold (two)) !(run (hold (two)))", [["(two)"], ["0", "1"]], profile)
        run("!(car-atom (collapse (superpose (b a))))",
            [["(Error (car-atom (collapse (superpose (b a)))) ExpectedAnswerSequence)"]], profile)
        for first, last in (("a", "b"), ("b", "a")):
            run(f"!(bind! &s (new-space)) !(add-atom &s {first}) !(add-atom &s {last}) "
                "!(let $t (match &s $x (chain (remove-atom &s $x) $_ "
                "  (let $n (count (reify (match &s $y $y))) (Pair $x $n)))) (run $t)) "
                "!(count (reify (match &s $z $z)))",
                [["()"], ["()"], ["()"], [f"(Pair {last} 1)", f"(Pair {first} 0)"], ["0"]], profile)
        run("(: raw (-> Atom Atom)) (= (raw $x) $x) !(raw (+ 1 2))", [["(+ 1 2)"]], profile)
        run("(: same-type (-> $T $T $T)) (= (same-type $a $b) $b) "
            "!(same-type (+ 1 2) (+ 2 3)) !(same-type 4 True)",
            [["5"], ["(Error True (TypeMismatch Number Bool))"]], profile)
        run("(: value-id (-> Number Number)) (= (value-id $x) $x) !(value-id (+ 1 2))", [["3"]], profile)
        run("(: raw-override (-> Number Atom)) (= (raw-override $x) $x) "
            "!(raw-override (hold (+ 1 2))) !(raw-override (run (hold True)))",
            [["(+ 1 2)"], ["True"]], profile)
        run("(= (held-query $outer) (let $x $outer "
            "(hold (match &s atom (let $x (superpose (0 1)) $x))))) "
            "!(bind! &s (new-space)) !(add-atom &s atom) "
            "!(let $query (held-query captured) (let $body (run $query) (run $body)))",
            [["()"], ["()"], ["0", "1"]], profile)
        run("!(let $x captured (let $body "
            "(car-atom (hold ((let $x (superpose (0 1)) $x) mark))) (run $body)))",
            [["0", "1"]], profile)
        run("!(count (collapse (superpose (a a b))))", [["3"]], profile)
        run("!(reflect (collapse (superpose (a b))))", [["a", "b"]], profile)
        run("!(count (collapse (collapse (superpose (a a b)))))", [["1"]], profile)
        run("!(reflect (collapse (amb outer "
            "(count (collapse (superpose (a b)))))))", [["outer", "2"]], profile)
        run("!(reflect (collapse (amb (count (collapse (superpose (a b)))) "
            "outer)))", [["outer", "2"]], profile)
        run("!(reflect (collapse (amb ready (collapse (if $open a b)))))",
            [], profile, incomplete="suspended")
        run("!(count (collapse (empty)))", [["0"]], profile)
        run("!(count (serialize canonical (reify (superpose (b a b)))))", [["3"]], profile)
        for permutation in ("b a b", "b b a", "a b b"):
            run(f"!(reflect (serialize canonical (reify (superpose ({permutation})))))",
                [["a", "b", "b"]], profile, ordered="[a, b, b]")
        for permutation in ("(Pair true 1) (Pair True 1)", "(Pair True 1) (Pair true 1)"):
            run(f"!(reflect (serialize canonical (reify (superpose ({permutation})))))",
                [["(Pair true 1)", "(Pair True 1)"]], profile,
                ordered="[(Pair true 1), (Pair True 1)]")
        for alternatives in ("(reify (superpose (z z))) (reify a)",
                             "(reify a) (reify (superpose (z z)))"):
            run(f"!(let $s (serialize canonical (reify (amb {alternatives}))) "
                "(let $a (count (car-atom $s)) (let $b (count (index-atom $s 1)) (Pair $a $b))))",
                [["(Pair 1 2)"]], profile)
        run("!(let $s (serialize canonical (reify (amb "
            "(reify (chain (unify $x 2) $_ b)) (reify (chain (unify $x 1) $_ a))))) "
            "(let $first (car-atom $s) (chain (reflect $first) $_ $x)))", [["1"]], profile)
        run("!(let $s (serialize canonical (reify (let $x 4 (reify (superpose ($x $x)))))) "
            "(reflect (car-atom $s)))", [["4", "4"]], profile)
        run("!(count (serialize any (reify (superpose (a b)))))", [["2", "2"]], profile)
        ordered_answers = "(serialize canonical (reify (superpose (b a b))))"
        run(f"!(car-atom {ordered_answers}) !(index-atom {ordered_answers} 1) "
            f"!(reflect (cdr-atom {ordered_answers})) !(size-atom (cdr-atom {ordered_answers}))",
            [["a"], ["b"], ["b", "b"], ["2"]], profile)
        run(f"!(list:from {ordered_answers}) !(tuple:from {ordered_answers})",
            [["[a b b]"], ["(a b b)"]], profile)
        run("(= (increment $local) (+ $local 1)) "
            "!(list:from (serialize canonical (reify (increment 2))))", [["[3]"]], profile)
        run(f"!(reflect (list:from {ordered_answers}))",
            [["a", "b", "b"]], profile, ordered="[a, b, b]")
        run("!(size-atom (reify (superpose (a b)))) !(car-atom (hold (a b))) "
            "!(index-atom (hold (x y)) 1)", [["2"], ["a"], ["y"]], profile)
        run("!(car-atom (hold (tag $x))) !(size-atom (hold (tag $x)))",
            [["tag"], ["2"]], profile)
        run("!(car-atom (reify (superpose (b a))))",
            [["(Error (car-atom (reify (superpose (b a)))) ExpectedAnswerSequence)"]], profile)
        run(f"!(index-atom {ordered_answers} 3)",
            [[f"(Error (index-atom {ordered_answers} 3) AnswerIndexOutOfBounds)"]], profile)
        constrained = ("(serialize canonical (reify (amb "
                       "(chain (unify $r red) $_ 7) (chain (unify $r blue) $_ 8))))")
        run(f"!(let $s {constrained} (chain (index-atom $s 1) $_ $r))",
            [["blue"]], profile)
        run(f"!(let $s {constrained} (count (reify (chain (unify $r red) $_ "
            "(index-atom $s 1)))))", [["0"]], profile)
        run(f"!(list:from {constrained})",
            [[f"(Error (list:from {constrained}) ConstrainedAnswerProjection)"]], profile)
        # With the same caller slots and capture images, changing the order
        # of independent assignments must leave the canonical choice intact.
        for first in ("(chain (unify $x a) $_ (chain (unify $y z) $_ done))",
                      "(chain (unify $y z) $_ (chain (unify $x a) $_ done))"):
            second = "(chain (unify $x b) $_ (chain (unify $y a) $_ done))"
            for alternatives in (f"{first} {second}", f"{second} {first}"):
                run("!(let $template (hold (Pair $x $y)) "
                    f"(let $s (serialize canonical (reify (amb {alternatives}))) "
                    "(chain (car-atom $s) $_ $template)))",
                    [["(Pair a z)"]], profile)
        # Cardinality observes the saved bag. Reflection joins one saved
        # answer with the caller, and another reify collects those survivors.
        for collect in ("reify", "collapse"):
            run(f"!(let $bag ({collect} (amb (chain (unify $x a) $_ 5) "
                "(chain (unify $x b) $_ 7))) "
                "(chain (unify $x a) $_ (Pair (run (count $bag)) "
                "(run (count (reify (reflect $bag)))))))",
                [["(Pair 2 1)"]], profile)
            run("!(bind! &s (new-space)) "
                f"!({collect} (run (hold (add-atom &s denied))))",
                [["()"], ["(Error (add-atom &s denied) ReadOnlyCollection)"]], profile)
            run("!(bind! &s (new-space)) "
                f"!(let $bag ({collect} (hold (add-atom &s saved))) "
                "(chain (reflect $bag) $_ (count (reify (match &s saved seen)))))",
                [["()"], ["0"]], profile)
        run("!(serialize bogus (reify (empty)))",
            [["(Error (serialize bogus (reify (empty))) UnknownSerializeMode)"]], profile)
        run("!(serialize (reify (empty)))",
            [["(Error (serialize (reify (empty))) ExplicitOrderRequired)"]], profile)
        run("!(serialize canonical (reify (delay 7)))",
            [["(Error (serialize canonical (reify (delay 7))) CanonicalAnswerOrderUndefined)"]], profile)
        run("!(count (serialize any (reify (delay 7))))", [["1"]], profile)
        run("!(fold-space + 0 (reify (superpose (5 2 5))))", [["12"]], profile)
        run("!(fold-space + 0 (reify (superpose (2 5 5))))", [["12"]], profile)
        run("!(fold-space + 0 (reify (superpose (1.5 2))))",
            [["(Error 1.5 FoldValueRefused)"]], profile)
        run("(= (duplicate) a) (= (duplicate) a) !(count (collapse (duplicate)))", [["2"]], profile)
        run("!(count (collapse (let $s (collapse (chain (unify $x 0) $_ 7)) "
            "(chain (unify $x 1) $_ (reflect $s)))))", [["0"]], profile)
        run("!(count (collapse (amb (chain (unify $x 0) $_ A) (chain (unify $x 1) $_ B))))", [["2"]], profile)
        run("!(count (collapse (superpose (a b c))))", [], profile,
            extra=("--fuel", "3"), incomplete="fuel-exhausted")
        run("!(count (collapse (if $x A B)))", [], profile, incomplete="incomplete")
        run(two + "!(let $t (delay (two)) (let $a (force $t) "
            "(let $b (force $t) (Pair $a $b))))", [["(Pair 0 0)", "(Pair 1 1)"]], profile)
        run(two + "!(delay $t (two) (let $a (force $t) "
            "(let $b (force $t) (Pair $a $b))))", [["(Pair 0 0)", "(Pair 1 1)"]], profile)
        run(two + "!(let $s (collapse (delay (two))) (let $t (reflect $s) "
            "(let $a (force $t) (let $b (force $t) (Pair $a $b)))))",
            [["(Pair 0 0)", "(Pair 1 1)"]], profile)
        run("!(let $c (hold (new $s $s)) (let $a (run $c) "
            "(let $b (run $c) (count (collapse (unify $a $b))))))", [["0"]], profile)
        run(two + "!(let $c (hold (let $x (two) $x)) "
            "(chain (unify $c (let $renamed (two) $renamed)) $_ "
            "(let $a (run $c) (let $b (run $c) (Pair $a $b)))))", [pairs], profile)
        run("!(chain (unify (lam (ctx $F (idx 0))) (lam (Pair (idx 0) 1))) "
            "$_ (lam (ctx $F (idx 0))))", [["(lam (Pair (idx 0) 1))"]], profile)
        run("!(chain (unify (lam (lam (ctx $F (idx 0) (idx 1)))) "
            "(lam (lam (Pair (idx 1) (idx 0))))) $_ (lam (lam (ctx $F (idx 1) (idx 0)))))",
            [["(lam (lam (Pair (idx 0) (idx 1))))"]], profile)
        run("!(count (collapse (unify (lam (lam (ctx $F (idx 0)))) "
            "(lam (lam (idx 1))))))", [["0"]], profile)
        run("!(chain (unify (lam (lam (ctx $F (idx 1)))) (lam (lam (ctx $G (idx 0))))) $_ "
            "(chain (unify (lam (ctx $F (idx 0))) (lam 7)) $_ (lam (ctx $G (idx 0)))))",
            [["(lam 7)"]], profile)
        run("!(chain (unify (lam (lam (ctx $F (idx 1) (idx 0)))) "
            "(lam (lam (ctx $F (idx 0) (idx 1))))) $_ "
            "(chain (unify (lam (lam (ctx $F (idx 1) (idx 0)))) (lam (lam 9))) "
            "$_ (lam (lam (ctx $F (idx 0) (idx 1))))))", [["(lam (lam 9))"]], profile)
        run("!(chain (unify (lam (lam (ctx $F (idx 1)))) "
            "(lam (lam (Box (ctx $G (idx 1) (idx 0)))))) $_ "
            "(chain (unify (lam (lam (ctx $G (idx 1) (idx 0)))) (lam (lam 8))) "
            "$_ (lam (ctx $F (idx 0)))))", [["(lam (Box 8))"]], profile)
        run("!(count (collapse (unify (lam (ctx $F (idx 0) (idx 0))) (lam 7))))",
            [], profile, incomplete="suspended")
        run("!(count (collapse (unify (lam (ctx $F (Pair (idx 0) 0))) (lam 7))))",
            [], profile, incomplete="suspended")
        pattern = "(Pair (lam (lam (ctx $F (idx 0) (idx 1)))) (lam (ctx $F (idx 0) (idx 0))))"
        run(f"!(chain (unify {pattern} (Pair (lam (lam 7)) (lam 7))) $_ matched)",
            [["matched"]], profile)
        run(f"!(count (reify (unify {pattern} (Pair (lam (lam 7)) (lam 8)))))",
            [["0"]], profile)
        run("!(bind! &s (new-space)) !(add-atom &s (Pair (lam (lam 7)) (lam 7))) "
            f"!(count (transform &s (take {pattern}) done))",
            [["()"], ["()"], ["1"]], profile)
        run("(= (needs (lam (ctx $F (idx 0) (idx 0)))) yes) !(needs (lam 7))",
            [], profile, incomplete="suspended")
        run("(= (needs (lam (ctx $F (idx 0) (idx 0)))) yes) !(needs different)",
            [["(needs different)"]], profile)
        run("(= (needs (lam 7)) ready) (= (other 0) irrelevant) "
            "(= (needs (lam (ctx $F (idx 0) (idx 0)))) pending) "
            "!(count (reify (needs (lam 7))))", [], profile, incomplete="suspended")
        run("(= (pick 1) first) (= ($head 1) fallback) (= (pick 1) first) "
            "(= (another 1) irrelevant) !(pick 1)",
            [["first", "fallback", "first"]], profile, ordered="[first, fallback, first]")
        run("(= (ABTBind lam (Binders x) x) binder-matched) !(lam (idx 0))",
            [["binder-matched"]], profile)
        run("(= (same-scalar $x $x) equal) "
            "!(same-scalar 7 7) !(same-scalar 7 8) !(same-scalar 7 7.0)",
            [["equal"], ["(same-scalar 7 8)"], ["(same-scalar 7 7.0)"]], profile)
        run("(: All (AbtSignature All (Fields domain body) (Bind1 body))) "
            "!(chain (unify (All Ty (ctx $F (idx 0))) (All Ty (Pair (idx 0) 1))) "
            "$_ (All Ty (ctx $F (idx 0)))) "
            "!(count (reify (unify (All Ty $F) (All Ty (idx 0))))) "
            "!(count (reify (unify (All (idx 0) 7) (All (idx 0) 7))))",
            [["(All Ty (Pair (idx 0) 1))"], ["0"], ["0"]], profile)
        run(f'!(import! &self "{fixtures / "library.metta"}") !(imported-successor 8) '
            '!(imported-hold (+ 7 8))',
            [["()"], ["9"], ["(+ 7 8)"]], profile)
        run("(= (a $x) activated) !(superpose (a b))", [["a", "b"]], profile)
        run("(schematic $local) "
            "!(chain (match &self (schematic red) seen) $_ (match &self (schematic blue) seen))",
            [["seen"]], profile)
        run("!(add-atom &self (stored $x)) "
            "!(count (reify (chain (match &self (stored red) seen) "
            "$_ (match &self (stored blue) also))))",
            [["()"], ["1"]], profile)
        run("!(add-atom &self (capture ($x) (captured $x))) "
            "!(count (reify (chain (match &self (captured red) seen) "
            "$_ (match &self (captured blue) leak))))",
            [["()"], ["0"]], profile)
        run("!(chain (add-atom &self (item $a)) $_ "
            "(chain (add-atom &self (item $b)) $_ (add-atom &self (first-name $a)))) "
            "!(chain (match &self (first-name red) go) $_ "
            "(chain (transform &self (take (item blue)) spent) $_ "
            "(count (reify (match &self (item red) ok)))))",
            [["()"], ["1"]], profile)
        run(two + "!(bind! &s (new-space)) !(add-atom &s (tag 5)) "
            "!(let $c (match &s (tag $x) (let $x (two) $x)) "
            "(let $a (run $c) (let $b (run $c) (Pair $a $b))))",
            [["()"], ["()"], pairs], profile)
        scoped = "!(bind! &s (new-space)) !(add-atom &s (lam (Pair (idx 0) 1))) "
        run(scoped + "!(reflect (transform &s (take (lam (ctx $F (idx 0)))) "
            "(lam (ctx $F (idx 0)))))", [["()"], ["()"], ["(lam (Pair (idx 0) 1))"]], profile)
        run(scoped + "!(count (transform &s (take (lam $F)) no)) "
            "!(count (collapse (match &s $x $x)))", [["()"], ["()"], ["0"], ["1"]], profile)
        run(scoped + "!(count (transform &s (take (lam (ctx $F (idx 0) (idx 0)))) no))",
            [], profile, incomplete="suspended")
        run("!(bind! &s (new-space)) !(add-atom &s (ABTBind lam (Binders x) x)) "
            "!(count (transform &s (take (ABTBind lam (Binders y) y)) done))",
            [["()"], ["()"], ["1"]], profile)
    setup = "!(bind! &s (new-space)) !(add-atom &s (token 1)) "
    run(setup + "!(chain (transform &s (take (token $x)) (made $x)) $_ $x)",
        [["()"], ["()"], ["1"]])
    run(setup + "!(count (transform &s (, (take (token $x)) (let True (unify $z 7))) (made $x $z))) "
        "!(match &s (made $x $z) (Pair $x $z))",
        [["()"], ["()"], ["1"], ["(Pair 1 7)"]])
    for profile in ("native", "eager"):
        choose = "(transform &s (, (take (group $g)) (all (item $x))) (seen $g $x))"
        group = "!(bind! &s (new-space)) !(add-atom &s (group g)) "
        run(group + "!(add-atom &s (item 1)) !(add-atom &s (item 2)) "
            f"!(let $bag {choose} (chain (unify $x 1) $_ (let $atom (reflect $bag) (Pair $g $atom)))) "
            "!(count (reify (match &s (seen g $x) $x))) !(count (reify (match &s (group g) kept)))",
            [["()"]] * 4 + [["(Pair g (seen g 1))"], ["2"], ["0"]], profile)
        run(group + f"!(let $bag {choose} (let $n (count $bag) (Pair $g $n))) "
            "!(count (reify (match &s (group g) kept)))",
            [["()"], ["()"], ["(Pair g 0)"], ["0"]], profile)
        claims = "(, (task $t) (absent (claim $t $_any)))"
        run("!(bind! &s (new-space)) !(add-atom &s (task one)) "
            f"!(reflect (transform &s {claims} (claim $t alice))) "
            f"!(count (transform &s {claims} (claim $t carol))) "
            "!(count (reify (match &s (claim $t $who) $who)))",
            [["()"], ["()"], ["(claim one alice)"], ["0"], ["1"]], profile)
    run("!(bind! &s (new-space)) !(bind! &alias &s) !(add-atom &s only) "
        "!(count (transform &s (, (take only) (take &alias only)) both)) "
        "!(count (reify (match &s only spare)))",
        [["()"], ["()"], ["()"], ["0"], ["1"]])
    for left, right in (("&s", "&t"), ("&t", "&s")):
        payment = "(reflect (transform {space} (, (take coin) (read witness)) paid))"
        run("!(bind! &s (new-space)) !(bind! &t (new-space)) "
            "!(add-atom &s coin) !(add-atom &s witness) "
            "!(add-atom &t coin) !(add-atom &t witness) "
            f"!{payment.format(space=left)} !{payment.format(space=right)} "
            "!(reflect (serialize canonical (reify (match &s $r $r)))) "
            "!(reflect (serialize canonical (reify (match &t $r $r))))",
            [["()"]] * 6 + [["paid"], ["paid"], ["paid", "witness"], ["paid", "witness"]])
    ground_firing = ("!(bind! &s (new-space)) !(add-atom &s coin) !(add-atom &s witness) "
                     "!(reflect (transform &s (, (take coin) (read witness)) paid)) "
                     "!(reflect (serialize canonical (reify (match &s $atom $atom))))")
    ground_answers = [["()"], ["()"], ["()"], ["paid"], ["paid", "witness"]]
    standalone = subprocess.run(
        [binary, "--lang", "tcalc", "--profile",
         "step=one;ask=after-tells;store=multiset;matches=symmetric", str(fixtures / "payment.tcalc")],
        capture_output=True, text=True, timeout=90, check=True)
    assert [line for line in standalone.stdout.splitlines() if line.startswith("(outcome ")] == [
        "(outcome paid witness)"], standalone.stdout
    assert "(finished true)" in standalone.stdout, standalone.stdout
    count += 1
    protocol = {"CETTA_TRANSFORM_TRACE": "1",
                "CETTA_CHECK": "transform.tcalc=checked", "CETTA_TRANSFORM_TCALC_CARRIER": "host"}
    run(ground_firing, ground_answers,
        environment=dict(protocol, CETTA_TRANSFORM_TCALC_RECEIPTS="0"), trace="(admission tcalc)")
    run(ground_firing, ground_answers, environment=protocol, trace="(admission tcalc)")
    run(ground_firing, ground_answers,
        environment=dict(protocol, CETTA_TRANSFORM_TCALC_CARRIER="terms"), trace="(admission tcalc)")
    run(ground_firing, ground_answers, extra=("--fuel", "1000"),
        environment=protocol, trace="(admission host)")
    run("!(bind! &s (new-space)) !(add-atom &s (ABTBind lam (Binders x) x)) "
        "!(count (transform &s (take (ABTBind lam (Binders y) y)) done))",
        [["()"], ["()"], ["1"]], environment=protocol,
        trace="(admission host)")
    # lib_pln is an HE library: its untyped helpers take their arguments as
    # values.  The eager profile computes it as HE does.  The native profile
    # keeps an untyped call's arguments as data, so clamp hands the typed
    # math:min an unevaluated (max ...), which its Number parameter refuses.
    pln = ("!(import! &self lib_pln) !(conditional-probability-consistency 0 1 0) "
           "!(clamp 1.5 0 1) "
           "!(Truth_Deduction (stv 0.5 0.7) (stv 0.5 0.8) (stv 0.6 0.9) (stv 0.25 0.85) (stv 0.5 0.95)) "
           "!(Truth_Deduction (stv 0.5 0.7) (stv 0 0.8) (stv 0.6 0.9) (stv 0.25 0.85) (stv 0 0.95))")
    run(pln, [["()"], ["False"], ["1"], ["(stv 0.6499999999999999 0.1009375)"], ["(stv 1 0)"]],
        profile="eager")
    run(pln, [["()"], ["False"], ["(Error (max 1.5 0) (TypeMismatch Number %Undefined%))"]],
        profile="native")
    for profile in ("native", "eager"):
        for name in ("binders.metta", "knowledge.metta", "strategy.metta",
                     "transactions.metta", "stored_atoms.metta",
                     "imported_stored_atoms.metta",
                     "conflicting_capture_candidate.metta", "module_directives.metta"):
            fixture = fixtures / name
            result = subprocess.run([binary, "--lang", "tmetta", "--profile", profile,
                str(fixture)], text=True, capture_output=True, timeout=90)
            assert result.returncode == 0, result.stderr
            expected = [bag(line) for line in fixture.with_suffix(".expected").read_text().splitlines()]
            assert [bag(line) for line in result.stdout.splitlines() if line.strip()] == expected, result
            count += len(expected)
    print(f"PASS: {count} tmetta end-to-end checks")


if __name__ == "__main__":
    main()
