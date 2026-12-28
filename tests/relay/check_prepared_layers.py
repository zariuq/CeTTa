"""A prepared first spine versus ordinary local constructor firing in Transform."""
import argparse
from pathlib import Path
from check_dispatch_tree import example_parts
from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


DEMO = ROOT / "examples/relay/constructor_steps.metta"
TREE = example_parts()[0] + "\n!(import! &self interface)\n"
NAT = """
!(import! &self interface)
!(import-as! &self mathematics math)
(: later (Opaque Nat (succ zero)))
!(bind! &m (math:freeze))
!(bind! &head (quote (IndG Nat (Params) (fn i Nat) (Cases (Case zero zero) (Case succ (fn k (fn h (succ h))))) (Indices))))
!(bind! &subject (quote (succ zero)))
!(bind! &t (quote (IndG Nat (Params) (fn i Nat) (Cases (Case zero zero) (Case succ (fn k (fn h (succ h))))) (Indices) (succ zero))))
"""
AGREE = """!(let* (((Prepared $info $run) (interface:prepare-layer &m &head 0))
        ($step (App $run &subject))
        ($layer (interface:layer &m &t 2000000)))
    (case ($step $layer)
      ((((Step $s $x $a $u) (Layer $k $y $b $v $proof))
         (Agree (== $s $k) (== $x $y) (== $a $b) (== $u $v)
            (== $layer (interface:replay-layer &m &t $layer 2000000))))
         ($bad (Other (car-atom $step) (car-atom $layer))))))
"""


def next_tree(header, subject):
    """Construct just the outer method and its recursive operands.
    All arguments here are closed; the fan binder binds just its probe.
    """
    label, param, depth, *fields = subject
    check(param == S("Nat") and depth == (S("succ"), S("zero")), subject)
    methods = {name: body for case, name, body in header[4][1:]}

    def recur(child):
        return (*header[:5], (S("Indices"), depth), child)

    if label == S("shift"):
        calls = [recur(fields[0])]
    elif label == S("join"):
        calls = [recur(x) for x in fields]
    else:
        check(label == S("fan"), subject)
        calls = [(S("Lam"), S("Nat"), recur((S("App"), fields[1], (S("idx"), 0))))]
    out = methods[label]
    for arg in [depth, *fields, *calls]:
        out = S("App"), out, arg
    return out


def dispatch(binary):
    exact(binary, TREE + """
!(let* (((IndG $name $params $P $cases $two) &head)
        ($common (quote (IndG $name $params $P $cases)))
        ((Family (Methods $key $h $T $slots) $at) (interface:prepare-layer &m $common 0))
        ((Prepared (Dispatch $_key $_hd $_ty $arms) $depth2) (App $at $two))
        ((Prepared $p $depth1) (App $at (Indices (succ zero))))
        ((Prepared $q $depth0) (App $at (Indices zero))))
   (Later (== $slots $arms)
     (car-atom (App $depth1 &wrong)) (car-atom (App $depth2 &wrong))
     (car-atom (App $depth1 (car-atom &subjects))) (car-atom (App $depth2 (car-atom &subjects)))
     (car-atom (App $depth0 (leaf Nat zero))) (car-atom (App $depth0 &wrong))
     (App $at (Indices)) (App $at (Indices zero zero))
     (car-atom (App $at (Indices True))) (App $at (quote (Indices $x)))))
""", "(Later True Step SourceRefused SourceRefused Step Step SourceRefused "
          "(Outside arity) (Outside arity) HeaderRefused (Outside indices))")
    row, = run(binary, TREE + """
!(let (Prepared (Dispatch $key $head $type $arms) $run) (interface:prepare-layer &m &head 0)
    (Tree &head &subjects
       (map-atom $arms (Arm $label (Contextual $n $rule)) ($label $n))
       (map-atom &subjects $s
          (let* (($x (apply-head &head $s))
                 ((Step $id $call $ty $out) (App $run $s))
                 ($p (interface:layer &m $x 4000000))
                 ((Layer $k $question $T $dst $article) $p))
            (At (== $id $key) (== $k $key) (== $call $x) (== $question $x)
                $ty $T (== $out $dst) (== $p (interface:replay-layer &m $x $p 4000000)) $out)))
       (car-atom (App $run &wrong))))
""")
    tag, header, subjects, arms, got, wrong = parse_row(row)
    check(tag == S("Tree") and wrong == S("SourceRefused") and len(subjects) == 8, row)
    check(arms == parse_row("[((leaf 2) (shift 3) (fan 4) (join 4))]"), arms)
    for result, subject in zip(got, subjects, strict=True):
        check(result[:-1] == parse_row("[(At True True True True Nat Nat True True)]"), result)
        check(result[-1] == next_tree(header, subject), (subject, result))


def controls(binary):
    # Two axes transpose under the recursive constructor. Neither
    # arity, parameter, case order nor the recursive index may drift.
    exact(binary, """
(: Grid (Inductive 1 (Pi A (Sort 0) (Pi i Nat (Pi j Nat (Sort 0))))
    (Constructors
      (cell (Pi A (Sort 0) (Pi i Nat (Pi j Nat (Pi v A (Grid A i j))))))
      (flip (Pi A (Sort 0) (Pi i Nat (Pi j Nat (Pi g (Grid A i j) (Grid A j i)))))))))
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(import! &self interface)
!(bind! &head (quote (IndG Grid (Params Nat) (fn i (fn j (fn g Nat)))
   (Cases (Case flip (fn i (fn j (fn g (fn ih (succ ih))))))
          (Case cell (fn i (fn j (fn v v)))))
   (Indices (Fst (Pair (succ zero) zero)) zero))))
!(bind! &subject (quote (flip Nat zero (succ zero) (cell Nat zero (succ zero) zero))))
!(bind! &t (quote (IndG Grid (Params Nat) (fn i (fn j (fn g Nat)))
   (Cases (Case flip (fn i (fn j (fn g (fn ih (succ ih))))))
          (Case cell (fn i (fn j (fn v v)))))
   (Indices (Fst (Pair (succ zero) zero)) zero) (flip Nat zero (succ zero) (cell Nat zero (succ zero) zero)))))
""" + AGREE + """
!(let* (((IndG $name $params $P $cases $is) &head)
        ($common (quote (IndG $name $params $P $cases)))
        ((Family $methods $at) (interface:prepare-layer &m $common 0))
        ((Prepared $p $run) (App $at $is))
        ((Prepared $q $flip) (App $at (Indices zero (succ zero))))
        ((Step $key $call $T $out) (App $run &subject)))
   (GridChecks (car-atom (App $flip &subject))
       (car-atom (App $flip (quote (cell Nat zero (succ zero) zero))))
       (car-atom (App $flip (quote (cell Bool zero (succ zero) True))))
       (== $out (quote (App (App (App (App (fn i (fn j (fn g (fn ih (succ ih))))) zero) (succ zero))
                    (cell Nat zero (succ zero) zero))
          (IndG Grid $params $P $cases (Indices zero (succ zero)) (cell Nat zero (succ zero) zero)))))))
""", "(Agree True True True True True)", "(GridChecks SourceRefused Step SourceRefused True)")
    orchard = (ROOT / "examples/relay/one_layer.metta").read_text().split("!(bind! &layer", 1)[0]
    exact(binary, orchard + """
!(import! &self interface)
!(let* (((IndG $name $params $p $cases $is $v) &pair)
        ($h (quote (IndG $name $params $p $cases $is)))
        ($pr (interface:prepare-layer &orchard $h 0))
        ($step (case $pr (((Prepared $info $run) (App $run $v)) ($bad $pr))))
        ($full (interface:layer &orchard &pair 2000000))
        ((Opened $original $rest $question $evidence) (induction:open &orchard &pair 60000)))
   (Results (car-atom $step) (car-atom $full)
    (case $step (((Step $k $src $T $out) (== $rest (interface:method-body $out))) ($bad $step)))))
!(interface:method-body (quote (App (fn x Nat (fn y Nat (Pair x y))) zero)))
!(interface:method-body (quote (App (fn x (fn y (Pair x y))) zero)))
!(interface:method-body (quote (App (Ref not-a-lambda) zero)))
""", "(Results Step Layer True)", "(Lam Nat (Pair zero (idx 0)))",
          "(Lam (Pair zero (idx 0)))", "(Outside method)")
    exact(binary, DEMO,
          "(Plan ((At vnil 1) (At vcons 4)) ((Computed Nat (succ zero)) "
          "(Computed Nat (succ (succ zero))) SourceRefused))",
          "(Checked True True (Rejected article))",
          "(Fold True Step SourceRefused Step HeaderRefused)")
    exact(binary, NAT + AGREE, "(Agree True True True True True)")
    exact(binary, NAT.replace("(Case zero zero) (Case succ (fn k (fn h (succ h))))",
                              "(Case succ (fn k (fn h (succ h)))) (Case zero zero)") + AGREE,
          "(Agree True True True True True)")
    exact(binary, NAT + """
!(bind! &type-head (quote (IndG Nat (Params) (fn i (Sort 0)) (Cases (Case zero Nat) (Case succ (fn k (fn h h)))) (Indices))))
!(bind! &bad (quote (IndG Nat (Params) (fn i Nat) (Cases (Case zero zero)) (Indices))))
!(bind! &other (module:install (Source (Record (: extra (Definition Nat zero))))))
!(let* (($p (interface:layer &m &t 800000))
        ((Layer $k $call $T $out $article) $p)
        ((Prepared $info $run) (interface:prepare-layer &m &head 0)))
  (Controls (map-atom (0 1) $l (car-atom (interface:prepare-layer &m &type-head $l)))
    (car-atom (interface:prepare-layer &m &bad 0))
    (car-atom (App $run (quote (Ref later))))
    (App $run (quote $unknown))
    (car-atom (App $run True))
    (interface:layer &m &t 0)
    (interface:replay-layer &m &t $p 0)
    (interface:replay-layer &m &t (Step $k $call $T $out) 800000)
    (interface:replay-layer &other &t $p 800000)
    (interface:replay-layer &m &t (Layer $k $call Bool $out $article) 800000)
    (interface:replay-layer &m &t (Layer $k $call $T (succ zero) $article) 800000)))
""", "(Controls (OperationRefused Prepared) HeaderRefused NoHead (Outside open) "
          "SourceRefused (Pending budget) (Pending budget) (Outside packet) ChangedSignature "
          "(Rejected source) (Rejected article))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    dispatch(binary)
    print("PASS: prepared constructor steps, independent recursive fields, exact HO replay and revision")


if __name__ == "__main__":
    main()
