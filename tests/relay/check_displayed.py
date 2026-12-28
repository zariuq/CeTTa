"""Exercise universal method obligations and independently replay their instances."""
import argparse
from pathlib import Path

from check_sealed_code import cases, closed, write
from check_together import check, run


ROOT = Path(__file__).resolve().parents[2] / "examples/relay"
COUNT = (ROOT / "checked_syntax.metta").read_text()
ROUTES = (ROOT / "which_leaf.metta").read_text()
PLUS = "((plus Accepted) (plus-zero Accepted) (plus-succ Accepted))"
OK = '(CheckedInstance Sealed "Term")'
METHODS = '(CheckedMethods Sealed "Term" 9)'
SETUP = COUNT.split("!(count-tree", 1)[0].replace(
    '!(derive:check &m Sealed &cut "Term" &model &ms)', '!(import! &self relay (reverse))'
)


def observed(leaves, calls):
    return f"(Counts (Leaves {leaves}) (Calls {calls}) {OK})"


def count(t):
    if isinstance(t, str) or t[0] == "Sym":
        return 1, 0
    if t[0] == "Call":
        x, y = count(t[1]), count(t[2])
        return x[0] + y[0], x[1] + y[1] + 1
    return count(t[-1])


def compare(binary, terms):
    for i in range(0, len(terms), 5):
        batch = terms[i:i+5]
        queries = [f"!(count-tree (quote {write(t)}))" for t in batch]
        rows = run(binary, SETUP + "\n".join(queries))
        if not rows or rows[0] != f"[{PLUS}]":
            raise AssertionError(rows)
        for t, actual in zip(batch, rows[1:], strict=True):
            expected = observed(*count(t)) if closed(t) else "(NotDerived Sealed)"
            if actual != f"[{expected}]":
                raise AssertionError((write(t), actual, expected))


def controls(binary):
    check(binary, SETUP + """
!(let (Model $fs $as) &model
  (derive:check &m Sealed &cut "Term"
    (Model (cons-atom (quote (Fibre "Term" (Ref Counts) 0 (fn y zero))) (cdr-atom $fs)) $as) &ms))
!(let (Model $fs $as) &model
  (derive:check &m Sealed &cut "Term"
    (Model $fs (cons-atom (quote (Action "Start" (Refl zero))) (cdr-atom $as))) &ms))
!(let (Model $fs $as) &model
  (car-atom (derive:check &m Sealed &cut "Term"
    (Model $fs (cons-atom (quote (Action "Start" (Ref missing-definition))) (cdr-atom $as))) &ms)))
!(let (Model $fs $as) &model
  (derive:check &m Sealed &cut "Term"
    (Model (cons-atom (quote (Fibre "Term" (Ref Counts) -1 (Ref good))) (cdr-atom $fs)) $as) &ms))
""", PLUS, '(Rejected (Motive "Term") type-mismatch)', '(Rejected (Operation "Start") type-mismatch)',
          "Unresolved", '(Unresolved (Motive "Term") (Answers ((Residual level '
          '(type:check (Ref good) (Pi (Ref Counts) (Sort -1)))))))')
    check(binary, SETUP + """
!(derive:check &m Sealed &cut "Term" &model (cdr-atom &ms))
!(derive:check &m Sealed &cut "Term" &model (cons-atom (car-atom &ms) &ms))
!(derive:check &m Sealed &cut "Term" &model (cons-atom (quote (Method "Right" $x)) (cdr-atom &ms)))
!(derive:check &m Sealed &cut "Term" &model (reverse &ms))
!(derive:check &m Sealed &cut "Term" &model OnlyValues)
!(derive:check &m Sealed &cut "Term" &model (cons-atom (quote (Method "Start" (Refl zero) omit)) (cdr-atom &ms)))
!(derive:check &m Sealed &cut "Term" (Model () ()) &ms)
!(let (Model $fs $as) &model (derive:check &m Sealed &cut "Term" (Model $fs (cdr-atom $as)) &ms))
!(derive:check &m Sealed (quote (("Seal" 1))) "Term" &model &ms)
!(derive:check &m Sealed &cut "Term" &model (map-atom &ms $r (if (== (index-atom $r 1) "Abs") (quote (Method "Abs" (fn f (fn ih (App ih (Ref leaf)))))) $r)))
!(derive:prove &m Sealed &cut "Term" &model &ms (quote (Sym Start)) 0)
!(derive:prove &m Sealed &cut "Term" &model &ms (quote (Seal $x)) 60000)
""", PLUS, "(Outside methods)", "(Outside methods)", "(Outside open)", METHODS,
          "(Outside methods)", "(Outside methods)", "(Outside fibres)", "(Outside actions)",
          "(Outside resets)", '(Rejected (Branch "Abs") type-mismatch)', "(Pending budget)", "(Outside open)")
    check(binary, SETUP + """
!(let* (((Ready $send) (derive:prover &m Sealed &cut "Term" &model &ms))
        ((Ready $read) (derive:reader &m Sealed &cut "Term" &model))
        ($id (quote (Abs (fn x x)))) ($twice (quote (Abs (fn x (Call x x)))))
        ($i ($send (quote (For $id 60000))))
        ($bad ($send (quote (For (Abs (fn x (Seal x))) 60000))))
        ($ii ($send (quote (For $twice 60000)))))
   (Results ($read (quote (Read $id $i 60000))) $bad
            ($read (quote (Read $id $ii 60000)))
            ($read (quote (Read $twice $ii 60000)))
            ($read (quote (Read $twice $i 0)))
            ($send (quote (For $twice 0)))
            ($send (quote (For $free 60000)))
            ($send (quote (Read $id $i 60000)))
            ($read (quote (Read $id (CheckedInstance Sealed "Term") 60000)))
            ($read (quote (Read $id $i 60000)))))
""", PLUS, f"(Results {OK} (NotDerived Sealed) (Rejected instance conclusion) {OK} "
          f"(Pending budget) (Pending budget) (Outside open) (Outside request) (Outside instance) {OK})")
    # A proof obtained by a different route is fine at the very same claim.
    # An unused operation may change; a changed read is checked even when
    # normalization would happen to give the same numeric answer.
    check(binary, SETUP + """
!(bind! &id-term (quote (Abs (fn x x))))
!(bind! &proof (derive:prove &m Sealed &cut "Term" &model &ms &id-term 60000))
(= (read-proof $t $proof) (derive:replay &m Sealed &cut "Term" &model $t $proof 60000))
!(read-proof (quote (Abs (fn z z))) &proof)
!(read-proof (quote (Abs (fn x (Call x x)))) &proof)
!(read-proof (quote (Abs (fn x (Seal x)))) &proof)
!(read-proof &id-term (CheckedMethods Sealed "Term" 9))
!(let (Instance $v $T $p) &proof (read-proof &id-term (quote (Instance $v $T (Refl zero)))))
!(let (Instance $v $T $p) &proof (read-proof &id-term (quote (Instance $v (Id Nat zero zero) (Refl zero)))))
!(let (Instance $v $T $p) &proof (read-proof &id-term (quote (Instance $v $T (Refl (succ zero))))))
!(let (Model $fs $as) &model
   (let $diff (map-atom $as $r (if (== (index-atom $r 1) "Drop") (quote (Action "Drop" (fn x (Ref leaf)))) $r))
     (derive:replay &m Sealed &cut "Term" (Model $fs $diff) &id-term &proof 60000)))
!(let (Model $fs $as) &model
   (let $diff (map-atom $as $r (if (== (index-atom $r 1) "Abs") (quote (Action "Abs" (fn x (Ref leaf)))) $r))
     (derive:replay &m Sealed &cut "Term" (Model $fs $diff) &id-term &proof 60000)))
!(derive:replay &m Sealed &cut "Term" &model &id-term &proof 0)
""", PLUS, OK, "(Rejected instance conclusion)", "(NotDerived Sealed)",
          "(Outside instance)", "(Rejected instance endpoints)", "(Rejected instance conclusion)",
          OK, OK, "(Rejected instance conclusion)", "(Pending budget)")


def generated(binary):
    # The same operation and method generator for one entry sort of
    # every installation. Include a field with two binders and a field
    # whose local input and result have different sorts.
    prelude = ROUTES.split("!(bind! &cut", 1)[0] + """
(= (both $name $s $t)
 (let* (((Directions $m $l $r) (routes:directions $name () $s))
        ($c (derive:check &m $name () $s $m $l))
        ($i (derive:prove &m $name () $s $m $r $t 150000)))
   (case $i
     (((Instance $v $P $proof) (Pair $c (derive:replay &m $name () $s $m $t $i 150000)))
      ($bad $bad)))))
"""
    entries = [
        (("Shared", "Common", "Foundation", "Aczel", "Compact", "HOTG"),
         (11, 13, 13, 14, 12, 18), "Form", "(All (fn x (Same x x)))"),
        (("Dependent", "CubicalPaths", "SimpleFunctions", "ExplicitPaths"),
         (48, 48, 46, 48), "Method", "(Case succ (fn n (fn ih (Pair n ih))))"),
        (("ScopedEquations",), (53,), "Interface", "(Parameter (fn p (Operation EndRows (fn r EmptyInterface))))"),
        (("RequestReplay",), (19,), "Program", "(AskFor zero (fn x (Choose (Return (Pair x x)) Fail)))"),
        (("Sealed",), (9,), "Term", "(Abs (fn x (Call x x)))"),
    ]
    total = 0
    for profiles, counts, sort, value in entries:
        for name, n in zip(profiles, counts, strict=True):
            query = f'!(both {name} "{sort}" (quote {value}))'
            check(binary, prelude + query,
                  f'(Pair (CheckedMethods {name} "{sort}" {n}) (CheckedInstance {name} "{sort}"))')
            total += n
    # DependentTyping adds two syntax cases, not two rules of SimpleFunctions.
    # The motive contains both a typed binder and a domain-free binder.
    check(binary, prelude + '!(both Dependent "Term" (quote '
          '(J Nat zero (fn u Nat (fn p Nat)) zero zero (Refl zero))))',
          '(Pair (CheckedMethods Dependent "Term" 48) (CheckedInstance Dependent "Term"))')
    # ExplicitPaths also admits domain-free functions as operands.
    check(binary, prelude + '!(both ExplicitPaths "Term" (quote (BareLambda (fn x x))))',
          '(Pair (CheckedMethods ExplicitPaths "Term" 48) (CheckedInstance ExplicitPaths "Term"))')
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True)
    binary = parser.parse_args().binary
    check(binary, COUNT, PLUS, METHODS, observed(2, 1), observed(4, 3),
          "(NotDerived Sealed)", '(Rejected (Branch "Drop") endpoints)')
    left, right = "(routes::GoLeft Unit Unit ())", "(routes::GoRight Unit Unit ())"
    check(binary, ROUTES,
          f"(Twin (routes::Route Unit Unit) {left} {right} {OK} {OK} "
          f"(Answers ((Checked (Pi (Id (routes::Route Unit Unit) {left} {right}) empty::Void)))))",
          f"(Choice (routes::Route Unit (routes::Route Unit Unit)) (routes::GoRight Unit (routes::Route Unit Unit) {right}) {OK})")
    controls(binary)
    methods = generated(binary)
    terms = list(cases())
    compare(binary, terms)
    print(f"PASS: displayed induction, {methods} methods per direction, witness separation, {len(terms)} independent counts/scope checks")


if __name__ == "__main__":
    main()
