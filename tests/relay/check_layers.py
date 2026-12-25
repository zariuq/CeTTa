"""One-step branch selection, not just equality of final answers."""

from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def example(r):
    source = (ROOT / "examples/relay/one_layer.metta").read_text()
    controls = """
!(import! &self pattern)
!(induction:uses &orchard (quote (IndG Orchard (Params) (fn n (fn x (Pi n Nat (Sigma i Nat Nat))))
  (Cases (Case leaf (fn i (fn v (fn n Nat (Pair v n)))))
    (Case fork (fn n (fn l (fn v (fn r (fn a (fn b
      (fn n Nat (Pair (Fst (App a n)) (Snd (App b n))))))))))))
  (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))) Written)
!(map-atom (induction:pending &under) (At $p $job)
     (At $p (pattern:width $job)))
!(size-atom (induction:pending &constant))
!(induction:replay &orchard &pair &layer 60000)
!(let (Opened $term $rest $goal $proof) &layer
   (induction:replay &orchard &pair (quote (Opened $term (Pair (succ zero) (succ (succ zero))) $goal $proof)) 60000))
!(let (Opened $term $rest $goal (Evidence $kind $q $proof $sub)) &layer
   (induction:replay &orchard &pair (quote (Opened $term $rest $goal (Evidence $kind $q $proof ()))) 60000))
!(let (Opened $term $rest $goal (Evidence $kind $q $proof $sub)) &layer
   (induction:replay &orchard &pair (quote (Opened $term $rest $goal (Evidence $kind $q (derivation) $sub))) 60000))
!(let (IndG $name $p $motive $cases $is $arg) &pair
    (induction:replay &orchard (quote (IndG $name $p (fn i (fn v Nat)) $cases $is $arg)) &layer 60000))
!(let (IndG $name $p $motive $cases $is $arg) &pair
    (car-atom (induction:open &orchard (quote (IndG $name $p $motive $cases (Indices zero) $arg)) 60000)))
!(let* (((IndG $name $p $motive $cases $is $arg) &pair)
          ($m2 (quote (fn i (fn v (App (fn j Nat (Sigma z Nat Nat)) i)))))
          ($other (quote (IndG $name $p $m2 $cases $is $arg))))
       ((module:query &orchard (quote (type:infer $other)))
         (car-atom (induction:open &orchard $other 60000))
         (induction:replay &orchard $other &layer 60000)))
"""
    r.check(source + controls, "Replayed",
            '((At (1 1) "(leaf 0 1)") (At (2 1) "(leaf 0 2)"))',
            "(Equal (Sigma Nat Nat))",
            "(Answers ((Normal (Sigma Nat Nat) (Pair (succ zero) (succ (succ zero))))))",
            "(Equal (Pi Nat (Sigma Nat Nat)))",
            "(Answers ((Normal (Sigma Nat Nat) (Pair (succ zero) (succ (succ (succ zero)))))))",
            "(Equal (Id Nat (succ zero) (succ zero)))", "(Refl (succ zero))",
            "(Uses fork (Fields 0 0 0 0) (Calls (From 1 1) (From 3 1)))",
            "((At (2 1 1 1) 1) (At (2 2 1 1) 1))", "0", "Replayed",
            "(Rejected reading)", "(Rejected reading)", "(Outside article)", "(Rejected source)",
            "NotOpened", "((Answers ((Typed (Sigma Nat Nat)))) Opened (Rejected source))",
            args=("--quiet",))


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def positions(r):
    # A two-branch constructor with data between its recursive positions.
    # Predict both the unapplied calls and the evaluated result using
    # only the chosen fields. The leaves can be equal occurrences.
    base = """!(import-as! &self mathematics math)
!(import! &self induction)
(: Orchard (Inductive 0 (Pi i Nat (Sort 0))
   (Constructors
      (leaf (Pi i Nat (Pi v Nat (Orchard i))))
      (fork (Pi n Nat (Pi left (Orchard n) (Pi weight Nat
               (Pi right (Orchard n) (Orchard (succ n))))))))))
!(bind! &m (math:freeze))
(= (look $e $expected)
   (let* (($reading (induction:open &m $e 60000))
          ((Opened $original $rest $question $evidence) $reading)
          ((Answers ((Normal $T $value))) (module:query &m (quote (type:normal $rest)))))
     (Result (== $rest $expected) (size-atom (induction:pending $reading))
             (induction:uses &m $e Written) $value)))
"""
    probes = []
    for a, b, weight in [(1, 2, 0), (1, 1, 3)]:
        left, right = f"(leaf zero {nat(a)})", f"(leaf zero {nat(b)})"
        root = f"(fork zero {left} {nat(weight)} {right})"
        for first, last in product(range(4), repeat=2):
            l, u = ["(Fst lh)", "(Fst rh)", "n", "w"][first], ["(Fst lh)", "(Fst rh)", "n", "w"][last]
            leaf = "(Case leaf (fn i (fn v (Pair v i))))"
            fork = (f"(Case fork (fn n (fn l (fn w (fn r (fn lh (fn rh (Pair {l} {u}))))))))")
            cases = [leaf, fork] if (first + last) % 2 else [fork, leaf]
            code = f"(IndG Orchard (Params) (fn n (fn p (Sigma i Nat Nat))) (Cases {' '.join(cases)})"
            value = [a, b, 0, weight]
            pending = [f"(Fst {code} (Indices zero) {child}))" for child in (left, right)] + [nat(0), nat(weight)]
            question = (f"!(look (quote {code} (Indices (succ zero)) {root})) "
                        f"(quote (Pair {pending[first]} {pending[last]})))")
            uses = [int(first == i) + int(last == i) for i in range(4)]
            expected = (f"(Result True {int(first < 2) + int(last < 2)} "
                        f"(Uses fork (Fields {uses[2]} 0 {uses[3]} 0) (Calls (From 1 {uses[0]}) (From 3 {uses[1]}))) "
                        f"(Pair {nat(value[first])} {nat(value[last])}))")
            probes.append((question, expected))
    for k in range(0, len(probes), 4):
        questions, answers = zip(*probes[k:k+4])
        r.check(base + "\n".join(questions), *answers, args=("--quiet",))


def usage(r):
    source = (ROOT / "examples/relay/what_to_keep.metta").read_text()
    # Renaming the newly introduced function argument to the same
    # name as the outer index must not move either use in its domain.
    for text in (source, source.replace("fn z (Id", "fn n (Id")):
        r.check(text, "(Uses fork (Fields 0 0 0 0) (Calls (From 1 0) (From 3 0)))",
                "(Uses fork (Fields 2 0 0 0) (Calls (From 1 0) (From 3 0)))",
                "(Lam (Id Nat (succ zero) (succ zero)) zero)",
                "(Uses fork (Fields 0 0 0 0) (Calls (From 1 2) (From 3 0)))",
                '((At (1 1) "(leaf 0 1)") (At (2 1) "(leaf 0 1)"))',
                args=("--quiet",))


def layers(r):
    example(r)
    positions(r)
    usage(r)
