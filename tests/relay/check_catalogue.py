"""Programs depending on earlier family declarations and on actual parameters."""

from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def occurrences(r):
    source = (ROOT / "examples/relay/occurrences.metta").read_text()
    expected = ('"(first-at Nat 0 (cons Nat 0 (nil Nat))) : (Occurs Nat 0 (cons Nat 0 (cons Nat 0 (nil Nat))))"',
                '"(past-one Nat 0 0 (cons Nat 0 (nil Nat)) (first-at Nat 0 (nil Nat))) : '
                '(Occurs Nat 0 (cons Nat 0 (cons Nat 0 (nil Nat))))"',
                "(Position 0)", "(Position 1)", "(Published 1 1 (1 1) (1 1))",
                "(At Evidence Checked)", "(At NotDerived Rejected)",
                "(Revised (Position 0) (At Evidence Checked) (Withdrawn (0 1 1)))")
    r.check(source, *expected, args=("--quiet",))

    r.check("""
!(import! &self relay_port_paths)
!(import! &self relay_family)
!(bind! &s (math:freeze))
!(bind! &left (quote (first-at Nat zero (cons Nat zero (nil Nat)))))
!(bind! &type (quote (Occurs Nat zero (cons Nat zero (cons Nat zero (nil Nat))))))

!(== (family:from &s Occurs) (family:from &s (List Occurs)))
!(family:from &s (Occurs))
!(family:from &s (Occurs List))
!(family:show (family:infer &s List (quote (cons (List Nat) (cons Nat zero (nil Nat)) (nil (List Nat)))) 60000))
!(family:show (family:infer &s Occurs (quote (first-at Nat zero (nil Nat))) 0))
!(family:show (family:infer &s Occurs (quote (first-at Nat zero (nil (List Nat)))) 60000))
!(bind! &alt
   (let (Declarations (: List (Inductive $n $k $cs)) $ds) (formation:source (List Occurs))
     (let $more (cons-atom Constructors (cons-atom (quote (gap (Pi A (Sort 0) (List A)))) (cdr-atom $cs)))
       (module:install (quote (Source
            (Record (: List (Inductive $n $k $more))) (Record $ds)))))))
!(family:show (family:infer &alt Occurs (quote (first-at Nat zero (gap Nat))) 60000))
!(family:show (family:infer &s Occurs (quote (first-at Nat zero (gap Nat))) 60000))
!(let (FamilyRead $ids (Readings $q (Evidence $id $goal $old $assignments) $native))
        (family:infer &s Occurs &left 60000)
   (family:show (family:replay &alt Occurs &left &type $old 60000)))
""", "True", "(Outside family)", "(NotSelected (Occurs List) (List Occurs))",
            '"(cons (List Nat) (cons Nat 0 (nil Nat)) (nil (List Nat))) : (List (List Nat))"',
            "(Pending budget)", "(NotDerived Dependent)",
            '"(first-at Nat 0 (gap Nat)) : (Occurs Nat 0 (cons Nat 0 (gap Nat)))"',
            "(Outside ground)", "(Read (Native Checked) (Transform Rejected))", args=("--quiet",))

    r.check("""
!(import! &self relay_vectors)
!(import! &self relay_port_paths)
!(import! &self relay_family)
!(bind! &v (math:freeze))
!(family:show (family:infer &v Vec (quote (Cons Nat zero zero (Nil Nat))) 60000))
!(family:show (family:infer &v Vec (quote (Cons Nat (succ zero) zero (Nil Nat))) 60000))
!(family:show (family:infer &v Vec (quote (Cons (List Nat) zero (nil Nat) (Nil (List Nat)))) 60000))
!(family:show (family:infer &v (Vec List) (quote (cons (Vec Nat zero) (Nil Nat) (nil (Vec Nat zero)))) 60000))
!(family:show (family:infer &v Vec (quote (nil Nat)) 60000))
!(family:show (family:infer &v List (quote (cons (Vec Nat zero) (Nil Nat) (nil (Vec Nat zero)))) 60000))
""", '"(Cons Nat 0 0 (Nil Nat)) : (Vec Nat 1)"', "(NotDerived Dependent)",
            '"(Cons (List Nat) 0 (nil Nat) (Nil (List Nat))) : (Vec (List Nat) 1)"',
            '"(cons (Vec Nat 0) (Nil Nat) (nil (Vec Nat 0))) : (List (Vec Nat 0))"',
            "(Outside family)",
            '"(cons (Vec Nat 0) (Nil Nat) (nil (Vec Nat 0))) : (List (Vec Nat 0))"',
            args=("--quiet",))

    paths(r)


def paths(r):
    # Independent reference: suffixes and positions of plain Python lists.
    # An edit after a selected entry tests more than its value and address.
    base = """
!(import! &self relay_port_paths)
!(import! &self relay_family)
!(bind! &m (math:freeze))
(= (verdict $p $xs)
   (case (family:compare &m Occurs $p $xs 60000)
    (((FamilyRead $ids (Readings $t $proof (Judged $sig $req $answer)))
        ((car-atom $proof) (car-atom $answer)))
     ($bad $bad))))
"""
    for n in range(1, 4):
        for row in product(("zero", "(succ zero)"), repeat=n):
            tails = ["(nil Nat)"]
            for x in reversed(row):
                tails.insert(0, f"(cons Nat {x} {tails[0]})")
            queries, expected = [], []
            for i, x in enumerate(row):
                p = f"(first-at Nat {x} {tails[i + 1]})"
                for j in reversed(range(i)):
                    p = f"(past-one Nat {x} {row[j]} {tails[j + 1]} {p})"
                target = f"(Occurs Nat {x} {tails[0]})"
                queries.append(f"!(verdict (quote {p}) (quote {target}))")
                expected.append("(Evidence Checked)")
                changed = tails[0].replace("(nil Nat)", "(cons Nat zero (nil Nat))")
                queries.append(f"!(verdict (quote {p}) (quote (Occurs Nat {x} {changed})))")
                expected.append("(NotDerived Rejected)")
            r.check(base + "\n".join(queries), *expected, args=("--quiet",))
