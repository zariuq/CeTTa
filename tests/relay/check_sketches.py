"""Tests of elision, occurrence identity and native binder inversion."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def sketches(r):
    source = (ROOT / "examples/relay/sketches.metta").read_text()
    one = "(lists::cons Nat 0 (lists::nil Nat))"
    goal = f"(occurs::Occurs Nat 0 (lists::cons Nat 0 {one}))"
    r.check(source,
            f'"(occurs::first-at Nat 0 {one}) : {goal}"',
            f'"need argument 5 : (occurs::Occurs Nat 0 {one})"',
            f'"(occurs::past-one Nat 0 0 {one} (occurs::first-at Nat 0 (lists::nil Nat))) : {goal}"',
            "(By occurs::past-one (By occurs::first-at))",
            '"need argument 3 : (Π (x : Nat), Nat)"',
            '"(vectors::Cons (Π (x : Nat), Nat) 0 (fun x : Nat => x) (vectors::Nil (Π (x : Nat), Nat))) : '
            '(vectors::Vec (Π (x : Nat), Nat) 1)"',
            '"(constant-at 0) : (Sample (fun x : Nat => zero))"',
            '"constructor result does not match the written goal"',
            "(Read (lists::List occurs::Occurs) Checked Evidence)", args=("--quiet",))
    r.check("""
!(import-as! &self mathematics math)
!(import! &self sketch)
!(import! &self vectors (Cons Nil Vec))
!(import! &self lists (cons List nil))
(: Twins (Inductive 0 (Pi i Nat (Pi j Nat (Sort 0)))
      (Constructors (both (Pi n Nat (Twins n n))))))
!(bind! &m (math:freeze))
(= (verdict $t $recipe)
   (case (sketch:check &m $t $recipe)
     (((Judged $sig $req $answer) (car-atom $answer))
      ($other $other))))
!(verdict (quote (Twins zero zero)) (quote (By both)))
!(verdict (quote (Twins zero (succ zero))) (quote (By both)))
!(verdict (quote (Twins zero zero)) (quote (By both (Use zero))))
!(verdict (quote (Twins zero zero)) (quote (By absent-case)))
!(verdict (quote (Twins $x $x)) (quote (By both)))
!(verdict (quote (Vec Nat (succ zero))) (quote (By Cons (Use True) (By Nil))))
!(verdict (quote (Vec Nat (succ zero))) (quote (By Cons (Use $hole) (By Nil))))
!(verdict (quote (Vec Nat (succ zero))) (quote (By Cons (Use zero))))
!(verdict (quote (Vec Nat zero)) (quote (By Nil)))
!(verdict (quote (List Nat)) (quote (By)))
!(verdict (quote (List Nat)) ())
!(verdict (quote (List Nat)) (quote (By cons (Use zero) (By nil))))
!(let (Described $sig $recipe)
     (sketch:describe &m (quote (List (List Nat)))
        (quote (cons (List Nat) (cons Nat zero (nil Nat)) (nil (List Nat))))) $recipe)
!(let (Described $sig $recipe)
     (sketch:describe &m (quote (Vec Nat (succ zero))) (quote (Cons Nat zero zero (Nil Nat)))) $recipe)
""", "Checked", "(Outside conclusion)", "(Outside extra-argument)", "(Outside constructor)",
            "(Outside open)", "Rejected", "(Outside open)", "(Needs 3 (vectors::Vec Nat zero))",
            "Checked", "(Outside sketch)", "(Outside sketch)", "Checked",
            "(By lists::cons (Use (lists::cons Nat zero (lists::nil Nat))) (By lists::nil))",
            "(By vectors::Cons (Use zero) (By vectors::Nil))",
            args=("--quiet",))

    # A sketch can outlive a position proof. It must reconstruct the
    # new proof, not publish the old term under the new type.
    for n in range(1, 6):
        tails = ["(nil Nat)"]
        for _ in range(n):
            tails.insert(0, f"(cons Nat zero {tails[0]})")
        text = """!(import-as! &self mathematics math)
!(import! &self sketch)
!(import! &self lists (cons nil))
!(import! &self occurs (first-at Occurs past-one))
!(bind! &m (math:freeze))
(= (round-trip $t $recipe $p)
   (case (sketch:check &m $t $recipe)
     (((Judged $sig (type:check $x $y) (Checked $z))
        (let (Described $other $out) (sketch:describe &m $t $x)
           (and (== $x $p) (and (== $z $t) (== $out $recipe)))))
      ($bad $bad))))
"""
        target = f"(Occurs Nat zero {tails[0]})"
        recipe = "(By first-at)"
        for i in range(n):
            term = f"(first-at Nat zero {tails[i+1]})"
            for j in reversed(range(i)):
                term = f"(past-one Nat zero zero {tails[j+1]} {term})"
            text += f"!(round-trip (quote {target}) (quote {recipe}) (quote {term}))\n"
            recipe = f"(By past-one {recipe})"
        text += f"!(sketch:check &m (quote {target}) (quote {recipe}))"
        r.check(text, *(["True"] * n), "(Outside conclusion)", args=("--quiet",))
