!(import! &self nat)
!(import! &self nat (nat-uip))
!(import! &self hedberg (decidable-uip Found local-k UIP))
; A successful check, a checked refutation, and an unanswered question.
!(nat:compare (succ zero) (succ zero))
!(nat:compare (succ (succ zero)) (succ zero))
!(nat:compare mystery zero)

; Supply the witness, use it for this family, then try two shortcuts.
!(type:infer (Ref nat-uip))
!(type:normal (Ref nat-uip (succ zero) (succ zero) (Refl (succ zero)) (Refl (succ zero))))
!(type:normal (Ref local-k Nat (Ref nat-uip) zero
    (fn p (Id (Id Nat zero zero) p (Refl zero))) (Refl (Refl zero)) (Refl zero)))
!(type:infer (Ref local-k Bool (Ref nat-uip)))
!(type:check (fn x (fn y (fn p (fn q (Refl p))))) (Ref UIP Nat))

; A propositional proof leaves conversion unchanged. A bogus decider
; claiming every pair is reflexive is rejected at its own endpoints.
!(type:equal (Pi p (Id Nat zero zero) (Pi q (Id Nat zero zero) (Id Nat zero zero)))
    (fn p (fn q p)) (fn p (fn q q)))
!(type:infer (Ref decidable-uip Nat (fn x (fn y (Found (Id Nat x y) (Refl x))))))
