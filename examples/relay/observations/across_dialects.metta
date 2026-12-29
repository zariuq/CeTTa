; Ordinary Relay, PeTTa extended and HE extended read this same file.
!(import! &self (library article))
!(import! &self (library checker))

; Ask for a proof about the application itself, then check it.
!(let (Certified $page $claim)
      (article:derive Dependent (App (fn x Nat (succ x)) zero) 3 60000)
   (checker:check $page $claim 250000))

; The same function expects a natural number.
!(article:derive Dependent (App (fn x Nat (succ x)) True) 3 60000)

; Send the proof alone. Renaming A and x preserves the judgment.
; Changing which variable is used in Refl changes it.
!(let* (((Certified $page (has $proof $term $type))
         (article:derive Dependent (fn A (Sort 0) (fn x A (Refl x))) 3 60000))
        ((Inferred $where (has $again $body $ty))
         (checker:infer $page (has $proof) 250000))
        ($same (checker:check $where (has $again (fn B (Sort 0) (fn y B (Refl y))) $ty) 250000))
        ($changed (checker:check $where (has $again (fn B (Sort 0) (fn y B (Refl B))) $ty) 250000))
        ($later (checker:infer $page (has $proof) 10)))
    (Result (Has $body $ty) $same $changed $later))
