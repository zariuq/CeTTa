!(import! &self lists (cons List nil onto plain reversals-agree))

; The argument order is type, list, then (for onto) accumulator.
(= (xs) (quote (cons Nat zero (cons Nat (succ zero) (nil Nat)))))
!(let $l (xs) (type:normal (Ref plain Nat $l)))
!(let $l (xs) (type:normal (Ref onto Nat $l (nil Nat))))
!(let $l (xs) (type:normal (Ref reversals-agree Nat $l)))

; The two functions are propositionally related, not convertible
; at a variable input.
!(case (type:equal (Pi l (List Nat) (List Nat))
         (Ref plain Nat) (fn l (Ref onto Nat l (nil Nat))))
   (((Rejected $reason $question) (Intensional $reason))
    ($other $other)))
