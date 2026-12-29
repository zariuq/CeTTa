; Repeatedly double a function, then either observe its result or
; discard it. Each field of the output pair contains a separate call.
!(import! &self system)

(= (iterate-function $depth)
   (if (== $depth 0) (quote (fn x Nat (succ x)))
     (let $f (iterate-function (- $depth 1))
       (quote (App (fn f (Pi n Nat Nat) (fn x Nat (App f (App f x)))) $f)))))

(= (observations $depth $width $observer)
   (if (== $width 0) zero
     (let* (($fn (iterate-function $depth))
            ($rest (observations $depth (- $width 1) $observer)))
       (quote (Pair (App $observer (App $fn zero)) $rest)))))

(= (normalize $depth $width $observer)
   (let $term (observations $depth $width $observer)
      (type:normal $term)))

!(case (system:args)
   (((tiny) (normalize 2 1 (quote (fn x Nat x))))
    ((demand) (normalize 14 1 (quote (fn x Nat x))))
    ((discard) (normalize 15 8 (quote (fn x Nat zero))))
    ($other (Usage tiny demand discard))))
