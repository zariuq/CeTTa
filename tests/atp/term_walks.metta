; Laws of the walks the given-clause prover makes over terms whose symbols
; come from the problem: get-metatype, decons-atom and a destructuring let,
; against the same walks by pattern equations.  Each law prints one
; (pass NAME) or (fail NAME); the gate counts passes.

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

; Symbols and variables of a term, by taking it apart.
(= (size $t)
   (if (== (get-metatype $t) Expression)
       (if (== $t ()) 0 (let ($h $r) (decons-atom $t) (+ (size $h) (size $r))))
       1))
; The same over f-chains, by pattern equations.
(= (depth (f $x)) (+ 1 (depth $x)))
(= (depth a) 1)
; The subterm at the bottom of an f-chain, by taking it apart.
(= (bottom $t)
   (if (== (get-metatype $t) Expression)
       (let ($h $r) (decons-atom $t)
         (let ($x $rest) (decons-atom $r) (bottom $x)))
       $t))

!(law walk-counts (== (size (f (f (f (f (f a)))))) 6))
!(law walk-equals-patterns (== (size (f (f (f (f (f (f (f a)))))))) (depth (f (f (f (f (f (f (f a))))))))))
!(law walk-not-off-by-one (if (== (size (f (f a))) 4) False True))
!(law walk-wide (== (size (g a (h b c) (k (k d)) e)) 9))
!(law walk-variable-leaf (== (size (f (f $x))) 3))
!(law walk-bottom (== (bottom (f (f (f (f c))))) c))
; The same function called many times over one term: each answer the same.
!(law walk-repeated
   (== (collapse (let $n (superpose (1 2 3)) (size (f (f (f (f a))))))) (5 5 5)))

; HE's call-return marker held inside data stays data.
(= (keep $x) $x)
!(law marker-in-data (== (keep (Wrap NotReducible)) (Wrap NotReducible)))
!(law marker-counted (== (size (Wrap NotReducible (f a))) 4))

; A function whose answer is the marker NotReducible.  Each dialect reads it
; once, in (keep NotReducible): HE leaves the call standing (the marker says
; no equation reduced it), PeTTa answers the symbol.  Every other way of
; reaching such an answer must be read the same way, however its argument
; was built: written, taken from a space, or deep in a pattern.  A compiled
; route that returns the marker as a value where HE keeps the call breaks it.
(= (unwrap (Wrap $x)) $x)
(= (deep (A (B (C $x)))) $x)
(= (pick-second (P $a $b)) $b)
(stored (Wrap NotReducible))
(= (call-stands) (let $answer (keep NotReducible) (== (get-metatype $answer) Expression)))
; The answer of a call whose function answered the marker: the call itself
; (headed by HEAD) where the dialect keeps calls standing, else the symbol.
(= (marker-answer $answer $head)
   (if (call-stands)
       (if (== (get-metatype $answer) Expression) (== (car-atom $answer) $head) False)
       (== $answer NotReducible)))
!(law marker-unwrap (let $r (unwrap (Wrap NotReducible)) (marker-answer $r unwrap)))
!(law marker-second-field (let $r (pick-second (P a NotReducible)) (marker-answer $r pick-second)))
!(law marker-deep-pattern (let $r (deep (A (B (C NotReducible)))) (marker-answer $r deep)))
!(law marker-from-a-space
   (== (collapse (match &self (stored $w) (let $r (unwrap $w) (marker-answer $r unwrap))))
       (True)))
!(law marker-let-bound (let $w (Wrap NotReducible) (let $r (unwrap $w) (marker-answer $r unwrap))))

; A call answered before an equation exists is answered anew after one is added.
!(law program-change
   (let $before (size (g 1))
     (let $u (add-atom &self (= (g 1) a))
       (let $after (size (g 1))
         (and (== $before 2) (== $after 1))))))

; The return marker Empty held in data.  Each dialect reads it once, in
; (keep (Wrap Empty)): HE drops an application with an Empty field (no
; answer), PeTTa keeps the symbol.  Every route that brings such data to a
; call must be read the same way; a symbol that is no marker is data.
(stored-empty (Wrap Empty))
(= (drops-empty) (== (collapse (keep (Wrap Empty))) ()))
(= (empty-answers $answers)
   (if (drops-empty) (== $answers ()) (== $answers (Empty))))
!(law empty-unwrap (empty-answers (collapse (unwrap (Wrap Empty)))))
!(law empty-second-field (empty-answers (collapse (pick-second (P a Empty)))))
!(law empty-deep-pattern (empty-answers (collapse (deep (A (B (C Empty)))))))
!(law empty-from-a-space (empty-answers (collapse (match &self (stored-empty $w) (unwrap $w)))))
!(law empty-let-bound (empty-answers (collapse (let $w (Wrap Empty) (unwrap $w)))))
; Negative: names that are not markers pass through every route as data.
!(law not-a-marker-unwrap (== (collapse (unwrap (Wrap Emptiness))) (Emptiness)))
!(law not-a-marker-deep (== (collapse (deep (A (B (C NotReducibleX))))) (NotReducibleX)))
!(law not-a-marker-second (== (collapse (pick-second (P a EmptySet))) (EmptySet)))
