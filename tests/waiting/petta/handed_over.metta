; What a variable holds is a value, in the code of a transform as in the body of a function:
; naming it doesn't run it.  A letter from a stranger can be handed on, stored and answered,
; whatever is written in it.  It means the same when the transform fires at once, when it fires
; later, and in between, while it waits as an atom in a space.
!(import! &self (library waiting))
!(bind! &s (new-space))
(= (boom) (let $_ (println! BOOM) bang))
(= (wrap $x) (wrapped $x))
(= (by-itself $n $v) (println! (as-a-function (wrap (+ $n 1)) $v)))
!(by-itself 1 (quote (boom)))

; the atom comes first, and then the transform first
(= (once-only $v) (await (transform &s (take (go $n)) (println! (fires (wrap (+ $n 1)) $v)))))
!(add-atom &s (go 1))
!(once-only (quote (boom)))
!(once-only (quote (boom)))
!(add-atom &s (go 2))

(= (always $v) (whenever (transform &s (take (go $n)) (println! (each-time (wrap $n) $v)))))
!(always (quote (boom)))
!(add-atom &s (go 3))
!(add-atom &s (go 4))
!(println! (ends (size-atom (collapse (transform (waiting &s) (take $waits) $waits)))))

(= (one-of $v)
   (await (choose (transform &s (take (stop)) (println! stopped))
                  (transform &s (take (go $n)) (println! (chosen (wrap $n) $v))))))
!(one-of (quote (boom)))
!(add-atom &s (go 5))
(= (found-or-not $v) (else (transform &s (take (go $n)) (println! (found $n $v))) (println! (nobody (wrap 6) $v))))
!(found-or-not (quote (boom)))
!(add-atom &s (go 6))
!(found-or-not (quote (boom)))
(= (beside $v) (par (println! (process (wrap 7) $v))))
!(beside (quote (boom)))

; in a question
(= (asked $v)
   (await (transform &s (, (take (go $n)) (let $x (pair (wrap $n) $v))) (println! (with $x)))))
!(asked (quote (boom)))
!(add-atom &s (go 8))

; in a function that is written in the code
(= (inside $v) (await (transform &s (take (go $n)) (println! ((|-> ($z) (lambda $z $v)) $n)))))
!(inside (quote (boom)))
!(add-atom &s (go 8))

; (eval $v) says that it shall run
(= (runs $v) (await (transform &s (take (go $n)) (println! (evaluated $n (eval $v))))))
!(runs (quote (boom)))
!(add-atom &s (go 9))

; what is matched is a value, too, and so is one that is made of both
(= (both $v) (await (transform &s (take (go $m)) (let $w (pair $m $v) (println! (made (wrap $w) $m))))))
!(both (quote (boom)))
!(add-atom &s (go (boom)))

; a value may have variables of its own, one of them twice
(= (shares $v)
   (await (transform &s (take (go $n))
      (let (pr $x $y $z $rest) $v (println! (shared (== $x $y) (== $x $z) $rest))))))
!(shares (quote (pr $a $a $b (boom))))
!(add-atom &s (go 10))

; one that waits is found, read, taken out and put back as any atom, and fires as before
!(once-only (quote (boom)))
!(println! (waits (collapse (match (waiting &s) (await (transform $where (take $what) $code)) (for $what)))))
!(let ($waits) (collapse (transform (waiting &s) (take $w) $w))
   (progn (println! (left (size-atom (collapse (match (waiting &s) $any $any)))))
          (add-atom (waiting &s) $waits)))
!(add-atom &s (go 11))
