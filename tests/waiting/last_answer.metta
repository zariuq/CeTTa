; What follows from the last answer of a firing takes the place of the firing.  It counts,
; fails, is undone and is taken once as if it stood within it, and whoever can answer once
; more still does.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (transform &q (take $x) $x))) ($left (sort-atom $rest))
          ($rules (collapse (transform (waiting &q) (take $x) gone))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (put $atoms) (let $a (collapse (let $x (superpose $atoms) (add-atom &q $x))) ()))
(= (odd $n) (if (== (% $n 2) 1) (odd-one $n) (superpose ())))
(= (two-ways $x) (one-way $x))
(= (two-ways $x) (other-way $x))
(= (take-one) (await (transform &q (take (n $x)) (took $x))))

; the answer goes to who asked, and may be nothing or several
!(put ((n 1)))
!(println! (one (collapse (let $r (take-one) (got $r)))))
!(put ((n 2)))
!(println! (none (collapse (let $r (await (transform &q (take (n $x)) $x)) (odd $r)))))
!(put ((n 3)))
!(println! (two-parts (collapse (await (transform &q (take (n $x)) (, (left $x) (right $x)))))))
!(put ((n 4)))
!(println! (two-answers (collapse (await (transform &q (take (n $x)) (two-ways $x))))))
!(put ((n 5)))
!(println! (made-and-said (collapse (await (transform &q (take (n $x)) (let $_ (add-atom &out (saw $x)) (saw $x)))))))
!(show answered)

; who stands around it goes on, each time with another atom or as one who waits
!(put ((n 1)))
!(println! (around (collapse (let $i (superpose (a b)) (let $r (take-one) ($i $r))))))
!(show one-waits)
!(put ((n 1) (n 1)))
!(println! (both (collapse (let $i (superpose (a b)) (let $r (take-one) ($i $r))))))
!(show nobody-waits)

; a firing within what follows from another, now and later
!(put ((n 1) (m 2)))
!(println! (nested (collapse (await (transform &q (take (n $x))
     (await (transform &q (take (m $y)) (sum $x $y))))))))
!(put ((n 3)))
!(println! (then-waits (collapse (let $r (await (transform &q (take (n $x))
     (await (transform &q (take (m $y)) (add-atom &out (sum $x $y)))))) (now $r)))))
!(add-atom &q (m 4))
!(show later)

; one firing now, or else: once, however many could
!(put ((n 1) (n 1)))
!(println! (chosen (collapse (choose (transform &q (take (never $x)) $x) (transform &q (n $x) (read $x))))))
!(println! (chosen-parts (collapse (choose (transform &q (n $x) (, (read $x) (two-ways $x)))))))
!(println! (or-else (collapse (else (transform &q (take (m $x)) $x) (none-there)))))
!(println! (not-else (collapse (else (transform &q (take (n $x)) (took $x)) (none-there)))))
!(show choices)

; a transform by itself can fire again after what follows from it, even on what that has made
!(put ((n 1) (n 1)))
!(println! (all (collapse (transform &q (take (n $x)) (took $x)))))
!(put ((n 1)))
!(println! (goes-on (collapse (transform &q (take (n $x))
     (if (< $x 4) (let* (($y (+ $x 1)) ($_ (add-atom &q (n $y)))) (step $x)) (end $x))))))
!(show all-taken)
