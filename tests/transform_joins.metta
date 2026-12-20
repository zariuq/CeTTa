; A join of two patterns on one key answers once for each pair of copies that
; share the key, and for no other.  The answers are collected, and routed into
; a space, from a space small enough to be read whole and from one with forty
; more atoms.
!(import! &self (library lib_transform))
!(bind! &small (new-space))
!(bind! &large (new-space))

(= (clutter $s $n)
   (if (== $n 0) done (let $_ (add-atom $s (right (far $n))) (clutter $s (- $n 1)))))
(= (put $atom) (let $s (superpose (&small &large)) (add-atom $s $atom)))
(= (show $label)
   (let* (($s (superpose (&small &large))) ($d (new-space))
          ($met (collapse (transform $s (, (left $x) (right $x)) (meet $x))))
          ($counts (collapse (transform $s (, (left $x) (right $x)) (meet $x) $d)))
          ($routed (collapse (match $d $atom $atom))))
     (println! ($label $met $routed))))

!(clutter &large 40)
!(put (left 1))
!(put (left 2))
!(put (right 3))
!(show disjoint)
!(put (right 2))
!(show one-shared-key)
!(put (left 2))
!(put (right 2))
!(put (right 2))
!(show two-copies-by-three)
!(put (ticket))
!(let $s (superpose (&small &large))
   (transform $s (, (take (ticket)) (take (right 2))) taken))
!(show one-of-the-three-taken)

; One call is one round.  It meets the pairs its space held when the call
; began, whatever is written meanwhile, and a pair fires while its atoms are
; there.  Each line is printed for a space small enough to be read whole and
; for one with forty more atoms.
(= (holding $atoms $n)
   (let* (($s (new-space)) ($a (collapse (let $x (superpose $atoms) (add-atom $s $x)))) ($c (clutter $s $n))) $s))

; The call's own answers write.  Only 8 and 9 have a partner at first.  Each
; line gives the pairs met and, last, those that are no pair of 8 or of 9.
; Where a firing takes every partner away, either of the two may be the first.
(= (nothing $s) ())
(= (an-unrelated-atom $s) (add-atom $s (other)))
(= (the-partners-missing $s) (collapse (let $k (superpose (5 6 7)) (add-atom $s (right $k)))))
(= (the-partners-again $s)
   (collapse (let $k (superpose (8 9)) (let $_ (remove-atom $s (right $k)) (add-atom $s (right $k))))))
(= (the-partners-away $s) (collapse (let $k (superpose (8 9)) (remove-atom $s (right $k)))))
(= (pairs-while $writes)
   (let* (($s (holding ((left 8) (left 5) (left 6) (left 7) (left 9) (right 8) (right 9)) (superpose (0 40))))
          ($met (collapse (transform $s (, (left $x) (right $x)) (let $_ ($writes $s) (meet $x))))))
     (println! (pairs while it writes $writes (size-atom $met)
                (subtraction-atom $met ((meet 8) (meet 9)))))))
!(pairs-while nothing)
!(pairs-while an-unrelated-atom)
!(pairs-while the-partners-missing)
!(pairs-while the-partners-again)
!(pairs-while the-partners-away)

; The firings write, into the space itself or into another: the token moves one
; step and not to the end of its path; three readers use the one tool where
; each puts it back; one of the three gets the one ticket.
(= (round $name $into $atoms $sources $make $seen)
   (let* (($s (holding $atoms (superpose (0 40)))) ($d (if (== $into itself) $s (new-space)))
          ($fired (collapse (transform $s $sources $make $d)))
          ($here (collapse (match $s $seen $seen))) ($made (collapse (match $d $make $make))))
     (println! ($name into $into (size-atom $fired) left $here made $made))))
(= (path-and-token) ((path 1 2) (path 2 3) (path 3 4) (path 4 5) (at 1)))
(= (three-readers $thing) ((reader x) (reader y) (reader z) $thing))
!(round step itself (path-and-token) (, (path $x $y) (take (at $x))) (at $y) (at $z))
!(round step another (path-and-token) (, (path $x $y) (take (at $x))) (at $y) (at $z))
!(round tool itself (three-readers (tool)) (, (reader $r) (take (tool))) (tool) (tool))
!(round tool another (three-readers (tool)) (, (reader $r) (take (tool))) (tool) (tool))
!(round ticket itself (three-readers (ticket)) (, (reader $r) (take (ticket))) (admitted) (ticket))
!(round ticket another (three-readers (ticket)) (, (reader $r) (take (ticket))) (admitted) (ticket))

; An equation for a name of the program's own leaves transform as it is.
(= joined-constant 7)
!(show after-an-equation-for-a-symbol)
