; Attention with phase: routes that reach an atom out of phase cancel, unless a record separates
; them; an attention guard commits "dark" only on a complete, unrecorded, cancelling gather.

(= (gadd (G $a $b) (G $c $d)) (G (+ $a $c) (+ $b $d)))
(= (born (G $a $b)) (+ (* $a $a) (* $b $b)))

; A route is (route end amplitude): the end is the state the route leaves at the cut.
; The record-respecting readout adds amplitudes over routes with one end, and Born weights over
; different ends.
(= (sum-end $e Nil) (G 0 0))
(= (sum-end $e (Cons (route $f $z) $rest))
   (if (== $e $f) (gadd $z (sum-end $e $rest)) (sum-end $e $rest)))
(= (drop-end $e Nil) Nil)
(= (drop-end $e (Cons (route $f $z) $rest))
   (if (== $e $f) (drop-end $e $rest) (Cons (route $f $z) (drop-end $e $rest))))
(= (readout Nil) 0)
(= (readout (Cons (route $e $z) $rest))
   (+ (born (sum-end $e (Cons (route $e $z) $rest))) (readout (drop-end $e $rest))))
; Phase-blind: each route's Born weight, published separately.
(= (incoherent Nil) 0)
(= (incoherent (Cons (route $e $z) $rest)) (+ (born $z) (incoherent $rest)))
(= (all-end $e Nil) True)
(= (all-end $e (Cons (route $f $z) $rest)) (and (== $e $f) (all-end $e $rest)))
(= (one-end Nil) True)
(= (one-end (Cons (route $e $z) $rest)) (all-end $e $rest))

; Two routes to the atom, out of phase. Unrecorded: both leave the atom alone at the cut.
(= (unrecorded-routes) (Cons (route atom (G 1 0)) (Cons (route atom (G -1 0)) Nil)))
; Recorded: each route also leaves a trace of the link it used.
(= (recorded-routes) (Cons (route (atom via-a) (G 1 0)) (Cons (route (atom via-b) (G -1 0)) Nil)))
; In phase, unrecorded.
(= (aligned-routes) (Cons (route atom (G 1 0)) (Cons (route atom (G 1 0)) Nil)))

!(readout (unrecorded-routes))
!(readout (recorded-routes))
!(readout (aligned-routes))
; A phase-blind readout cannot tell dark from bright: 2, 2 and 2.
!(incoherent (unrecorded-routes))
!(incoherent (recorded-routes))
!(incoherent (aligned-routes))

; The attention guard. A gather publishes the routes with their status. Only a complete gather of
; unrecorded routes that cancel while carrying weight is dark; an incomplete gather is undecided,
; whatever its partial sum.
(= (verdict (gather incomplete $routes)) undecided)
(= (verdict (gather complete $routes))
   (if (and (one-end $routes) (and (== (readout $routes) 0) (> (incoherent $routes) 0)))
       dark
       (lit (readout $routes))))

!(verdict (gather complete (unrecorded-routes)))
!(verdict (gather complete (recorded-routes)))
!(verdict (gather complete (aligned-routes)))

; An incomplete gather whose partial routes cancel: a third route is still spreading.
!(verdict (gather incomplete (unrecorded-routes)))
!(verdict (gather complete (Cons (route atom (G 1 0)) (unrecorded-routes))))

; The commit saw the region whole; a client that inserts a route afterwards refuses it.
(= (commit $seen $now) (if (== $seen $now) (verdict $now) refused))
!(commit (gather complete (unrecorded-routes)) (gather complete (unrecorded-routes)))
!(commit (gather complete (unrecorded-routes))
         (gather complete (Cons (route atom (G 0 1)) (unrecorded-routes))))
