; Two languages agree on a value. Can its derivation travel between them?
; Supply langdef/definitions/Relay.module as the document named source.
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &path (let (Book $use) &book
    ($use (Route shared "Ordinary" ((Common "ArgumentFirst"))))))

!(let (RouteReady $label $start $a ((Leg $kind $end $b $moves)) $send) &path
  (Route $label $start $kind $end
     (filter-atom $moves $x (== (car-atom $x) Missing))))

(= (compare-at (Program $program))
   (let* (((RouteReady $label $start $a ((Leg $kind $end $b $moves)) $send) &path)
          ($q (quote (Query Infer (run EmptyTable Start $program) 600000)))
          ((Inferred $left $claim $proof) ($send (quote (At $start $q))))
          ((Inferred $right $next $second) ($send (quote (At $end $q))))
          ($answer (index-atom $claim 4))
          ($cross ($send (quote (Carry $claim $proof 600000)))))
     (case $cross
       (((Delivered $dest $result $evidence)
         (let $review ($send (quote (At $end (Query (Replay $evidence) $next 600000))))
           (Arrived $answer (== $claim $next) (== $result $next)
                    (and (== $left $a) (and (== $right $b) (== $dest $b)))
                    (== $review (Checked $b)))))
        ($blocked (Stayed $answer (== $claim $next) $blocked))))))

; Sharing one choice keeps the two diagonal pairs. A nested pattern
; uses a bound variable in its answer. Both proofs use common rules.
!(compare-at (guest:program (quote (let $v (amb zero (succ zero)) (Pair $v $v)))))
!(compare-at (guest:program (quote (case (Pair (succ zero) True)
   (((Pair (succ $i) True) $i) ($miss False))))))

; The two answers still agree, but this proof used EvaluateCall.
!(compare-at (guest:program (quote (App (fn x x) zero))))

; Altering the answer fails at the sender. Zero fuel leaves the request pending.
!(let* (((RouteReady $label $start $id $steps $send) &path)
        ((Inferred $key $goal $proof)
          ($send (At "Ordinary" (Query Infer (run EmptyTable Start (Return zero)) 600000))))
        ($wrong (quote (run EmptyTable Start (Return zero) (Answer (succ zero) Start)))))
   (Controls ($send (quote (Carry $wrong $proof 600000)))
             ($send (quote (Carry $goal $proof 0)))
             ($send (At "Sampling" Ports))))
