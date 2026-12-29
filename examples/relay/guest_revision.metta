; The runner supplies the two compiled guest images &sampling and &sharing.
; Replay a derivation under an edit, then derive the old claim afresh.
!(import! &self theory)
(= (guest:replay $name $views $goal $proof)
   (case (theory:review-in (GuestRules $name) $views $goal $proof 5000000 Check)
     (((Checked (GuestRules $who)) (Checked $who)) ($bad $bad))))

(= (guest:review $claim)
   (let* (($goal (theory:goal $claim))
          ((Evidence $from $q $proof $fields)
             (theory:inquire (GuestRules Sampling) &sampling $goal Explain 5000000)))
      (Review (guest:replay Sampling &sampling $goal $proof)
              (guest:replay Sharing &sharing $goal $proof)
              (theory:inquire Sharing &sharing $goal Check 5000000))))

(= (coin) (quote (Choose (Return zero) (Return (succ zero)))))
(= (twice) (quote (Demand (fn x (Demand (fn y (Give (Pair x y))))))))
(= (paused)
   (quote (AskFor zero (fn x
      (Consult (Choose (Return x) (Return (succ x)))
               (Demand (fn i (Demand (fn j (Give (Pair i j)))))))))))
(= (waiting)
   (quote (Wait zero (fn z
      (Consult (Choose (Return z) (Return (succ z)))
               (Demand (fn a (Demand (fn b (Give (Pair a b)))))))) Start)))
(= (correlated $r)
   (quote (Both (Answer (Pair zero zero) $r)
                (Answer (Pair (succ zero) (succ zero)) $r))))
(= (fresh $r)
   (quote (Both (Both (Answer (Pair zero zero) $r)
                      (Answer (Pair zero (succ zero)) $r))
                (Both (Answer (Pair (succ zero) zero) $r)
                      (Answer (Pair (succ zero) (succ zero)) $r)))))

; Explicit policy: even the article survives.
!(guest:review (repeats (twice) zero))
!(guest:review (run EmptyTable Start (Use ByName (coin) (twice)) (fresh Start)))
; Unused operand: the conclusion survives but the default-policy step does not.
!(guest:review (run EmptyTable Start (Consult (coin) (Give zero)) (Answer zero Start)))
; Two demands: neither the article nor its four-answer conclusion survives.
!(guest:review (run EmptyTable Start (Consult (coin) (twice)) (fresh Start)))
; Waiting has not yet read the default. This proof survives too.
!(guest:review (run EmptyTable Start (paused) (waiting)))

; Once we answer, identical source and waiting state have different futures.
(= (guest:wake $result)
   (let $g (theory:goal (revisit EmptyTable (paused) (waiting)
                                 (Bind zero zero EmptyTable) $result))
      (Wake (theory:inquire Sampling &sampling $g Check 5000000)
            (theory:inquire Sharing &sharing $g Check 5000000))))
!(guest:wake (fresh (Read zero zero Start)))
!(guest:wake (correlated (Read zero zero Start)))
