!(include "../../examples/relay/queens_checked.metta")

; Each hand names a different occurrence of the very same column.
!(bind! &two (cons Nat 1 (cons Nat 1 (lists::nil Nat))))
!(bind! &a (route &two nil (cell 1 nil) (0)))
!(bind! &b (route &two nil (cell 1 nil) (1)))
(= (chosen-slot (put-row $cols $k $q $start $end $pos $ok $rest))
   (type:normal (Ref position-of Nat $q $cols $pos)))
!(let* (($cs &two) ($p &a) ($q &b))
   (Paths (judge-route $cs 1 nil (cell 1 nil) $p)
          (judge-route $cs 1 nil (cell 1 nil) $q) (== $p $q)))
!(chosen-slot &a)
!(chosen-slot &b)
!(let $p &b (judge-route (columns 1) 1 nil (cell 1 nil) $p))

; A proof about one legal answer cannot stand in for the other.
!(bind! &left (cell 3 (cell 1 (cell 4 (cell 2 nil)))))
!(bind! &right (cell 2 (cell 4 (cell 1 (cell 3 nil)))))
!(bind! &proof (route (columns 4) nil &left (positions 4 &left ())))
!(let* (($p &proof) ($cs (columns 4)) ($l &left) ($r &right))
   (Check (judge-route $cs 4 nil $l $p) (judge-route $cs 4 nil $r $p)
          (judge-route $cs 3 nil $l $p) (judge-route $cs 4 (cell 2 nil) $l $p)))

; Same column, either diagonal and a gap in the wrong direction.
!(Clashes (review 2 (cell 1 (cell 1 nil)))
          (review 2 (cell 2 (cell 1 nil)))
          (review 2 (cell 1 (cell 2 nil)))
          (car-atom (type:check (after-col 1 1) (Apart 1 3))))
!(Bounds (review 1 (cell 0 nil)) (review 1 (cell 2 nil)))
!(let* (($cs (columns 3)) ($start (cell 1 nil)) ($end (cell 3 $start)))
   (Extension (judge-route $cs 1 $start $end (route $cs $start $end (0)))
              (judge-route $cs 1 $start $end (route $cs $start $end (1)))))

; A rejected duplicate can disappear from the final board set while
; requiring its own wake. Leave the first column's guard unanswered.
(= (offer-once) 1)
(= (offer-once) 3)
(= (offer-twice) 1)
(= (offer-twice) 1)
(= (offer-twice) 3)
(= (next-row $offer $missing)
   (let $q ($offer)
     (if (if (== $q 1) $missing (safe $q 1 (cell 1 nil)))
         (cell $q (cell 1 nil)) (empty))))
(= (observe-row $offer)
   (let* (($job (search (next-row $offer $guard)))
          ($first (take $job 4))
          ($open (size-atom (work:obligations $job)))
          ($woken (work:input $job $guard (safe 1 1 (cell 1 nil))))
          ($last (take $job 4)))
     (Row $first (Open $open) (Woken $woken) $last)))
!(observe-row offer-once)
!(observe-row offer-twice)

; The same two columns, offered in the opposite order, change a first page.
(= (offer-reverse) 3)
(= (offer-reverse) 1)
(= (one-row $offer)
   (let $q ($offer) (if (safe $q 1 nil) (cell $q nil) (empty))))
!(take (search (one-row offer-once)) 1)
!(take (search (one-row offer-reverse)) 1)

; Ask again after two equal choices. Preserve both answers.
(= (pick 1) 1)
!(checked-queens 1)
