; Finite positive justifications. Distinct choice occurrences have
; distinct derivations; premises within one support are idempotent.
!(import! &self relay)

(= (ev:has $s $x)
   (foldl-atom $s False $ok $y (or $ok (== $x $y))))
(= (ev:insert $s $x)
   (if (ev:has $s $x) $s (cons-atom $x $s)))
(= (ev:union $s $t)
   (sort-atom (foldl-atom $t $s $acc $x (ev:insert $acc $x))))
(= (ev:subset $s $t)
   (foldl-atom $s True $ok $x (and $ok (ev:has $t $x))))

(= (ev:derive (Given $id)) (Proof (Given $id) (cons-atom $id ())))
(= (ev:derive (Via $link $body))
   (let (Proof $p $s) (ev:derive $body)
        (Proof (Via $link $p) (ev:union $s (cons-atom $link ())))))
(= (ev:derive (Either $left $right))
   (amb (ev:derive $left) (ev:derive $right)))
(= (ev:derive (Both $left $right))
   (let* (((Proof $p $s) (ev:derive $left))
          ((Proof $q $t) (ev:derive $right)))
     (Proof (Both $p $q) (ev:union $s $t))))

(= (ev:survives $proof $live)
   (let (Proof $p $s) (ev:derive $proof)
      (if (ev:subset $s $live) (Proof $p $s) (fail))))
(= (ev:formed $proof)
   (case $proof
     (((Given $id) True)
      ((Via $edge $p) (ev:formed $p))
      ((Either $p $q) (and (ev:formed $p) (ev:formed $q)))
      ((Both $p $q) (and (ev:formed $p) (ev:formed $q)))
      ($else False))))

; Zero is about this finite derivation family at this cut; the
; negated conclusion does not follow. A partial grammar is not closed.
(= (ev:count $proof $live)
   (if (ev:formed $proof) (count (reify (ev:survives $proof $live))) Unknown))
(= (ev:holds $proof $live)
   (case (ev:count $proof $live) ((Unknown Unknown) ($n (> $n 0)))))
(= (ev:support $proof)
   (let (Proof $p $s) (ev:derive $proof) $s))
(= (ev:minimal $proof) (if (ev:formed $proof) (ev:reduce $proof) Unknown))
(= (ev:reduce $proof)
   (let $all (answers (quote (ev:support $proof)))
     (let $unique (foldl-atom $all () $acc $s (ev:insert $acc $s))
       (filter-atom $unique $s
         (foldl-atom $unique True $keep $t
            (and $keep (or (== $s $t) (not (ev:subset $t $s)))))))))

; A distribution is over complete joint availability states. Count
; a live state once, even when several proofs hold in it.
(= (ev:mass $proof $states)
   (if (ev:formed $proof)
       (foldl-atom $states 0 $total (Weight $n $live)
         (if (or (== $total Unknown) (< $n 0)) Unknown
             (+ $total (if (ev:holds $proof $live) $n 0))))
       Unknown))

; The ledger records identities. Its projection forgets neither which
; observation was withdrawn nor which derivation was selected.
(= (ev:assert $space $id $claim)
   (count (transform $space (, (absent (Live $id $prior))
                               (absent (Withdrawn $id $old))) (Live $id $claim))))
(= (ev:withdraw $space $id)
   (count (transform $space (take (Live $id $prior)) (Withdrawn $id $prior))))
(= (ev:visible $space) (match $space (Live $id $claim) $id))
(= (ev:live $space) (answers (quote (ev:visible $space))))
(= (ev:explain $space $proof)
   (if (ev:formed $proof)
       (let $live (ev:live $space) (answers (quote (ev:survives $proof $live))))
       Unknown))
