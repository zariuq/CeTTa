; Finite positive justifications. Distinct choice occurrences have
; distinct derivations; premises within one support are idempotent.
!(import! &self relay (answers))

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
(= (ev:closed $x)
   (case (scope:generalize $x) (((Contextual 0 $term) True) ($open False))))
(= (ev:formed $proof)
   (if (ev:closed $proof) (ev:shape $proof) False))
(= (ev:shape $proof)
   (case $proof
     (((Given $id) True)
      ((Via $edge $p) (ev:shape $p))
      ((Either $p $q) (and (ev:shape $p) (ev:shape $q)))
      ((Both $p $q) (and (ev:shape $p) (ev:shape $q)))
      ($else False))))

; Only the Boolean observer may stop at the first successful choice.
; A leaf reader is supplied by the interpretation, not by the input.
(= (ev:test $leaf $context $p)
   (case $p
     (((Both $a $b)
        (if (ev:test $leaf $context $a) (ev:test $leaf $context $b) False))
      ((Either $a $b)
        (if (ev:test $leaf $context $a) True (ev:test $leaf $context $b)))
      ($atom ($leaf $context $atom)))))
(= (ev:available $live $p)
   (case $p
     (((Given $id) (ev:has $live $id))
      ((Via $edge $q)
        (if (ev:has $live $edge) (ev:test ev:available $live $q) False)))))
(= (ev:ways $proof $live)
   (case $proof
     (((Given $id) (if (ev:has $live $id) 1 0))
      ((Via $edge $p) (if (ev:has $live $edge) (ev:ways $p $live) 0))
      ((Either $p $q) (+ (ev:ways $p $live) (ev:ways $q $live)))
      ((Both $p $q) (* (ev:ways $p $live) (ev:ways $q $live))))))
(= (ev:cut $proof $live)
   (if (== (get-metatype $live) Expression)
      (and (ev:formed $proof) (ev:closed $live)) False))

; Zero is about this finite derivation family at this cut; the
; negated conclusion does not follow. A partial grammar is not closed.
(= (ev:count $proof $live)
   (if (ev:cut $proof $live) (ev:ways $proof $live) Unknown))
(= (ev:holds $proof $live)
   (if (ev:cut $proof $live) (ev:test ev:available $live $proof) Unknown))
(= (ev:support $proof)
   (let (Proof $p $s) (ev:derive $proof) $s))
(= (ev:minimal $proof) (if (ev:formed $proof) (ev:reduce $proof) Unknown))
(= (ev:reduce $proof)
   (ev:minima (answers (quote (ev:support $proof)))))
(= (ev:minima $all)
   (let $unique (foldl-atom $all () $acc $s (ev:insert $acc $s))
     (filter-atom $unique $s
       (foldl-atom $unique True $keep $t
          (and $keep (or (== $s $t) (not (ev:subset $t $s))))))))

; Source identifiers include those occurring only on redundant paths.
(= (ev:tokens (Given $id)) (cons-atom $id ()))
(= (ev:tokens (Via $id $p)) (ev:insert (ev:tokens $p) $id))
(= (ev:tokens (Either $p $q)) (ev:union (ev:tokens $p) (ev:tokens $q)))
(= (ev:tokens (Both $p $q)) (ev:union (ev:tokens $p) (ev:tokens $q)))

; Keep only inclusion minima between requirements. Adding a token
; can make two previously incomparable sets comparable. Counting or
; listing proofs still uses the original tree, including every copy.
(= (ev:extend $basis (Given $id) $live)
   (if (ev:has $live $id)
      (ev:minima (map-atom $basis $s (ev:union $s (cons-atom $id ()))))
      ()))
(= (ev:extend $basis (Via $id $p) $live)
   (ev:extend $basis (Both (Given $id) $p) $live))
(= (ev:extend $basis (Both $p $q) $live)
   (let $left (ev:extend $basis $p $live)
     (if (== $left ()) () (ev:extend $left $q $live))))
(= (ev:extend $basis (Either $p $q) $live)
   (ev:combine $basis (quote ($p $q)) $live))
(= (ev:combine $basis $alternatives $live)
   (foldl-atom $alternatives () $found $p
     (ev:minima (ev:union $found (ev:extend $basis $p $live)))))

; A distribution is over complete joint availability states. Count
; a live state once, even when several proofs hold in it.
(= (ev:mass $proof $states)
   (if (and (ev:formed $proof)
            (and (ev:closed $states) (== (get-metatype $states) Expression)))
       (foldl-atom $states 0 $total $row
         (case $row
           (((Weight $n $live)
             (if (or (== $total Unknown) (not (== (get-metatype $live) Expression))) Unknown
               (if (and (== (get-metatype $n) Grounded) (== (type:infer $n) (Typed Number)))
                 (if (>= $n 0) (if (ev:test ev:available $live $proof) (+ $total $n) $total)
                     Unknown) Unknown)))
            ($bad Unknown))))
       Unknown))

; The ledger records identities. Its projection forgets neither which
; observation was withdrawn nor which derivation was selected.
(= (ev:assert $space $id $claim)
   (ev:assert-from $space $id $claim (quote (,))))
(= (ev:assert-from $space $id $claim $source)
   (count (transform:commit-one $space
     (, $source (absent (Live $id $prior)) (absent (Withdrawn $id $old)))
     (Live $id $claim))))

; Spend the selected mail only if its ID is still fresh in the ledger.
; A failed claim keeps the head for inspection by the queue owner.
(= (ev:receive $space $q)
   (if (or (== $space $q) (not (== (get-type $q) (Typed (Space queue)))))
     InvalidSource
     (if (== (space-len $q) 0) Idle
       (let $item (space:queue:peek $q)
         (if (ev:closed $item)
           (case $item
             (((QueuedObs $id $claim)
               (let $n (ev:assert-from $space $id $claim (quote (take $q $item)))
                 (RecordedFromQueue $id $claim $n)))
              ($other InvalidObservation)))
           InvalidObservation)))))
(= (ev:withdraw $space $id)
   (count (transform:commit-one $space (take (Live $id $prior)) (Withdrawn $id $prior))))
(= (ev:visible $space) (match $space (Live $id $claim) $id))
(= (ev:live $space) (answers (quote (ev:visible $space))))
(= (ev:explain $space $proof)
   (if (ev:formed $proof)
       (let $live (ev:live $space) (answers (quote (ev:survives $proof $live))))
       Unknown))
