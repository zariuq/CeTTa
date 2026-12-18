; Order and multiplicity are different observations. This policy
; reports both, without assigning anyone a global utility.
(= (care:observe $events)
   (if (== (get-metatype $events) Expression)
      (let (Seen $prev $adj $n $ok)
        (foldl-atom $events (Seen False False 0 True) (Seen $last $pair $count $valid) $event
           (let $pain (== $event Pain)
             (Seen $pain (or $pair (and $last $pain))
                  (if $pain (+ $count 1) $count)
                  (and $valid (or $pain (or (== $event Joy) (== $event Neutral)))))))
        (if $ok (Signal $adj (>= $n 2) $n) Unknown))
      Unknown))

; A finite policy for a declared affected set. A person's state is
; (At name continuity value options unresolved). Options and problems
; are sets of labels; later options must include all the earlier ones.
; Each person supplies a nonempty menu of acceptable choices.
; An acceptable change need not choose between incomparable values.
(= (care:member $x $xs)
   (foldl-atom $xs False $ok $y (or $ok (== $x $y))))
(= (care:subset $xs $ys)
   (foldl-atom $xs True $ok $x (and $ok (care:member $x $ys))))
(= (care:symbols $xs)
   (if (== (get-metatype $xs) Expression)
      (foldl-atom $xs True $ok $x (and $ok (== (get-metatype $x) Symbol)))
      False))
(= (care:state $x)
   (case $x
     (((At $id $line $value $opts $needs)
       (and (care:symbols ($id $line $value))
            (and (not (== $opts ())) (and (care:symbols $opts) (care:symbols $needs)))))
      ($other False))))
(= (care:compare $source $target)
   (case $target
     ((Gone LostSubject)
      ($dest
        (if (and (care:state $source) (care:state $dest))
          (let* (((At $i $p $v $options $needs) $source)
                 ((At $j $q $w $choices $open) $dest))
            (if (not (and (== $i $j) (== $p $q))) LostSubject
              (if (not (== $v $w)) ChangedValue
                (if (not (care:subset $options $choices)) LostChoice
                  (if (not (care:subset $open $needs)) NewProblem
                    (if (care:subset $needs $open) Preserved Improved))))))
          Malformed)))))

(= (care:assess $rows)
    (if (== (get-metatype $rows) Expression)
      (case (foldl-atom $rows (Scan () False) $s $row (care:inspect $s $row))
         (((Scan $seen True) Eligible)
          ((Scan $seen False) NoRepair)
          ($reason $reason)))
      Malformed))
(= (care:inspect $s $row)
   (case $s
    (((Scan $seen $better)
       (case $row
        (((Change $before $after)
           (let $diff (care:compare $before $after)
             (if (or (== $diff Improved) (== $diff Preserved))
                (let (At $id $p $v $options $needs) $before
                  (if (care:member $id $seen) DuplicateSubject
                      (Scan (cons-atom $id $seen) (or $better (== $diff Improved)))))
                $diff)))
         ($bad Malformed))))
     ($refused $refused))))

; The trusted constructor receives only public addresses. Give the
; organizer the sealed session, never the participants' private keys.
(= (care:start $rows $members)
   (case (care:assess $rows)
     ((Eligible (if (care:roster $rows $members)
                    (care:session $rows $members) (Refused InvalidRoster)))
      ($why (Refused $why)))))

(= (care:roster $rows $members)
   (let $ids (map-atom $rows (Change (At $id $p $v $o $b) $after) $id)
     (care:addressed $ids $members)))

(= (care:addressed $ids $members)
   (if (== (get-metatype $members) Expression)
      (case (foldl-atom $members (Register () ()) $r $m (care:register $r $m))
         (((Register $seen $addresses)
            (and (care:subset $ids $seen) (care:subset $seen $ids)))
          ($bad False)))
      False))
(= (care:register $r $m)
    (case ($r $m)
       ((((Register $names $addresses) (To $id $where))
           (if (and (== (get-metatype $id) Symbol) (mail:address? $where))
              (if (or (care:member $id $names) (care:member $where $addresses))
                  Invalid
                  (Register (cons-atom $id $names) (cons-atom $where $addresses)))
              Invalid))
        ($bad Invalid))))

(= (care:session $rows $members)
   (let* (($facts (foldl-atom $rows (quote ((Waiting))) $s (Change $before $after)
                         (let (At $id $p $v $o $b) $before
                           (cons-atom $before (cons-atom (Invited $id) $s)))))
          ($w (world:recorded $facts))
          ($cards (map-atom $members (To $i $address)
                    (care:card $w $i $address $rows)))
          ($grant (care:delegate $w $rows))
          ($lock (world:seal $w)))
      (if (== $lock sealed) (Session $w $grant $cards) (Refused NotSealed))))

(= (care:card $w $id $address $rows)
   (let* (($approve (world:grant $w (quote (Rule (take (Invited $id)) (Agree $id)))
                             (For $address (Decision $id Yes $rows))))
          ($decline (world:grant $w (quote (Rule (take (Invited $id)) (Decline $id)))
                             (For $address (Decision $id No $rows))))
          ($withdraw (world:grant $w (quote (Rule (take (Agree $id)) (Decline $id)))
                             (For $address (Decision $id Withdraw $rows)))))
     (Card $id $approve $decline $withdraw)))

(= (care:delegate $w $rows)
    (let* (($conditions (foldl-atom $rows (quote ((take (Waiting)))) $tests (Change $before $after)
                         (let (At $id $p $v $available $err) $before
                           (cons-atom (quote (take $before))
                              (cons-atom (quote (take (Agree $id))) $tests)))))
           ($inputs (cons-atom , $conditions))
           ($outputs (cons-atom , (map-atom $rows (Change $from $to) $to))))
       (world:grant $w (quote (Rule $inputs $outputs)))))

; Only the organizer holds a Session. Offer the card to its named
; recipient and the delegate alone to the helper. A bearer may copy
; a reference but aliases still contend for the same invitation.
(= (care:delegate-of (Session $w $g $cards)) $g)
(= (care:state-of (Session $w $g $cards)) (world:facts $w))
(= (care:invite (Session $w $g $cards) $name)
   (foldl-atom $cards Unknown $acc $card
      (let (Card $id $a $b $c) $card (if (== $id $name) $card $acc))))
(= (care:issue $grant)
   (case (propose $grant)
     ((no-match NoOpportunity)
      ($proposal (commit $grant $proposal)))))
(= (care:reply $key (Card $id $approve $decline $withdraw) $reply $rows)
   (let $envelope (case $reply
              ((Yes $approve) (No $decline) (Withdraw $withdraw) ($other NoDecision)))
     (case (mail:open $key $envelope (Decision $id $reply $rows))
        ((unauthorized unauthorized)
         ($right (care:issue $right))))))
(= (care:inspect-offer $delegate)
   (case (propose $delegate)
      ((no-match NotAuthorized)
       ($p (preview $p)))))
