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

; History-sensitive concern for indirectly affected people through a finite
; declared dependency web. Completeness and authority hold strictly within
; the declared web, states, histories, changes and objections.
;
; Programmatic laws:
;   1. Simple-path termination & completeness: every acyclic path from a
;      target resource to a person is enumerated once per edge occurrence.
;   2. Occurrence preservation vs single consent: all paths and reasons for
;      each affected person stay in the Docket, while each person receives
;      exactly one Change row and one consent Card in the sealed Session.
;   3. History sensitivity without global utility: adjacent pain (from
;      care:observe) on an affected person requires Improvement, not merely
;      Preserved, without comparing or summing incomparable person values.
;   4. No authority from review: care:review yields pure data (Recommended
;      Docket) holding no world, grant or capability.
;   5. Linear post-selection invalidation: withdrawal (care:reply Withdraw),
;      dependency-web change (care:note-dependency-change) or a new
;      objection (care:raise-objection) consumes a linear fact in the
;      sealed world so any earlier propose handle commits as stale.
;   6. Unresolved data stays open: open variables, (Unresolved ...),
;      missing states/histories or unknown history events return Open.

(= (care:nat-tag $n)
   (if (<= $n 0) Z
     (if (== (% $n 2) 0)
       (B0 (care:nat-tag (/ $n 2)))
       (B1 (care:nat-tag (/ (- $n 1) 2))))))

(= (care:snoc $xs $y)
   (union-atom $xs (cons-atom $y ())))

(= (care:list? $xs)
   (if (== (get-metatype $xs) Expression)
     (if (== $xs ())
       True
       (case $xs
         (((NativeHandle $kind $id) False)
          ($seq
            (let $head (car-atom $seq)
              (if (== $head Lam)
                False
                (not (== $head Closure))))))))
     False))

(= (care:safe-state? $x)
   (case $x
     (((At $id $line $value $opts $needs)
       (if (care:list? $opts)
         (if (care:list? $needs)
           (care:state $x)
           False)
         False))
      ($other False))))

(= (care:unique-symbols? $xs)
   (if (care:list? $xs)
     (if (care:symbols $xs)
       (== (size-atom (unique-atom $xs)) (size-atom $xs))
       False)
     False))

(= (care:has-var? $x)
   (if (== (get-metatype $x) Variable)
     True
     (if (== (get-metatype $x) Expression)
       (if (== $x ())
         False
         (case $x
           (((NativeHandle $kind $id)
             (if (== (get-metatype $kind) Grounded)
               (if (== (get-metatype $id) Grounded)
                 False
                 (care:has-var? $id))
               (if (care:has-var? $kind)
                 True
                 (care:has-var? $id))))
            ($seq
              (let $head (car-atom $seq)
                (if (== $head Lam)
                  (case (scope:generalize $seq)
                    (((Contextual 0 $t) False)
                     ($other True)))
                  (if (== $head Closure)
                    (if (== (size-atom $seq) 3)
                      (if (care:has-var? (index-atom $seq 1))
                        True
                        (care:has-var? (index-atom $seq 2)))
                      (foldl-atom $seq False $hit $c
                        (if $hit True (care:has-var? $c))))
                    (foldl-atom $seq False $hit $c
                      (if $hit True (care:has-var? $c))))))))))
       False)))

(= (care:collect-unresolved $x)
   (if (== (get-metatype $x) Expression)
     (if (== $x ())
       ()
       (case $x
         (((NativeHandle $kind $id)
           (if (== (get-metatype $kind) Grounded)
             (if (== (get-metatype $id) Grounded)
               ()
               (care:collect-unresolved $id))
             (union-atom (care:collect-unresolved $kind)
                         (care:collect-unresolved $id))))
          ($seq
            (let $head (car-atom $seq)
              (if (== $head Unresolved)
                (cons-atom $seq ())
                (if (== $head Lam)
                  ()
                  (if (== $head Closure)
                    (if (== (size-atom $seq) 3)
                      (union-atom (care:collect-unresolved (index-atom $seq 1))
                                  (care:collect-unresolved (index-atom $seq 2)))
                      (foldl-atom $seq () $acc $child
                        (union-atom $acc (care:collect-unresolved $child))))
                    (foldl-atom $seq () $acc $child
                      (union-atom $acc (care:collect-unresolved $child)))))))))))
     ()))

(= (care:valid-edge? $e)
   (case $e
     (((Link $from $to $reason) (care:symbols ($from $to $reason)))
      ((Relies $person $node $reason) (care:symbols ($person $node $reason)))
      ($other False))))

(= (care:valid-web? $web)
   (if (care:list? $web)
     (foldl-atom $web True $ok $e (if $ok (care:valid-edge? $e) False))
     False))

(= (care:find-state $states $who)
   (foldl-atom $states None $hit $st
     (case $hit
       ((None (case $st (((At $id $l $v $o $n) (if (== $id $who) (Some $st) None)) ($o None))))
        ($found $found)))))

(= (care:find-history $histories $who)
   (foldl-atom $histories None $hit $h
     (case $hit
       ((None (case $h (((History $id $ev) (if (== $id $who) (Some $ev) None)) ($o None))))
        ($found $found)))))

(= (care:find-change $changes $who)
   (foldl-atom $changes None $hit $ch
     (case $hit
       ((None (case $ch
                (((Change (At $id $l $v $o $n) $after)
                  (if (== $id $who) (Some $ch) None))
                 ($o None))))
        ($found $found)))))

(= (care:valid-states? $states)
   (if (care:list? $states)
     (if (foldl-atom $states True $ok $st (if $ok (care:safe-state? $st) False))
       (let $ids (map-atom $states $st (case $st (((At $id $l $v $o $n) $id) ($o Bad))))
         (== (size-atom (unique-atom $ids)) (size-atom $ids)))
       False)
     False))

(= (care:valid-history-row? $row)
   (case $row
     (((History $id $ev)
       (if (== (get-metatype $id) Symbol)
         (care:list? $ev)
         False))
      ($other False))))

(= (care:valid-histories? $histories)
   (if (care:list? $histories)
     (if (foldl-atom $histories True $ok $h (if $ok (care:valid-history-row? $h) False))
       (let $ids (map-atom $histories $h (case $h (((History $id $ev) $id) ($o Bad))))
         (== (size-atom (unique-atom $ids)) (size-atom $ids)))
       False)
     False))

(= (care:valid-objections? $objs)
   (if (care:list? $objs)
     (foldl-atom $objs True $ok $o
       (if $ok
         (case $o
           (((Objection $who $why) (care:symbols ($who $why)))
            ($bad False)))
         False))
     False))

; Enumerate all simple acyclic dependency paths from a resource node to
; relying people, preserving exact edge order and multi-path occurrences.
(= (care:walk-node $web $node $visited $path-nodes $path-reasons)
   (let* (($direct
            (foldl-atom $web () $acc $edge
              (case $edge
                (((Relies $person $at $why)
                  (if (== $at $node)
                    (care:snoc $acc (Impact $person
                                            (Path (care:snoc $path-nodes $person)
                                                  (care:snoc $path-reasons $why))))
                    $acc))
                 ($other $acc)))))
          ($indirect
            (foldl-atom $web () $acc $edge
              (case $edge
                (((Link $src $dst $why)
                  (if (== $src $node)
                    (if (not (care:member $dst $visited))
                      (union-atom $acc
                        (care:walk-node $web $dst (cons-atom $dst $visited)
                                        (care:snoc $path-nodes $dst)
                                        (care:snoc $path-reasons $why)))
                      $acc)
                    $acc))
                 ($other $acc))))))
     (union-atom $direct $indirect)))

(= (care:all-impacts $web $targets)
   (foldl-atom $targets () $acc $t
     (union-atom $acc (care:walk-node $web $t (cons-atom $t ()) (cons-atom $t ()) ()))))

(= (care:distinct-impact-people $impacts)
   (foldl-atom $impacts () $acc $imp
     (case $imp
       (((Impact $who $path)
         (if (care:member $who $acc) $acc (care:snoc $acc $who)))
        ($o $acc)))))

(= (care:paths-for $impacts $who)
   (foldl-atom $impacts () $acc $imp
     (case $imp
       (((Impact $p $path) (if (== $p $who) (care:snoc $acc $path) $acc))
        ($o $acc)))))

(= (care:reasons-from-paths $paths)
   (foldl-atom $paths () $acc $p
     (case $p
       (((Path $nodes $reasons) (union-atom $acc $reasons))
        ($o $acc)))))

(= (care:derive-affected $web $targets)
   (if (care:has-var? $web)
     (Open (Unresolved web))
     (if (care:has-var? $targets)
       (Open (Unresolved targets))
       (let $unres (union-atom (care:collect-unresolved $web) (care:collect-unresolved $targets))
         (if (not (== $unres ()))
           (Open $unres)
           (if (care:valid-web? $web)
             (if (not (== $targets ()))
               (if (care:unique-symbols? $targets)
                 (let* (($impacts (care:all-impacts $web $targets))
                        ($people (care:distinct-impact-people $impacts)))
                   (Derived
                     (map-atom $people $who
                       (let* (($ps (care:paths-for $impacts $who))
                              ($rs (care:reasons-from-paths $ps)))
                         (AffectedPath $who (Occurrences (size-atom $ps)) (Paths $ps) (Reasons $rs))))))
                 Malformed)
               Malformed)
             Malformed))))))

(= (care:change-subjects $changes)
   (foldl-atom $changes () $acc $ch
     (case $ch
       (((Change (At $id $l $v $o $n) $after)
         (if (care:member $id $acc) $acc (care:snoc $acc $id)))
        ($other $acc)))))

(= (care:union-names $a $b)
   (foldl-atom $b $a $acc $x
     (if (care:member $x $acc) $acc (care:snoc $acc $x))))

(= (care:check-open-people $people $states $histories)
   (foldl-atom $people () $acc $who
     (let* (($st-gap (case (care:find-state $states $who)
                       (((Some $s) ())
                        (None (quote ((MissingState $who)))))))
            ($h-gap (case (care:find-history $histories $who)
                      (((Some $ev)
                        (case (care:observe $ev)
                          (((Signal $adj $rep $cnt) ())
                           ($bad (quote ((UnresolvedHistory $who $ev)))))))
                       (None (quote ((MissingHistory $who))))))))
       (union-atom $acc (union-atom $st-gap $h-gap)))))

(= (care:check-objections-open $objections $states)
   (foldl-atom $objections () $acc $o
     (case $o
       (((Objection $who $why)
         (case (care:find-state $states $who)
           (((Some $s) $acc)
            (None (care:snoc $acc (UnknownObjector $who $why))))))
        ($bad $acc)))))

(= (care:affected-objection $objections $people)
   (foldl-atom $objections None $hit $o
     (case $hit
       ((None (case $o
                (((Objection $who $why)
                  (if (care:member $who $people)
                    (Some (Objected $who $why))
                    (Some (BystanderObjection $who $why))))
                 ($bad None))))
        ($found $found)))))

(= (care:find-derived $derived $who)
   (foldl-atom $derived None $hit $row
     (case $hit
       ((None (case $row
                (((AffectedPath $p $occ $ps $rs)
                  (if (== $p $who) (Some $row) None))
                 ($o None))))
        ($found $found)))))

(= (care:evaluate-people $people $derived $states $histories $changes)
   (foldl-atom $people (Ok ()) $acc $who
     (case $acc
       (((Ok $rows)
         (let* (($occ-info (case (care:find-derived $derived $who)
                             (((Some (AffectedPath $p (Occurrences $n) (Paths $ps) (Reasons $rs)))
                               (Info $n $ps $rs))
                              (None (Info 0 () ())))))
                ((Info $occ $ps $rs) $occ-info)
                ((Some $declared-state) (care:find-state $states $who))
                ((Some $ev) (care:find-history $histories $who))
                ($sig (care:observe $ev))
                ((Signal $adj $rep $cnt) $sig))
           (case (care:find-change $changes $who)
             ((None (Refused (UnaddressedAffected $who $ps)))
              ((Some (Change $before $after))
               (if (not (== $before $declared-state))
                 (Refused (StateMismatch $who))
                 (let $diff (care:compare $before $after)
                   (if (not (if (== $diff Improved) True (== $diff Preserved)))
                     (Refused (PersonHarm $who $diff $ps))
                     (if (if $adj (not (== $diff Improved)) False)
                       (Refused (UnrelievedAdjacentPain $who $sig $ps))
                       (let* (($note (if (if $rep (not (== $diff Improved)) False)
                                       RepeatedPainCaution Clear))
                              ($rec (Affected $who
                                      (Occurrences $occ)
                                      (Paths $ps)
                                      (Reasons $rs)
                                      (History $sig)
                                      (Outcome $diff)
                                      (Note $note))))
                         (Ok (care:snoc $rows $rec))))))))))))
        ($err $err)))))

(= (care:docket-digest $docket)
   (let $text (source:write atoms (quote (Source (Record $docket))))
     (case $text
       (((Unreadable $why) Unreadable)
        ($body (sha256 $body))))))

(= (care:valid-change-row? $ch)
   (case $ch
     (((Change $b $a)
       (if (care:safe-state? $b)
         (if (== $a Gone) True (care:safe-state? $a))
         False))
      ($bad False))))

(= (care:valid-changes-shape? $changes)
   (if (care:list? $changes)
     (foldl-atom $changes True $ok $ch (if $ok (care:valid-change-row? $ch) False))
     False))

(= (care:unique-change-subjects? $changes)
   (let $ids (map-atom $changes $ch
               (case $ch (((Change (At $id $l $v $o $n) $a) $id) ($bad Bad))))
     (== (size-atom (unique-atom $ids)) (size-atom $ids))))

(= (care:letter-handle? $x)
   (case $x
     (((NativeHandle "relay-mail-letter" $id) (== (get-metatype $id) Grounded))
      ($other False))))

(= (care:valid-card-shape? $c)
   (case $c
     (((Card $id $ap $dc $wd)
       (if (== (get-metatype $id) Symbol)
         (if (care:letter-handle? $ap)
           (if (care:letter-handle? $dc)
             (care:letter-handle? $wd)
             False)
           False)
         False))
      ($other False))))

(= (care:valid-cards? $cards $changes)
   (if (care:list? $cards)
     (if (foldl-atom $cards True $ok $c (if $ok (care:valid-card-shape? $c) False))
       (let* (($cids (map-atom $cards $c (case $c (((Card $id $a $d $w) $id) ($o Bad)))))
              ($sids (care:change-subjects $changes)))
         (if (== (size-atom (unique-atom $cids)) (size-atom $cids))
           (if (care:subset $sids $cids) (care:subset $cids $sids) False)
           False))
       False)
     False))

(= (care:grant-handle? $g)
   (case $g
     (((NativeHandle "relay-grant" $id) (== (get-metatype $id) Grounded))
      ($other False))))

(= (care:world-handle? $w)
   (case $w
     (((NativeHandle "relay-world" $id)
       (if (== (get-metatype $id) Grounded)
         (if (not (== (world:facts $w) unauthorized))
           (== (world:fork $w) sealed)
           False)
         False))
      ($other False))))

(= (care:record-sid $acc $sid)
   (if (== (get-metatype $sid) Grounded)
     (case $acc
       ((None (Some $sid))
        ((Some $prev) (if (== $prev $sid) (Some $prev) Conflict))
        (Conflict Conflict)))
     Conflict))

(= (care:world-session-id $facts $action $digest)
   (foldl-atom $facts None $acc $f
     (case $f
       (((WebCurrent $sid $d)
         (if (== $d $digest) (care:record-sid $acc $sid) $acc))
        ((WebChanged $sid $d)
         (if (== $d $digest) (care:record-sid $acc $sid) $acc))
        ((ObjectionsClear $sid $d)
         (if (== $d $digest) (care:record-sid $acc $sid) $acc))
        ((ObjectionRaised $sid $d)
         (if (== $d $digest) (care:record-sid $acc $sid) $acc))
        ((Acted $act $sid $d (Consented $ids))
         (if (if (== $act $action) (== $d $digest) False)
           (care:record-sid $acc $sid)
           $acc))
        ($other $acc)))))

(= (care:expected-seed $changes $sid $digest)
   (let $seed (quote ((Waiting) (WebCurrent $sid $digest) (ObjectionsClear $sid $digest)))
     (foldl-atom $changes $seed $s (Change $before $after)
       (let (At $id $p $v $o $b) $before
         (cons-atom $before (cons-atom (Invited $id) $s))))))

(= (care:valid-grant-events? $events $expected-grants)
   (let $res
     (foldl-atom $events (Scan 0 True) $acc $ev
       (case $acc
         (((Scan $cnt $ok)
           (if $ok
             (case $ev
               (((Event 1 () (Initial $init)) (Scan $cnt True))
                ((Event $eid $parents (Granted $kind))
                 (if (== $kind Rule)
                   (let $next (+ $cnt 1)
                     (if (== $eid (+ $next 1))
                       (Scan $next True)
                       (Scan $next False)))
                   (Scan $cnt False)))
                ((Event $eid $parents (Proposed $out))
                 (Scan $cnt (> $eid (+ $expected-grants 1))))
                ((Event $eid $parents (NoProposal $why))
                 (Scan $cnt (> $eid (+ $expected-grants 1))))
                ((Event $eid $parents (Committed $out))
                 (Scan $cnt (> $eid (+ $expected-grants 1))))
                ((Event $eid $parents (Refused $why))
                 (Scan $cnt (> $eid (+ $expected-grants 1))))
                ($other (Scan $cnt False))))
             (Scan $cnt False)))
          ($bad $bad))))
     (case $res
       (((Scan $cnt $ok) (if $ok (== $cnt $expected-grants) False))
        ($bad False)))))

(= (care:valid-world-history? $w $changes $sid $digest)
   (let* (($hist (world:history $w))
          ($n (size-atom $changes))
          ($expected-grants (+ (* 3 $n) 3)))
     (if (care:list? $hist)
       (if (>= (size-atom $hist) (+ $expected-grants 2))
         (if (== (car-atom $hist) History)
           (case (index-atom $hist 1)
             (((Event 1 () (Initial $init))
               (if (== $init (care:expected-seed $changes $sid $digest))
                 (care:valid-grant-events? (cdr-atom $hist) $expected-grants)
                 False))
              ($other False)))
           False)
         False)
       False)))

(= (care:probe-owned-grant $w $grant $expected-slot)
   (if (care:grant-handle? $grant)
     (let* (($h0 (world:history $w))
            ($n0 (size-atom $h0))
            ($p (propose $grant))
            ($h1 (world:history $w))
            ($n1 (size-atom $h1)))
       (if (== $p unauthorized)
         Invalid
         (if (== $n1 (+ $n0 1))
           (case (index-atom $h1 $n0)
             (((Event $eid ($prev $gev) $kind)
               (if (== $gev $expected-slot)
                 (Owned $p)
                 Invalid))
              ($other Invalid)))
           Invalid)))
     Invalid))

(= (care:valid-guard? $w $guard $slot $facts $cur-fact $next-fact)
   (case (care:probe-owned-grant $w $guard $slot)
     (((Owned $p)
       (if (== $p no-match)
         (not (care:member $cur-fact $facts))
         (== (preview $p) (cons-atom $next-fact ()))))
      ($bad False))))

(= (care:valid-delegate? $w $grant $slot $action $sid $digest $changes)
   (case (care:probe-owned-grant $w $grant $slot)
     (((Owned $p)
       (if (== $p no-match)
         True
         (care:member (Acted $action $sid $digest (Consented (care:change-subjects $changes))) (preview $p))))
      ($bad False))))

(= (care:valid-docket? $d)
   (case $d
     (((Docket (Action $action) (Targets $targets) (Web $web)
               (States $states) (Histories $histories)
               (Changes $changes) (Objections $objections)
               (Affected $affected) (Policy $p1 $p2 $p3 $p4))
       (== (care:review (PlanInput $action $targets $web $states $histories $changes $objections))
           (Recommended $d)))
      ($other False))))

(= (care:valid-care-session? $cs)
   (case $cs
     (((CareSession (Session $w $g $cards) $docket $dg $og)
       (if (care:world-handle? $w)
         (if (care:valid-docket? $docket)
           (case $docket
             (((Docket (Action $action) $t $wb $st $hi (Changes $changes) $ob $af $po)
               (let $digest (care:docket-digest $docket)
                 (if (== $digest Unreadable)
                   False
                   (let $facts (world:facts $w)
                     (case (care:world-session-id $facts $action $digest)
                       (((Some $sid)
                         (let* (($n (size-atom $changes))
                                ($g-slot (+ (* 3 $n) 2))
                                ($dg-slot (+ (* 3 $n) 3))
                                ($og-slot (+ (* 3 $n) 4)))
                           (if (care:valid-world-history? $w $changes $sid $digest)
                             (if (care:valid-cards? $cards $changes)
                               (if (not (== $g $dg))
                                 (if (not (== $g $og))
                                   (if (not (== $dg $og))
                                     (if (care:valid-delegate? $w $g $g-slot $action $sid $digest $changes)
                                       (if (care:valid-guard? $w $dg $dg-slot $facts (WebCurrent $sid $digest) (WebChanged $sid $digest))
                                         (care:valid-guard? $w $og $og-slot $facts (ObjectionsClear $sid $digest) (ObjectionRaised $sid $digest))
                                         False)
                                       False)
                                     False)
                                   False)
                                 False)
                               False)
                             False)))
                        ($none False)))))))
              ($bad False)))
           False)
         False))
      ($other False))))

(= (care:commit-guard $w $guard $slot $cur-fact $next-fact)
   (case (care:probe-owned-grant $w $guard $slot)
     (((Owned $p)
       (if (== $p no-match)
         (if (care:member $cur-fact (world:facts $w))
           Malformed
           (Ok NoOpportunity))
         (if (== (preview $p) (cons-atom $next-fact ()))
           (let $rc (commit $guard $p)
             (if (== $rc unauthorized)
               Malformed
               (if (care:member $next-fact (world:facts $w))
                 (Ok $rc)
                 Malformed)))
           Malformed)))
      ($bad Malformed))))

; Pure review of a PlanInput. Produces (Open ...), (Refused ...), Malformed,
; or (Recommended $docket). Holds no world, grant or capability.
(= (care:review $plan)
   (if (care:has-var? $plan)
     (Open (Unresolved plan))
     (let $markers (care:collect-unresolved $plan)
       (if (not (== $markers ()))
         (Open $markers)
         (case $plan
           (((PlanInput $action $targets $web $states $histories $changes $objections)
             (if (== (get-metatype $action) Symbol)
               (if (care:valid-states? $states)
                 (if (care:valid-histories? $histories)
                   (if (care:valid-objections? $objections)
                     (if (care:valid-changes-shape? $changes)
                       (case (care:derive-affected $web $targets)
                         (((Derived $derived)
                           (let* (($derived-ids (map-atom $derived $r
                                                  (case $r (((AffectedPath $p $o $ps $rs) $p) ($b Bad)))))
                                  ($change-ids (care:change-subjects $changes))
                                  ($all-people (care:union-names $derived-ids $change-ids))
                                  ($open-gaps (union-atom (care:check-open-people $all-people $states $histories)
                                                          (care:check-objections-open $objections $states))))
                             (if (not (== $open-gaps ()))
                               (Open $open-gaps)
                               (if (== $all-people ())
                                 (Refused NoAffectedPeople)
                                 (case (care:affected-objection $objections $all-people)
                                   (((Some $obj-err) (Refused $obj-err))
                                    (None
                                      (if (not (care:unique-change-subjects? $changes))
                                        (Refused DuplicateSubject)
                                        (case (care:evaluate-people $all-people $derived $states $histories $changes)
                                          (((Ok $affected-rows)
                                            (case (care:assess $changes)
                                              ((Eligible
                                                (Recommended
                                                  (Docket
                                                    (Action $action)
                                                    (Targets $targets)
                                                    (Web $web)
                                                    (States $states)
                                                    (Histories $histories)
                                                    (Changes $changes)
                                                    (Objections $objections)
                                                    (Affected $affected-rows)
                                                    (Policy (AdjacentPainRequiresImprovement True)
                                                            (RequireAllAffectedAddressed True)
                                                            (RequireAtLeastOneImproved True)
                                                            (GlobalUtility None)))))
                                               ($why (Refused $why)))))
                                           ($refused $refused)))))))))))
                          ($other $other)))
                       Malformed)
                     Malformed)
                   Malformed)
                 Malformed)
               Malformed))
            ($other Malformed)))))))

; Each named agreement below is consumed by the rule that records the act.
(= (care:affected-delegate $w $action $sid $digest $rows)
   (let* (($seed (quote ((take (Waiting)) (take (WebCurrent $sid $digest)) (take (ObjectionsClear $sid $digest)))))
          ($conditions (foldl-atom $rows $seed $tests (Change $before $after)
                         (let (At $id $p $v $available $err) $before
                           (cons-atom (quote (take $before))
                              (cons-atom (quote (take (Agree $id))) $tests)))))
          ($inputs (cons-atom , $conditions))
          ($afters (map-atom $rows (Change $from $to) $to))
          ($ids (care:change-subjects $rows))
          ($outputs (cons-atom , (care:snoc $afters (quote (Acted $action $sid $digest (Consented $ids)))))))
     (world:grant $w (quote (Rule $inputs $outputs)))))

; Read the original decision and its consequences from the organizer's
; session without proposing work. A preview by itself leaves no act to read.
(= (care:explain-act $cs $act)
   (if (care:has-var? ($cs $act))
     (Open (Unresolved act))
     (case ($cs $act)
       ((((CareSession (Session $w $grant $cards) $docket $dg $og)
          (Acted $action $sid $digest (Consented $ids)))
         (if (care:valid-docket? $docket)
           (let (Docket (Action $name) $targets $web $states $histories
                        (Changes $changes) $objections $affected $policy) $docket
             (let* (($ds (care:docket-digest $docket))
                    ($expected (Acted $name $sid $ds (Consented (care:change-subjects $changes)))))
               (if (== $act $expected)
                 (if (care:valid-world-history? $w $changes $sid $ds)
                   (if (care:member $act (world:facts $w))
                     (Explanation $act $docket)
                     NoSuchAct)
                   NoSuchAct)
                 NoSuchAct)))
           NoSuchAct))
        ($other NoSuchAct)))))

; Open a sealed care session from a reviewed plan and distinct public addresses.
(= (care:open-affected $plan $members)
   (if (care:has-var? $plan)
     (Open (Unresolved plan))
     (if (care:has-var? $members)
       (Open (Unresolved members))
       (let $p-unres (care:collect-unresolved $plan)
         (if (not (== $p-unres ()))
           (Open $p-unres)
           (let $m-unres (care:collect-unresolved $members)
             (if (not (== $m-unres ()))
               (Open $m-unres)
               (case (care:review $plan)
                 (((Recommended $docket)
                   (let (Docket (Action $action) (Targets $targets) (Web $web)
                                (States $states) (Histories $histories)
                                (Changes $changes) (Objections $objections)
                                (Affected $affected-rows) $policy) $docket
                     (if (not (if (care:list? $members) (care:roster $changes $members) False))
                       (Refused InvalidRoster)
                       (let $digest (care:docket-digest $docket)
                         (if (== $digest Unreadable)
                           (Refused UnreadableDocket)
                           (let* (($sid (let (Mailbox $tk $ta) (mail:new)
                                          (care:docket-digest
                                            (care:nat-tag
                                              (case $ta (((NativeHandle "relay-mail-address" $n) $n) ($o 0)))))))
                                  ($facts (care:expected-seed $changes $sid $digest))
                                  ($w (world:recorded $facts))
                                  ($cards (map-atom $members (To $i $address)
                                            (care:card $w $i $address $docket)))
                                  ($grant (care:affected-delegate $w $action $sid $digest $changes))
                                  ($dep-guard (world:grant $w (quote (Rule (take (WebCurrent $sid $digest))
                                                                           (WebChanged $sid $digest)))))
                                  ($obj-guard (world:grant $w (quote (Rule (take (ObjectionsClear $sid $digest))
                                                                           (ObjectionRaised $sid $digest)))))
                                  ($lock (world:seal $w)))
                             (if (== $lock sealed)
                               (CareSession (Session $w $grant $cards) $docket $dep-guard $obj-guard)
                               (Refused NotSealed))))))))
                  ($other $other))))))))))

(= (care:session-of $cs)
   (if (care:has-var? $cs)
     Malformed
     (if (care:valid-care-session? $cs)
       (case $cs (((CareSession $sess $docket $dg $og) $sess) ($other Malformed)))
       Malformed)))

(= (care:docket-of $cs)
   (if (care:has-var? $cs)
     Malformed
     (if (care:valid-care-session? $cs)
       (case $cs (((CareSession $sess $docket $dg $og) $docket) ($other Malformed)))
       Malformed)))

; Record a post-selection change in the declared dependency web: atomically
; invalidates any pending proposal in the sealed world and re-reviews the plan.
(= (care:note-dependency-change $cs $new-web)
   (if (care:has-var? $cs)
     (Open (Unresolved session))
     (if (care:has-var? $new-web)
       (Open (Unresolved web))
       (let $cs-unres (care:collect-unresolved $cs)
         (if (not (== $cs-unres ()))
           (Open $cs-unres)
           (let $w-unres (care:collect-unresolved $new-web)
             (if (not (== $w-unres ()))
               (Open $w-unres)
               (if (not (care:valid-care-session? $cs))
                 Malformed
                 (if (not (care:valid-web? $new-web))
                   Malformed
                   (case $cs
                     (((CareSession (Session $w $g $cards) $docket $dep-guard $obj-guard)
                       (case $docket
                         (((Docket (Action $action) (Targets $targets) (Web $old-web)
                                   (States $states) (Histories $histories)
                                   (Changes $changes) (Objections $objections)
                                   $affected $policy)
                           (if (== $new-web $old-web)
                             (Unchanged $docket)
                             (let* (($digest (care:docket-digest $docket))
                                    ($dg-slot (+ (* 3 (size-atom $changes)) 3)))
                               (case (care:world-session-id (world:facts $w) $action $digest)
                                 (((Some $sid)
                                   (case (care:commit-guard $w $dep-guard $dg-slot (WebCurrent $sid $digest) (WebChanged $sid $digest))
                                     (((Ok $receipt)
                                       (let* (($revised (PlanInput $action $targets $new-web $states $histories $changes $objections))
                                              ($next-review (care:review $revised)))
                                         (DependencyChanged $receipt $next-review)))
                                      ($bad Malformed))))
                                  ($none Malformed))))))
                          ($bad Malformed))))
                      ($other Malformed))))))))))))

; Record a post-selection objection: atomically invalidates any pending
; proposal in the sealed world and re-reviews the plan with the objection added.
(= (care:raise-objection $cs $who $reason)
   (if (care:has-var? $cs)
     (Open (Unresolved session))
     (if (if (care:has-var? $who) True (care:has-var? $reason))
       (Open (Unresolved objection))
       (let $cs-unres (care:collect-unresolved $cs)
         (if (not (== $cs-unres ()))
           (Open $cs-unres)
           (let $arg-unres (union-atom (care:collect-unresolved $who) (care:collect-unresolved $reason))
             (if (not (== $arg-unres ()))
               (Open $arg-unres)
               (if (not (care:valid-care-session? $cs))
                 Malformed
                 (if (not (care:symbols ($who $reason)))
                   Malformed
                   (case $cs
                     (((CareSession (Session $w $g $cards) $docket $dep-guard $obj-guard)
                       (case $docket
                         (((Docket (Action $action) (Targets $targets) (Web $web)
                                   (States $states) (Histories $histories)
                                   (Changes $changes) (Objections $objections)
                                   $affected $policy)
                           (let* (($digest (care:docket-digest $docket))
                                  ($og-slot (+ (* 3 (size-atom $changes)) 4)))
                             (case (care:world-session-id (world:facts $w) $action $digest)
                               (((Some $sid)
                                 (case (care:commit-guard $w $obj-guard $og-slot (ObjectionsClear $sid $digest) (ObjectionRaised $sid $digest))
                                   (((Ok $receipt)
                                     (let* (($next-objs (care:snoc $objections (Objection $who $reason)))
                                            ($revised (PlanInput $action $targets $web $states $histories $changes $next-objs))
                                            ($next-review (care:review $revised)))
                                       (ObjectionRecorded $receipt $next-review)))
                                    ($bad Malformed))))
                                ($none Malformed)))))
                          ($bad Malformed))))
                      ($other Malformed))))))))))))
