; Transport of Material.module judgments across set profiles through
; their common fragment, keeping origin, support, and chosen membership
; visible without assuming a single ambient maximum.
!(import-as! &self evidence ev)
!(import! &self set)
!(import-as! &self theory th)
!(import-as! &self article art)

; Material set profiles compiled from the shared GSLT declarations.
; Inclusion and common fragments come directly from compiled blocks.
(= (transport:profiles)
   (let $base (th:blocks Shared)
     (filter-atom (th:names) $p (ev:subset $base (th:blocks $p)))))

(= (transport:profile? $p)
   (if (set:closed $p) (ev:has (transport:profiles) $p) False))

(= (transport:extends? $hi $lo)
   (if (and (transport:profile? $hi) (transport:profile? $lo))
       (ev:subset (th:blocks $lo) (th:blocks $hi))
       False))

(= (transport:common-fragments $a $b)
   (if (and (set:closed $a) (set:closed $b))
     (if (not (transport:profile? $a)) (Outside profile $a)
       (if (not (transport:profile? $b)) (Outside profile $b)
         (filter-atom (transport:profiles) $p
           (and (transport:extends? $a $p) (transport:extends? $b $p)))))
     (Unresolved open profile)))

(= (transport:common-fragment $a $b)
   (case (transport:common-fragments $a $b)
     (((Outside profile $p) (Outside profile $p))
      ((Unresolved open profile) (Unresolved open profile))
      ($cands
        (let $greatest (filter-atom $cands $m
                         (foldl-atom $cands True $ok $c
                           (and $ok (transport:extends? $m $c))))
          (if (== (size-atom $greatest) 1)
              (car-atom $greatest)
              (NoCommonFragment $a $b)))))))

(= (transport:common-extensions $a $b)
   (if (and (set:closed $a) (set:closed $b))
     (if (not (transport:profile? $a)) (Outside profile $a)
       (if (not (transport:profile? $b)) (Outside profile $b)
         (filter-atom (transport:profiles) $u
           (and (transport:extends? $u $a) (transport:extends? $u $b)))))
     (Unresolved open profile)))

(= (transport:maximal-profiles)
   (let $all (transport:profiles)
     (filter-atom $all $p
       (foldl-atom $all True $ok $q
         (and $ok (or (== $q $p) (not (transport:extends? $q $p))))))))

(= (transport:ambient-maximum)
   (let* (($all (transport:profiles))
          ($tops (filter-atom $all $p
                   (foldl-atom $all True $ok $q
                     (and $ok (transport:extends? $p $q))))))
     (if (== (size-atom $tops) 1) (Some (car-atom $tops)) None)))

; Resolve every inference ordinal in a derivation to its rule name in
; the chosen profile. Local assumptions do not name inference rules.
(= (transport:step-labels $profile $article)
   (if (not (set:closed (quote ($profile $article))))
     (Unresolved open article)
     (if (not (transport:profile? $profile))
       (Outside profile $profile)
       (if (and (== (get-metatype $article) Expression) (not (== $article ())))
         (if (and (== (car-atom $article) derivation) (> (size-atom $article) 1))
           (let $rules (art:rules $profile)
             (foldl-atom (art:rows $article) (Labels ()) $acc $row
               (case $acc
                 (((Labels $xs)
                   (if (and (== (get-metatype $row) Expression) (not (== $row ())))
                     (case (car-atom $row)
                       ((assumption $acc)
                        (inference
                          (if (> (size-atom $row) 2)
                            (let $ord (index-atom $row 2)
                              (if (set:index $ord (size-atom $rules))
                                  (Labels (cons-atom (index-atom $rules $ord) $xs))
                                  (Outside rule-ordinal)))
                            (Outside article-format)))
                        ($other (Outside article-format))))
                     (Outside article-format)))
                  ($bad $bad)))))
           (Outside article))
         (Outside article)))))

(= (transport:support $profile $labels)
   (filter-atom (art:rules $profile) $r (ev:has $labels $r)))

; Transport a derived GSLT judgment between Material set profiles by
; independent replay at the origin, the common fragment, and the target,
; checking per-step rule-name preservation across all three.
(= (transport:finish $origin $via $target $claim $article $origin-steps $used $missing $via-check $target-check)
   (let* (($via-ok (== $via-check (Checked $via)))
          ($target-ok (== $target-check (Checked $target)))
          ($via-steps (if $via-ok (transport:step-labels $via $article) (Outside replay)))
          ($target-steps (if $target-ok (transport:step-labels $target $article) (Outside replay)))
          ($same-steps (and (== $via-steps (Labels $origin-steps))
                            (== $target-steps (Labels $origin-steps)))))
     (if (and (and $via-ok $target-ok) (and (== $missing ()) $same-steps))
       (quote (Transported
         (Origin $origin)
         (Via $via)
         (Target $target)
         (Support $used)
         $claim
         $article))
       (if (not (== $missing ()))
         (quote (BlockedTransport
           (Origin $origin)
           (Via $via)
           (Target $target)
           (UnsupportedRules $missing)
           (Support $used)
           (FragmentCheck $via-check)
           (TargetCheck $target-check)))
         (quote (BlockedTransport
           (Origin $origin)
           (Via $via)
           (Target $target)
           (OutsideSignature $used)
           (Support $used)
           (FragmentCheck $via-check)
           (TargetCheck $target-check)))))))

(= (transport:via $origin $via $target $claim $article $budget $origin-check $origin-steps)
   (let* (($used (transport:support $origin $origin-steps))
          ($via-rules (art:rules $via))
          ($missing (filter-atom $used $r (not (ev:has $via-rules $r))))
          ($via-check (if (== $via $origin) $origin-check
                          (th:replay $via $claim $article $budget)))
          ($target-check (if (== $target $via) $via-check
                             (th:replay $target $claim $article $budget))))
     (case $via-check
       (((Pending $why) (PendingTransport Fragment $via $why))
        ($v-done
         (case $target-check
           (((Pending $why) (PendingTransport Target $target $why))
            ($t-done
             (transport:finish $origin $via $target $claim $article
                               $origin-steps $used $missing $via-check $target-check)))))))))

(= (transport:judgment $origin $target $claim $article $budget)
   (if (not (set:closed (quote ($origin $target $claim $article $budget))))
     (Unresolved open transport)
     (if (not (th:budget $budget)) (Outside budget)
       (if (not (transport:profile? $origin)) (Outside profile $origin)
         (if (not (transport:profile? $target)) (Outside profile $target)
           (let $origin-check (th:replay $origin $claim $article $budget)
             (case $origin-check
               (((Checked $ok-origin)
                 (case (transport:step-labels $origin $article)
                   (((Labels $origin-steps)
                     (case (transport:common-fragment $origin $target)
                       (((NoCommonFragment $a $b) (NoCommonFragment $a $b))
                        ($via (transport:via $origin $via $target $claim $article $budget
                                             $origin-check $origin-steps)))))
                    ($bad (RefusedOrigin $origin $bad)))))
                ((Pending $why) (PendingTransport Origin $origin $why))
                ($bad (RefusedOrigin $origin $bad))))))))))

(= (transport:derive $origin $target $claim $budget)
   (if (not (set:closed (quote ($origin $target $claim $budget))))
     (Unresolved open transport)
     (if (not (th:budget $budget)) (Outside budget)
       (if (not (transport:profile? $origin)) (Outside profile $origin)
         (if (not (transport:profile? $target)) (Outside profile $target)
           (case (th:derive $origin $claim $budget)
             (((Derived $name $q $article)
               (transport:judgment $origin $target $q $article $budget))
              ((Pending $why) (PendingTransport Derive $origin $why))
              ($bad (RefusedOrigin $origin $bad)))))))))

; Independent receiver check for a transported judgment packet.
(= (transport:verify $packet $budget)
   (if (not (set:closed (quote ($packet $budget))))
     (Unresolved open transport)
     (if (not (th:budget $budget)) (Outside budget)
       (case $packet
         (((Transported (Origin $origin) (Via $via) (Target $target) (Support $claimed) $claim $article)
           (if (not (and (transport:profile? $origin)
                         (and (transport:profile? $via) (transport:profile? $target))))
             (RejectedTransport invalid-profile)
             (if (not (== $via (transport:common-fragment $origin $target)))
               (RejectedTransport wrong-fragment)
               (case (transport:judgment $origin $target $claim $article $budget)
                 (((Transported (Origin $o) (Via $v) (Target $t) (Support $actual) $c $a)
                   (if (and (== $claimed $actual)
                            (and (== $o $origin) (and (== $v $via) (== $t $target))))
                     (VerifiedTransport $origin $via $target)
                     (RejectedTransport support-mismatch)))
                  ((PendingTransport $stage $p $why) (PendingTransport $stage $p $why))
                  ($other (RejectedTransport $other)))))))
          ($other (RejectedTransport invalid-packet)))))))

; Carry a finite picture certificate across chosen membership readings,
; keeping origin and target readings visible on both success and refusal.
(= (transport:reading $op $a $b $proof $target)
   (if (not (set:closed (quote ($op $a $b $proof $target))))
     (Unresolved open route)
     (case (set:together $a $b)
       (((JointSet $origin $i $j $rows)
         (if (not (set:check $op $a $b $proof))
           (RefusedReading (Origin $origin) invalid-source-certificate)
           (case (set:carry $op $a $b $proof $target)
             (((Carried $cop $x $y $cert)
               (CarriedReading (Origin $origin) (Target $target) $cop $x $y $cert))
              ($reason
               (BlockedReading (Origin $origin) (Target $target) $op $reason))))))
        ($bad (RefusedReading $bad))))))
