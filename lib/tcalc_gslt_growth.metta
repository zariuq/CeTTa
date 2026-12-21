; Derive common-stage probes from neighbouring maps or from an arrow listing.
!(import! &self "tcalc_gslt_separation.metta")

; Enumerating a word needs only its destination. Its observer checks
; the action of every hop when the word is used, including on replay.
(= (gslt:hop-target $stage $hop $library)
   (case $hop
     (((to $dest $map) (Ok $dest))
      ($derived (case (gslt:route-arrow $stage $derived $library)
                  (((Ok $next $map) (Ok $next)) ($bad $bad)))))))

; Keep one entry per rank. An identity contributes a rank with no route hop.
(= (gslt:sequence-prefix $advance (GrowthPrefix $rank $stage $reverse) $through $library)
   (if (== $rank $through) (Ok (GrowthPrefix $rank $stage $reverse))
       (case (collapse ($advance $rank $stage))
         (((stay)
           (gslt:sequence-prefix $advance
             (GrowthPrefix (+ $rank 1) $stage (LCons (StageAt $stage stay) $reverse)) $through $library))
          (($hop)
           (case (gslt:hop-target $stage $hop $library)
             (((Ok $next)
               (gslt:sequence-prefix $advance
                 (GrowthPrefix (+ $rank 1) $next (LCons (StageAt $next $hop) $reverse)) $through $library))
              ($bad $bad))))
          ($other (gslt:refused "a growth sequence needs one next hop at each rank" ($rank $other)))))))

(= (gslt:sequence-hops LNil $route) $route)
(= (gslt:sequence-hops (LCons (StageAt $stage $hop) $rest) $route)
   (gslt:sequence-hops $rest (if (== $hop stay) $route (cons-atom $hop $route))))

(= (gslt:sequence-route $reverse $count)
   (cons-atom via (gslt:sequence-hops (gslt:take $count $reverse) ())))

(= (gslt:sequence-probe (SequenceProbes $advance (GrowthPrefix $rank $stage $known) $left $right $library) $index)
   (case (gslt:sequence-prefix $advance (GrowthPrefix $rank $stage $known) (+ $rank $index) $library)
     (((Ok (GrowthPrefix $end $common $reverse))
       (some (probe $common (gslt:sequence-route $reverse (- $end $left))
                            (gslt:sequence-route $reverse (- $end $right)))))
      ($bad $bad))))

(= (gslt:sequence-endpoint (GrowthPrefix $rank $stage $reverse) (at $index $sort $term))
   (let (some (StageAt $named $hop)) (gslt:nth $reverse (- $rank $index))
     (at $named $sort $term)))

(= (gslt:sequence-query $advance $initial
       (at $left $a $from) (at $right $b $to) $library)
   (if (and (gslt:stage-search-natural $left) (gslt:stage-search-natural $right))
       (case (gslt:sequence-prefix $advance
                (GrowthPrefix 0 $initial (LCons (StageAt $initial stay) LNil)) (gslt:max $left $right) $library)
         (((Ok $prefix)
           (Ok
             (with-argument gslt:sequence-probe (SequenceProbes $advance $prefix $left $right $library))
             (gslt:sequence-endpoint $prefix (at $left $a $from))
             (gslt:sequence-endpoint $prefix (at $right $b $to))))
          ($bad $bad)))
       (gslt:refused "sequence endpoints need natural stage ranks" ($left $right))))

(= (gslt:search-transform-sequence $advance $initial $left $right $library $rounds)
   (case (gslt:sequence-query $advance $initial $left $right $library)
     (((Ok $probes $a $b) (gslt:search-transform-stages $probes $a $b $library $rounds))
      ($bad $bad))))

(: gslt:check-transform-sequence
   (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-sequence $advance $initial $left $right $receipt $library $work)
   (case (gslt:sequence-query $advance $initial $left $right $library)
     (((Ok $probes $a $b) (gslt:check-transform-stages $probes $a $b $receipt $library $work))
      ($bad $bad))))

; Rank zero names the empty route. Other ranks pair a first arrow index
; with a smaller tail rank.
(= (gslt:route-word-at $rank)
   (if (== $rank 0) LNil
       (let (Pair $first $tail) (gslt:route-pair-at (- $rank 1) 0)
         (LCons $first (gslt:route-word-at $tail)))))

(= (gslt:listed-route $arrows $stage LNil $reverse $library)
   (Ok $stage (cons-atom via (gslt:list-to-tuple (gslt:reverse $reverse)))))
(= (gslt:arrow-at $arrows $index)
   (if (gslt:finite-arrows $arrows)
       (gslt:nth (gslt:receipt-fields arrows $arrows) $index)
       (gslt:stage-probes-at $arrows $index)))
(= (gslt:listed-route $arrows $stage (LCons $index $rest) $reverse $library)
   (case (collapse (gslt:arrow-at $arrows $index))
     ((((some (arrow $from $hop)))
       (if (== $from $stage)
           (case (gslt:hop-target $stage $hop $library)
             (((Ok $next) (gslt:listed-route $arrows $next $rest (LCons $hop $reverse) $library))
              ($bad $bad)))
           none))
      ($other none))))

(= (gslt:diagram-probe (DiagramProbes $arrows $left $right $library) $index)
   (let (Pair $first $second) (gslt:route-pair-at $index 0)
     (case (Pair (gslt:listed-route $arrows $left (gslt:route-word-at $first) LNil $library)
                 (gslt:listed-route $arrows $right (gslt:route-word-at $second) LNil $library))
       (((Pair (Ok $a $via-left) (Ok $b $via-right))
         (if (== $a $b) (some (probe $a $via-left $via-right)) none))
        ($other none)))))

(= (gslt:diagram-probes $arrows (at $left $a $from) (at $right $b $to) $library)
   (with-argument gslt:diagram-probe (DiagramProbes $arrows $left $right $library)))

(= (gslt:search-transform-diagram $arrows $left $right $library $rounds)
   (case (gslt:search-transform-stages (gslt:diagram-probes $arrows $left $right $library)
           $left $right $library $rounds)
     (((not-yet $next)
       (if (gslt:finite-arrows $arrows)
           (let (rounds $first $last $work) $rounds
             (case (gslt:separate-transform-diagram $arrows $left $right $library $work)
               (((separation $p $q) (separation $p $q))
                ($other (not-yet $next)))))
           (not-yet $next)))
      ($result $result))))

(: gslt:check-transform-diagram
   (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-diagram $arrows $left $right $receipt $library $work)
   (case $receipt
     (((separation $p $q)
       (gslt:check-transform-diagram-separation $arrows $left $right $receipt $library $work))
      ($other (gslt:check-transform-stages (gslt:diagram-probes $arrows $left $right $library)
                $left $right $receipt $library $work)))))

; A property of an endpoint needs one outgoing route. Rank finite words
; directly so the search never has to guess a second endpoint or route.
(= (gslt:diagram-visits $arrows (at $stage $sort $term) $library)
   (with-argument gslt:diagram-visit (DiagramVisits $arrows $stage $library)))
(= (gslt:diagram-visits $arrows (at $stage $judgment) $library)
   (with-argument gslt:diagram-visit (DiagramVisits $arrows $stage $library)))

(= (gslt:diagram-visit (DiagramVisits $arrows $stage $library) $index)
   (case (gslt:listed-route $arrows $stage (gslt:route-word-at $index) LNil $library)
     (((Ok $common $via) (some (visit $common $via)))
      ($other none))))

(= (gslt:sequence-visits $advance (at $stage $sort $term) $library)
   (with-argument gslt:sequence-visit (SequenceVisits $advance $stage $library)))
(= (gslt:sequence-visits $advance (at $stage $judgment) $library)
   (with-argument gslt:sequence-visit (SequenceVisits $advance $stage $library)))

(= (gslt:sequence-visit (SequenceVisits $advance $stage $library) $index)
   (case (gslt:sequence-prefix $advance (GrowthPrefix 0 $stage LNil) $index $library)
     (((Ok (GrowthPrefix $end $common $reverse))
       (some (visit $common (gslt:sequence-route $reverse $end))))
      ($bad $bad))))
