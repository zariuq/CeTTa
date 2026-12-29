; A checked page supplies both operations to the receiver. A path or
; a closed set of states cannot install a replacement operation.
!(import! &self theory)
!(import! &self reach)

(= (alike:page? $value)
   (case $value (((Places $data $sorts $paths $laws $shape) True) ($other False))))
(= (alike:typed? $plan)
   (case $plan (((Plan $s $g $a $b $f $k $page) (alike:page? $page)) ($other False))))

; A completed finite graph can have a cycle. These observations ask for
; its vertices only. A partial set of vertices cannot certify absence.
(= (alike:answers $program $request)
   (case (theory:command-text $program $request)
     (((Command $image)
       (let $result (transform:outcomes $image "outcomes=answer")
         (case (alike:last $result)
           (((explored (states $s) (work $w) (finished true) (cycle $cyclic) (other-outcomes $other))
             (let* (($rows (filter-atom $result $r (== (car-atom $r) outcome)))
                    ($values (map-atom $rows (outcome (answer $value)) $value)))
               (if (theory:closed $values) (Values (unique-atom $values)) (Pending output))))
            ($other (Pending step))))))
      ($bad (Invalid command)))))

(= (alike:formed (Places $data $sorts $paths $laws $shape) $term)
   (if (not (theory:closed $term)) (Invalid open)
     (case (alike:answers $sorts (quote (place-sort $term)))
       (((Values ()) (Invalid term))
        ((Values ($sort)) (Formed $sort))
        ((Values $more) (Invalid ambiguous-sort))
        ($other $other)))))

(= (alike:vertices $paths $op $type $term)
   (alike:answers $paths
     (quote (stage.visit $op $type (e. $term) every nil (keep (a. (b. (c. c))) reached)))))

; Restrict representatives to closed, well-formed spellings. Equation
; moves can change the spelling of an earlier dependent index. A later
; field must still check at the resulting type.
(= (alike:representative $plan $type $term)
   (let* (((Plan $f $gs $r $s $fs $ks $page) $plan)
          ((Places $meta $sorts $paths $laws $shape) $page))
     (if (== $laws Literal) (Point (alike:clean $plan () $term))
       (case (alike:vertices $paths eq $type $term)
         (((Values $class)
           (let* (($values (map-atom $class (at $sort $t) (alike:clean $plan () $t)))
                  ($order (sort-atom (unique-atom $values))))
             (foldl-atom $order (Invalid term) $state $value
               (case $state
                 (((Invalid term) (case (alike:formed $page $value)
                     (((Formed $s) (Point $value)) ($other $other))))
                  ($other $state))))))
          ($other $other))))))

(= (alike:point $plan $term)
   (if (alike:odd-below Typed () $term) (Invalid names)
     (case (alike:formed (index-atom $plan 7) $term)
       (((Formed $type) (alike:representative $plan $type $term))
        ($issue $issue)))))

(= (alike:observed-steps $page $term)
   (let* (((Places $data $objects $paths $laws $shape) $page)
          ($plan (alike:places $page)))
     (case (alike:formed $page $term)
       (((Formed $type)
         (case (alike:vertices $paths step $type $term)
           (((Values $edges)
             (foldl-atom $edges (Steps) $state (at $type2 $target)
               (if (== $state None) None
                 (case (alike:representative $plan $type2 $target)
                   (((Point $t) (alike:add $t $state)) ($bad None))))))
            ($bad None))))
        ($bad None)))))

; Only a family of unconditional head changes on distinct, unchanged
; arguments can enter the bag. Other pages keep the whole term, so a
; dependent port, shared argument or guard can inspect every sibling.
(= (alike:places $page)
   (let* (((Places $text $sorts $paths $laws $shape) $page)
          ($forms (theory:records $text))
          ($kinds (map-atom (filter-atom $forms $r (== (car-atom $r) collection)) $r (alike:kind $r))))
     (case (if (alike:reserved $forms) Whole $shape)
       (((Independent $moves $frames)
         (let* (($links (map-atom $moves (Turn $a $b $n) (Link $a $b $n False None)))
                ($groups (alike:linked-groups $links () $frames $kinds))
                ($heads (map-atom $moves (Turn $a $b $n) $a)))
           (Plan ((Dependent)) $groups $heads () $frames $kinds $page)))
        (Whole (Plan ((Dependent)) () () () () $kinds $page))))))

(= (alike:typed-plan $page $x)
   (let $plan (alike:places $page)
     (case (alike:point $plan $x) (((Point $term) $plan) ($other $other)))))

; Pick a matching head for each hole in tree order. No term moves out
; of its binder. Two such assignments differ only by a permutation of
; independent sites, which commutes with every permitted head change.
(= (alike:restore $groups $heads $term)
   (if (not (alike:term $term)) (Filled $heads $term)
     (let* ((($op $args) (decons-atom $term))
            ($members (filter-atom $groups (Group $w $n $seen $options)
                         (== (alike:hole $options) $op))))
       (case $members
         ((((Group $w $n $seen $choices))
           (foldl-atom $choices Missing $found $name
             (if (not (== $found Missing)) $found
               (let* (($value (cons-atom $name $args))
                      ($part (alike:shown "is " $groups $value))
                      ($tail (alike:without $part $heads)))
                 (if (== $tail None) Missing (Filled $tail $value))))))
          (() (foldl-atom $term (Filled $heads ()) $state $field
                (case $state
                  (((Filled $unused $ready)
                    (case (alike:restore $groups $unused $field)
                      (((Filled $more $x) (Filled $more (union-atom $ready (cons-atom $x ()))))
                       ($bad Missing))))
                   ($bad Missing)))))
          ($other Missing))))))

(= (alike:class-steps $plan $state)
   (let* (((Plan $s $groups $a $b $frames $kinds $page) $plan)
          ((alike:Crowd $bag $term) $state)
          ($heads (cdr-atom $bag))
          ($restored (if (== $groups ()) (Filled $heads $term) (alike:restore $groups $heads $term))))
     (case $restored
       (((Filled () $x)
         (if (== $state (alike:apart $plan $x))
           (case (alike:observed-steps $page $x)
             ((None Silence)
              ($steps (unique-atom (map-atom (cdr-atom $steps) $t (alike:apart $plan $t))))))
           Silence))
        ($bad Silence)))))

(= (alike:project $plan $x)
   (case (alike:point $plan $x)
     (((Point $t) (alike:apart $plan $t)) ($issue $issue))))
(= (alike:typed-query $plan $start $goal $action)
   (case ((alike:point $plan $start) (alike:point $plan $goal))
     ((((Point $s) (Point $g))
       (let* (($map (Asked (fn state (alike:class-steps $plan state))))
              ($page (index-atom $plan 7)))
         (case $action
           (((Search $budget) (reach:explore $map (alike:apart $plan $s) (alike:apart $plan $g) $budget))
            ((Review $report) (reach:check $map (alike:apart $plan $s) (alike:apart $plan $g) $report))
            ((Exact $budget) (alike:way $plan () None $s $g $budget))
            ((ReviewExact $report)
             (if (== (reach:kind $report) Path)
                (reach:check (Asked (fn term (alike:cleaned $page $plan term))) $s $g $report)
                (if (and (== (reach:kind $report) Never)
                         (foldl-atom (cdr-atom $report) True $ok $pair
                           (case $pair (((Not () None $a $b) $ok) ($other False)))))
                    (alike:check-by $page $plan $s $g $report)
                    (if (== $report Unknown) Unknown (Rejected report)))))))))
      (((Invalid $why) $other) (Invalid $why))
      (($other (Invalid $why)) (Invalid $why))
      ($other Unknown))))

(= (alike:typed-check $page $s $g $review)
   (case (alike:typed-query (alike:places $page) $s $g $review)
     (((Invalid $why) (Rejected $why)) ($result $result))))
(= (alike:typed-lift $page $start $path)
   (let $plan (alike:places $page)
     (case (alike:point $plan $start)
       (((Point $s)
         (if (and (> (size-atom $path) 1) (== (index-atom $path 1) (alike:apart $plan $s)))
             (alike:lift-by $page $plan $s $path) (Stuck $s)))
        ($bad $bad)))))
