; Classes of worlds for closed positive derivations. The directory
; is shared by the compared questions. Indices are local codes, not
; global source identities or counts of independent evidence.
!(import! &self compact)
!(import! &self relay (reverse))
!(import-as! &self evidence ev)
!(import! &self set)

(= (stock:ids $p)
   (case $p
     (((Given $x) (cons-atom $x ()))
      ((Via $edge $q) (cons-atom $edge (stock:ids $q)))
      ((Either $a $b) (set:cat (stock:ids $a) (stock:ids $b)))
      ((Both $a $b) (set:cat (stock:ids $a) (stock:ids $b))))))

(= (stock:code $tags $p)
   (foldl-atom (range-atom 0 (set:pos $tags $p)) EmptySet $x $i (PairSet EmptySet $x)))

(= (stock:need $key) (quote (Collect (fn s (In $key s)))))
(= (stock:or $a $b) (quote (Collect (fn s (Either (In s $a) (In s $b))))))
(= (stock:and $a $b) (quote (Collect (fn s (Both (In s $a) (In s $b))))))
(= (stock:class $tags $p)
   (case $p
     (((Given $x) (stock:need (stock:code $tags $x)))
      ((Via $edge $q)
        (stock:and (stock:need (stock:code $tags $edge)) (stock:class $tags $q)))
      ((Either $a $b) (stock:or (stock:class $tags $a) (stock:class $tags $b)))
      ((Both $a $b) (stock:and (stock:class $tags $a) (stock:class $tags $b))))))
; Try to restore every missing source in turn. Once restoring a
; source would make the second proof work, later restorations
; cannot make it safe. The result is minimal, not minimum-size.
(= (stock:restore $b $keep $drop)
   (let (Cuts $live $removed)
       (foldl-atom $drop (Cuts $keep ()) $state $x
          (let* (((Cuts $ys $xs) $state) ($more (cons-atom $x $ys)))
             (if (ev:holds $b $more) (Cuts $ys (cons-atom $x $xs)) (Cuts $more $xs))))
      (reverse $removed)))

(= (stock:directory $a $b)
   (foldl-atom (set:cat (stock:ids $a) (stock:ids $b)) () $ids $i (ev:insert $ids $i)))
(= (stock:encode $tags $live)
   (foldl-atom $live EmptySet $acc $x
      (let $k (stock:code $tags $x)
         (quote (Collect (fn s (Either (Same s $k) (In s $acc))))))))

; A withdrawal is checked against the original proof families.
; The compact search is not consulted again.
(= (stock:replay $a $b $edit)
   (if (and (ev:closed $edit) (and (ev:formed $a) (ev:formed $b)))
     (case $edit
       (((Withdraw $xs)
          (let $ids (stock:directory $a $b)
            (if (== (get-metatype $xs) Expression)
              (if (ev:subset $xs $ids)
                (let $live (filter-atom $ids $p (not (ev:has $xs $p)))
                   (Counts (ev:count $a $live) (ev:count $b $live)))
                (Outside directory))
              (Outside edit))))
        ($bad (Outside edit))))
     Unknown))

(= (stock:read $a $b $tags $address)
   (case $address
     ((Included Included)
      ((Fresh False $hits)
         (let* (($ids (stock:ids $a))
                ($keep (map-atom $hits $i (index-atom $ids $i)))
                ($drop (filter-atom $tags $x (not (ev:has $keep $x))))
                ($w (Withdraw (stock:restore $b $keep $drop))))
           (case (stock:replay $a $b $w)
             (((Counts $n 0) (if (> $n 0) $w (Rejected withdrawal)))
              ($other (Rejected withdrawal))))))
      ($other $other))))

; A finite positive family can only depend on the names it mentions.
(= (stock:replace $a $b $budget)
   (if (and (ev:formed $a) (ev:formed $b))
      (let* (($ids (stock:directory $a $b))
             ($left (stock:class $ids $a)) ($right (stock:class $ids $b)))
          (stock:read $a $b $ids (compact:separate $left $right $budget)))
      Unknown))
(= (stock:observe $p $live $budget)
   (if (ev:cut $p $live)
      (let* (($ids (foldl-atom (stock:ids $p) () $acc $i (ev:insert $acc $i)))
             ($here (filter-atom $ids $i (ev:has $live $i)))
             ($world (stock:encode $ids $here))
             ($rule (stock:class $ids $p)))
          (compact:ask (Member $world $rule) $budget))
      Unknown))

; Send the directory. Reconstruct the expressions independently
; from the original explanations, not from an alleged translation.
(= (stock:publish $a $b $budget)
   (if (and (ev:formed $a) (ev:formed $b))
      (let* (($ids (stock:directory $a $b))
             ($left (stock:class $ids $a)) ($right (stock:class $ids $b))
             ($result (compact:publish (Subset $left $right) $budget)))
         (case $result
           (((Decision Subset $bit $article $fills) (quote (ComparisonAt $ids $result)))
            ($other $other))))
      Unknown))
