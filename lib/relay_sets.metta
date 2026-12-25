; A picture is a point and a complete table of successor occurrences.
; Rows are ordered; only the material reading forgets positions and
; duplicates. Edges go from container to member. Indices start at zero.
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

; Case analysis can instantiate variables. When receiving a proposed
; judgement check closure BEFORE selecting an arm by unification.
(= (set:closed $value)
   (case (scope:generalize $value)
      (((Contextual 0 $term) True) ($other False))))

(= (set:nat $x)
   (if (== (get-metatype $x) Grounded)
      (let $bits (integer:bit-length $x)
         (if (== (get-metatype $bits) Grounded) (>= $x 0) False))
      False))
(= (set:ordinal-rows $n)
   (map-atom (range-atom 0 (+ $n 1)) $i (range-atom 0 $i)))
(= (set:ordinal $n)
   (if (set:nat $n) (Picture $n (set:ordinal-rows $n)) (Invalid ordinal)))

(= (set:index $x $size) (if (set:nat $x) (< $x $size) False))
(= (set:table $root $rows)
   (if (== (get-metatype $rows) Expression)
      (let $size (size-atom $rows)
        (and (set:index $root $size)
             (foldl-atom $rows True $ok $row
               (if (and $ok (== (get-metatype $row) Expression))
                 (foldl-atom $row True $valid $i (and $valid (set:index $i $size)))
                 False)))) False))
(= (set:indices $xs) (range-atom 0 (size-atom $xs)))
(= (set:cat $xs $ys) (foldl-atom (reverse $xs) $ys $t $x (cons-atom $x $t)))
(= (set:shift $rows $n) (map-atom $rows $r (map-atom $r $i (+ $i $n))))
(= (set:pos $xs $x)
   (foldl-atom (set:indices $xs) Missing $answer $i
     (if (== (index-atom $xs $i) $x) $i $answer)))

; Least fixed point, starting with no accessible nodes. Cycles elsewhere
; in the presentation do not disqualify an accessible point.
(= (set:accessible $root $rows $known $remaining)
   (if (== $remaining 0) False
     (let $next (filter-atom (set:indices $rows) $i
                  (ev:subset (index-atom $rows $i) $known))
       (if (ev:has $next $root) True
         (if (== $next $known) False
             (set:accessible $root $rows $next (- $remaining 1)))))))
(= (set:interpret $p $mode)
   (if (and (set:closed $p) (set:closed $mode))
      (set:admit $p $mode) (Unresolved open picture)))
(= (set:admit $p $mode)
   (case $p
     (((Picture $i $rows)
        (if (set:table $i $rows)
           (if (ev:has (aczel compact) $mode) (Material $mode $i $rows)
             (if (ev:has (common foundation) $mode)
               (if (set:accessible $i $rows () (size-atom $rows)) (Material $mode $i $rows)
                  (Outside $mode cyclic))
               (Unresolved interpretation $mode)))
           (Invalid picture)))
      ($else (Invalid picture)))))
(= (set:read $x)
   (if (set:closed $x) (set:read-closed $x) (Unresolved open picture)))
(= (set:read-closed $x)
   (case $x
     (((Material $mode $i $rows) (set:admit (Picture $i $rows) $mode))
      ((Picture $i $rows) (set:admit $x common))
      ((Shadow $d $tables) (Unresolved horizon $d))
      ((Outside $mode $why) $x)
      ((Unresolved $kind $what) $x)
      ($other (Invalid picture)))))
(= (set:empty) (Picture 0 (())))

; One common numbering for both graphs. A colour is the first position
; of a row signature in the dictionary of this round. Colours have no
; meaning outside that comparison.
(= (set:intern $dict $key)
   (if (ev:has $dict $key) $dict (set:cat $dict (cons-atom $key ()))))
(= (set:step $rows $classes)
   (let* (($keys (map-atom $rows $r
                    (ev:union () (map-atom $r $i (index-atom $classes $i)))))
          ($dict (foldl-atom $keys () $seen $key (set:intern $seen $key))))
     (map-atom $keys $key (set:pos $dict $key))))
(= (set:initial $rows) (map-atom $rows $r 0))
(= (set:stable $rows $cs)
   (let $next (set:step $rows $cs)
      (if (== $cs $next) $cs (set:stable $rows $next))))

; A common value may be included in any reading. Changing an explicit
; policy is a new interpretation of the original picture, not a cast.
(= (set:mode $a $b)
   (if (== $a common) $b
     (if (or (== $b common) (== $a $b)) $a (Unresolved comparison ($a $b)))))
(= (set:together $p $q)
   (case (set:read $p)
     (((Material $a $i $xs)
       (case (set:read $q)
         (((Material $b $j $ys)
           (let $mode (set:mode $a $b)
             (if (== (get-metatype $mode) Symbol)
                (JointSet $mode $i (+ $j (size-atom $xs))
                  (set:cat $xs (set:shift $ys (size-atom $xs)))) $mode)))
          ($bad $bad))))
      ($bad $bad))))
(= (set:pair $a $b)
   (case (set:together $a $b)
     (((JointSet $mode $i $j $rows)
       (Material $mode (size-atom $rows) (set:cat $rows (($i $j)))))
      ($other $other))))
(= (set:union $a)
   (case (set:read $a)
     (((Material $mode $i $rows)
        (let $members (foldl-atom (index-atom $rows $i) () $xs $j
                         (set:cat $xs (index-atom $rows $j)))
          (Material $mode (size-atom $rows) (set:cat $rows (cons-atom $members ())))))
      ($other $other))))
(= (set:occurrences $a)
   (case (set:read $a)
     (((Material $mode $i $rows)
       (let $row (index-atom $rows $i)
         (map-atom (set:indices $row) $k (Occurrence $i member $k (index-atom $row $k)))))
      ($other $other))))

; A separating round is finite negative evidence. Agreement at the
; requested horizon is not equality. Stability of the WHOLE partition
; is a bisimulation, even on cyclic presentations.
(= (set:round $op $i $j $rows $cs $depth $budget)
   (let* (($target (index-atom $cs $i))
          ($row (index-atom $rows $j))
          ($matches (if (== $op Equal)
             (if (== $target (index-atom $cs $j)) (0) ())
             (filter-atom (set:indices $row) $k
               (== $target (index-atom $cs (index-atom $row $k)))))))
      (if (== $matches ()) (No (Separated $depth $cs))
        (if (== $budget 0) (Open $depth $cs)
          (let $next (set:step $rows $cs)
            (if (== $next $cs)
               (Yes (Bisimulation $cs $matches))
               (set:round $op $i $j $rows $next (+ $depth 1) (- $budget 1))))))))
(= (set:compare $op $a $b $budget)
   (case (set:together $a $b)
     (((JointSet $mode $i $j $rows)
        (if (and (ev:has (Equal Member) $op) (set:nat $budget))
            (set:round $op $i $j $rows (set:initial $rows) 0 $budget)
            (Invalid comparison)))
      ($other $other))))
(= (set:decide $op $a $b)
   (case (set:together $a $b)
     (((JointSet $mode $i $j $rows)
       (set:round $op $i $j $rows (set:initial $rows) 0 (size-atom $rows)))
      ($other $other))))
(= (set:explain $judgment)
   (if (set:closed $judgment) (set:explain-closed $judgment) (Unresolved open judgment)))
(= (set:explain-closed $judgment)
   (case $judgment
     (((Equal $a $b) (set:decide Equal $a $b))
      ((Member $a $b) (set:decide Member $a $b))
      ($other (Invalid judgment)))))
(= (set:answer $v)
   (case $v (((Yes $e) True) ((No $e) False) ($other $other))))
(= (set:equal $a $b) (set:ask (quote (Equal $a $b))))
(= (set:member $a $b) (set:ask (quote (Member $a $b))))
(= (set:subset $a $b) (set:ask (quote (Subset $a $b))))

; A power has one row per subset of the material support, never
; per subset of edge occurrences. Evaluate a membership question
; symbolically using subset when enumeration is not wanted.
(= (set:representatives $row $cs)
   (let (Reps $seen $back)
        (foldl-atom $row (Reps () ()) (Reps $ids $out) $j
          (let $id (index-atom $cs $j)
            (if (ev:has $ids $id) (Reps $ids $out)
              (Reps (cons-atom $id $ids) (cons-atom $j $out)))))
     $back))
(= (set:power $p)
   (case (set:read $p)
     (((Material $mode $i $rows)
       (let* (($cs (set:stable $rows (set:initial $rows)))
              ($reps (set:representatives (index-atom $rows $i) $cs))
              ($subsets (foldl-atom $reps (()) $sets $j
                  (set:cat $sets (map-atom $sets $s (cons-atom $j $s)))))
              ($n (size-atom $rows))
              ($m (+ $n (size-atom $subsets))))
          (Material $mode $m (set:cat $rows
             (set:cat $subsets (cons-atom (range-atom $n $m) ()))))))
      ($other $other))))
(= (set:finite-subset $a $b)
   (case (set:together $a $b)
     (((JointSet $mode $i $j $rows)
       (let $cs (set:stable $rows (set:initial $rows))
          (ev:subset (map-atom (index-atom $rows $i) $x (index-atom $cs $x))
                     (map-atom (index-atom $rows $j) $y (index-atom $cs $y)))))
      ($other $other))))

; Check a positive certificate independently of the refinement
; schedule. Its blocks must be a bisimulation, not necessarily
; the largest one. Matching ports are checked against the source.
(= (set:check-blocks $rows $cs)
   (if (== (get-metatype $cs) Expression)
      (and (== (size-atom $cs) (size-atom $rows))
        (foldl-atom $cs True $ok $v (and $ok (set:nat $v)))) False))
(= (set:check-step $rows $cs)
   (let $keys (map-atom $rows $row
                 (ev:union () (map-atom $row $i (index-atom $cs $i))))
     (foldl-atom (set:indices $rows) True $ok $i
       (and $ok (foldl-atom (range-atom 0 $i) True $match $j
         (and $match (or (not (== (index-atom $cs $i) (index-atom $cs $j)))
                         (== (index-atom $keys $i) (index-atom $keys $j)))))))))
(= (set:check $op $a $b $certificate)
   (if (and (set:closed $certificate) (ev:has (Equal Member) $op))
       (set:check-closed $op $a $b $certificate) False))
(= (set:check-closed $op $a $b $certificate)
   (case (set:together $a $b)
     (((JointSet $m $i $j $rows)
       (case $certificate
         (((Yes (Bisimulation $cs $hits))
           (if (set:check-blocks $rows $cs)
             (and (set:check-step $rows $cs)
               (let* (($row (index-atom $rows $j)) ($key (index-atom $cs $i)))
                 (case $op
                   ((Equal (and (== $hits (0)) (== $key (index-atom $cs $j))))
                    (Member (and (not (== $hits ()))
                       (== $hits (filter-atom (set:indices $row) $k
                          (== (index-atom $cs (index-atom $row $k)) $key)))))
                    ($other False))))) False))
          ((No (Separated $d $cs))
            (and (ev:has (Equal Member) $op) (== $certificate (set:compare $op $a $b $d))))
          ($bad False))))
      ($bad False))))

; Freeze the graph in ONE read. Keep every original fact (including
; notes and port ranks) beside the projection. Only a declared role
; from the chosen sort to itself is a membership presentation.
(= (set:snapshot $g $type $role)
   (set:project (answers:values (reify (get-atoms $g))) $type $role))
(= (set:project $facts $type $role)
   (let* (($ids (foldl-atom $facts () $acc $fact
                     (case $fact
                       (((Node $id $sort $data)
                           (if (== $sort $type) (cons-atom $id $acc) $acc))
                        ($other $acc)))))
          ($laws (foldl-atom $facts () $acc $fact
                     (case $fact
                       (((Role $from $name $to $mode)
                           (if (and (== $from $type) (== $role $name))
                              (cons-atom (Link $to $mode) $acc) $acc))
                        ($other $acc))))))
      (case $laws
        ((((Link $dest $law))
           (if (and (and (== $dest $type) (ev:has (set bag sequence) $law))
                    (and (ev:has $facts (Kind $type))
                         (== (size-atom $ids) (size-atom (ev:union () $ids)))))
              (let $rows (map-atom $ids $i
                      (set:ports $facts $ids $role $i $law))
                 (if (set:table 0 $rows)
                     (Frame $type $role $ids $rows $facts)
                     (Invalid ports)))
              (Invalid graph)))
         ($other (Invalid role))))))
(= (set:ports $facts $ids $role $i $law)
   (let* (($ports (foldl-atom $facts () $acc $fact
                     (case $fact
                       (((Port $from $name $rank $end)
                           (if (and (== $from $i) (== $name $role))
                              (cons-atom (To $rank (set:pos $ids $end)) $acc) $acc))
                        ($other $acc)))))
          ($ranks (map-atom $ports (To $k $to) $k))
          ($ends (map-atom (sort-atom $ports) (To $k $to) $to)))
     (if (and (== (size-atom $ports) (size-atom (ev:union () $ranks)))
              (or (not (== $law set))
                  (== (size-atom $ends) (size-atom (ev:union () $ends)))))
        $ends Invalid)))
(= (set:at $frame $id $mode)
    (case $frame
      (((Frame $type $role $ids $rows $facts)
         (set:interpret (Picture (set:pos $ids $id) $rows) $mode))
       ($other (Invalid frame)))))

; A power may also be left symbolic. Its membership rule is exactly
; inclusion in the underlying set, not inclusion of port identifiers.
(= (set:ask $query)
   (if (set:closed $query) (set:ask-closed $query) (Unresolved open question)))
(= (set:ask-closed $query)
   (case $query
     (((Member $x (CompactClass $f)) (set:in-class $x $f))
      ((Member $x (Power $y)) (set:ask-closed (Subset $x $y)))
      ((Member (CompactClass $f) $y)
        (if (and (set:positive $f) (set:compact? $y))
          (set:in-point $f (set:cover $f) $y) (Unresolved compact parameter)))
      ((Subset (CompactClass $f) $y) (set:class-compare Subset (CompactClass $f) $y))
      ((Subset $x (CompactClass $f)) (set:class-compare Subset $x (CompactClass $f)))
      ((Subset $x $y) (set:finite-subset $x $y))
      ((Equal (CompactClass $f) $y) (set:class-compare Equal (CompactClass $f) $y))
      ((Equal $x (CompactClass $f)) (set:class-compare Equal $x (CompactClass $f)))
      ((Member $x $y) (set:answer (set:decide Member $x $y)))
      ((Equal $x $y) (set:answer (set:decide Equal $x $y)))
      ($other (Unresolved question $query)))))

; Positive unary comprehension in the compact interpretation. A class
; is queried by its defining predicate, never by listing its extension.
; Parameters are finite pictures. No arbitrary negation or reflection.
(= (set:compact? $p)
   (case (set:read $p)
     (((Material $m $i $rs) (ev:has (common compact) $m))
      ($other False))))
(= (set:positive $f)
   (case $f
      ((All True)
       (Self True)
       ((Contains $p) (set:compact? $p))
       ((Inside $p) (set:compact? $p))
       ((Is $p) (set:compact? $p))
       ((Both $p $q) (and (set:positive $p) (set:positive $q)))
       ((Either $p $q) (and (set:positive $p) (set:positive $q)))
       ($other False))))
(= (set:comprehend $f)
   (if (set:closed $f)
       (if (set:positive $f) (CompactClass $f) (Outside compact comprehension))
       (Unresolved open comprehension)))
(= (set:holds $x $f)
   (case $f
      ((All True)
       (Self (set:member $x $x))
       ((Contains $p) (set:member $p $x))
       ((Inside $p) (set:member $x $p))
       ((Is $p) (set:equal $x $p))
       ((Both $p $q) (and (set:holds $x $p) (set:holds $x $q)))
       ((Either $p $q) (or (set:holds $x $p) (set:holds $x $q)))
       ($other (Outside compact comprehension)))))
(= (set:in-class $x $f)
   (if (set:positive $f)
     (case $x
       (((CompactClass $g)
           (if (set:positive $g)
               (set:class-test $g (set:cover $g) Auto $f)
               (Outside compact comprehension)))
        ($other (if (set:compact? $x) (set:holds $x $f)
            (Unresolved compact parameter)))))
     (Outside compact comprehension)))

; A finite upper bound is not an enumeration of all sets. One bound
; suffices for an intersection; a union needs bounds on both sides.
; In this fragment every unbounded case contains the local universe.
(= (set:points $picture)
   (let (Material $mode $i $rows) (set:read $picture)
      (map-atom (index-atom $rows $i) $child (Material compact $child $rows))))
(= (set:cover $q)
   (case $q
     ((All Broad)
      (Self Broad)
      ((Contains $p) Broad)
      ((Is $p) (cons-atom $p ()))
      ((Inside $p) (set:points $p))
      ((Both $p $r) (let $xs (set:cover $p) (if (== $xs Broad) (set:cover $r) $xs)))
      ((Either $p $r)
         (let* (($xs (set:cover $p)) ($ys (set:cover $r)))
            (if (or (== $xs Broad) (== $ys Broad)) Broad (ev:union $xs $ys)))))))
(= (set:matches-point $q $bound $point)
   (if (== $bound Broad) False
     (and (foldl-atom $bound True $ok $p
            (if (and $ok (set:holds $p $q)) (set:member $p $point) $ok))
          (foldl-atom (set:points $point) True $ok $a (and $ok (set:holds $a $q))))))
(= (set:in-point $q $bound $point)
   (if (== $bound Broad) False
      (foldl-atom (set:points $point) False $ok $p
         (if $ok True (set:matches-point $q $bound $p)))))

; A finite class is a self-member exactly when a retained candidate
; equals it. In the broad case the only positive atoms besides Self
; and All are Contains tests. These persist when adjoining the point
; to itself. Thus a hit with the flag set supplies an actual witness.
(= (set:diagonal $q $bound)
   (if (== $bound Broad) (set:class-test $q Broad True $q)
     (foldl-atom $bound False $ok $p
       (if $ok True
         (if (set:holds $p $q) (set:matches-point $q $bound $p) False)))))
(= (set:class-test $q $bound $flag $test)
   (case $test
     ((All True)
      (Self (if (== $flag Auto) (set:diagonal $q $bound) $flag))
      ((Is $p) (set:matches-point $q $bound $p))
      ((Inside $p) (set:in-point $q $bound $p))
      ((Contains $p) (set:holds $p $q))
      ((Both $p $r) (if (set:class-test $q $bound $flag $p)
                        (set:class-test $q $bound $flag $r) False))
      ((Either $p $r) (if (set:class-test $q $bound $flag $p)
                        True (set:class-test $q $bound $flag $r))))))

; To show A is a subclass of B it suffices to check points named in
; A, and the positive demands under which A can hold on a fresh point.
(= (set:mentions $f)
   (case $f
      (((Is $p) (cons-atom $p ()))
       ((Contains $p) (cons-atom $p ()))
       ((Inside $p) (set:points $p))
       ((Both $p $q) (ev:union (set:mentions $p) (set:mentions $q)))
       ((Either $p $q) (ev:union (set:mentions $p) (set:mentions $q)))
       ($else ()))))
(= (set:requirements $f)
   (case $f
      ((All ((Demand False ())))
       (Self ((Demand True ())))
       ((Contains $p) (cons-atom (Demand False (cons-atom $p ())) ()))
       ((Is $p) ()) ((Inside $p) ())
       ((Both $p $q)
        (let $right (set:requirements $q)
          (foldl-atom (set:requirements $p) () $ds (Demand $a $xs)
             (foldl-atom $right $ds $out (Demand $b $ys)
               (cons-atom (Demand (or $a $b) (ev:union $xs $ys)) $out)))))
       ((Either $p $q) (ev:union (set:requirements $p) (set:requirements $q))))))
(= (set:forces (Demand $loop $terms) $q)
   (case $q
     ((All True) (Self $loop)
      ((Is $a) False) ((Inside $a) False)
      ((Contains $a) (foldl-atom $terms False $hit $p (if $hit True (set:equal $a $p))))
      ((Both $a $b) (if (set:forces (Demand $loop $terms) $a)
                        (set:forces (Demand $loop $terms) $b) False))
      ((Either $a $b) (if (set:forces (Demand $loop $terms) $a)
                        True (set:forces (Demand $loop $terms) $b))))))
(= (set:inclusion $a $b)
   (let $named (foldl-atom (set:mentions $a) Included $state $p
                  (if (== $state Included)
                     (if (and (set:holds $p $a) (not (set:holds $p $b)))
                         (Named $p) Included)
                     $state))
     (if (== $named Included)
       (foldl-atom (set:requirements $a) Included $state $r
          (if (== $state Included)
              (if (set:forces $r $b) Included $r)
              $state))
       $named)))

(= (set:express $x)
   (case $x
      (((CompactClass $q) (if (set:positive $q) (Admitted $q) (Outside compact comprehension)))
       ($p (if (set:compact? $p) (Admitted (Inside $p)) (Unresolved compact parameter))))))
(= (set:class-compare $op $x $y)
   (case (set:express $x)
     (((Admitted $a)
       (case (set:express $y)
         (((Admitted $b)
           (if (== (set:inclusion $a $b) Included)
               (if (== $op Equal) (== (set:inclusion $b $a) Included) True)
               False))
          ($other $other))))
      ($bad $bad))))

; A chain with n edges has n+1 distinct suffixes. No vertex in a
; picture with at most n nodes can be equal to its head. Make the
; marker an extra child so neither an old point nor one of its
; children can equal the new root.
(= (set:marker $avoid)
   (let $n (foldl-atom $avoid 0 $prev $p
              (let* (((Material $mode $i $rows) (set:read $p))
                     ($size (size-atom $rows)))
                (if (> $size $prev) $size $prev)))
     (Material compact $n (cons-atom () (map-atom (range-atom 0 $n) $k ($k))))))
(= (set:include-picture (Forest $heads $rows) $p)
   (let* (((Material $mode $root $rs) (set:read $p))
          ($n (size-atom $rows)))
      (Forest (cons-atom (+ $n $root) $heads)
              (set:cat $rows (set:shift $rs $n)))))
(= (set:supply $loop $terms $avoid)
   (let* (($extra (set:marker (set:cat $terms $avoid)))
          ((Forest $heads $rows)
            (foldl-atom (cons-atom $extra $terms) (Forest () ()) $trees $p
                (set:include-picture $trees $p)))
          ($n (size-atom $rows))
          ($root (if $loop (cons-atom $n $heads) $heads)))
     (Material compact $n (set:cat $rows (cons-atom $root ())))))

(= (set:contrast $a $b $p)
   (if (and (set:holds $p $a) (not (set:holds $p $b)))
       (Counterexample $p)
       (Invalid separation)))
(= (set:separate $x $y)
   (if (set:closed (quote ($x $y)))
     (case ((set:express $x) (set:express $y))
       ((((Admitted $a) (Admitted $b))
          (case (set:inclusion $a $b)
            ((Included Included)
             ((Named $p) (set:contrast $a $b $p))
             ((Demand $loop $terms)
               (set:contrast $a $b (set:supply $loop $terms (set:mentions $b)))))))
        ($bad (Outside compact comparison))))
     (Unresolved open question)))
