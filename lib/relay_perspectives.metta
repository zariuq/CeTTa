; An observer can ask a program for a finite presentation at each depth.
; This promises neither completeness nor access to actual infinite members.
!(import-as! &self evidence ev)

(= (set:picture-at $source $depth)
   (if (set:nat $depth)
      (if (set:closed $source)
        (case $source
          (((Perspectives $generate)
             (let $result ($generate $depth)
               (if (set:closed $result)
                 (case $result
                   (((Unresolved $kind $why) $result)
                    ($picture (set:interpret $picture compact))))
                 (Unresolved open picture))))
           ($value (set:read $value))))
        (Unresolved open observer))
      (Invalid depth)))

; A uniform continuation replaces every unresolved tip by the same
; view. No old rows are lost: projecting back recovers their keys.
; This constructs a possible future, not the next report of a source.
(= (set:fill $view $continuation)
   (if (and (set:shadow? $view) (set:shadow? $continuation))
     (let* (((Shadow $n $top) $view) ((Shadow $k $bottom) $continuation))
        (Shadow (+ $n $k) (if (set:isolated $view) $top (set:cat $top $bottom))))
     (Invalid shadow)))
(= (set:futures $view)
   (if (set:shadow? $view)
     (let* (($stop (set:fill $view (Shadow 1 ((())))))
            ($continue (set:fill $view (Shadow 1 (((0)))))))
       (if (== $stop $continue)
           (Determined $stop)
           (Alternatives $stop $continue)))
     (Invalid shadow)))

; A finite view must not reveal which representative supplied it.
; Number only distinctions at the current frontier. Each row is the
; sorted support of child numbers in the next table. At depth zero
; there is just one possible colour and no public table.
(= (set:pack-level $keys $below)
   (let $dict (ev:union () $keys)
     (Layer (cons-atom $dict $below) (map-atom $keys $key (set:pos $dict $key)))))
(= (set:layers $data $live $d)
   (if (or (== $d 0) (== $live ()))
       (Layer () (set:initial $live))
       (let* ((($rows $later) (case $data
                   (((Repeated $rs) ($rs $data))
                    ((Levels $tables) (let ($now $tail) (decons-atom $tables)
                                          ($now (Levels $tail)))))))
              ($succ (map-atom $live $i (index-atom $rows $i)))
              ($next (foldl-atom $succ () $xs $r (ev:union $xs $r)))
              ((Layer $below $codes) (set:layers $later $next (- $d 1)))
              ($keys (map-atom $succ $r
                       (ev:union () (map-atom $r $j (index-atom $codes (set:pos $next $j)))))))
         (set:pack-level $keys $below))))
(= (set:shadow-at $source $i $depth)
   (let (Layer $tables $labels) (set:layers $source ($i) $depth)
     (Shadow $depth $tables)))
; A supplied shadow must be minimal. Its root is the only first row.
; Every lower class occurs, no unreferenced row can carry hidden data,
; and the terminal frontier has at most the single depth-zero class.
(= (set:valid-tables $d $width $tables)
   (if (or (== $d 0) (== $width 0))
       (and (== $tables ()) (<= $width 1))
       (if (== $tables ()) False
         (let ($rows $tail) (decons-atom $tables)
           (if (not (== (get-metatype $rows) Expression)) False
             (if (and (== (size-atom $rows) $width) (== (ev:union () $rows) $rows))
                (let $ok (foldl-atom $rows True $valid $r
                            (if (== (get-metatype $r) Expression)
                                (and (foldl-atom $r $valid $v $i (and $v (set:nat $i)))
                                     (== (ev:union () $r) $r)) False))
                  (if $ok
                    (let $range (foldl-atom $rows () $out $r (ev:union $out $r))
                      (if (== $range (set:indices $range))
                          (set:valid-tables (- $d 1) (size-atom $range) $tail)
                          False))
                    False))
                False))))))
(= (set:shadow? $value)
   (if (set:closed $value)
     (case $value
       (((Shadow $d $tables)
        (if (and (set:nat $d) (== (get-metatype $tables) Expression))
            (set:valid-tables $d 1 $tables) False))
        ($else False)))
     False))

; A shorter horizon can merge distinctions at every earlier layer.
; Renumber the parents as well; dropping a suffix is not projection.
(= (set:project $view $d)
   (if (not (set:nat $d)) (Invalid depth)
     (if (set:shadow? $view)
       (let (Shadow $k $tables) $view
         (if (> $d $k) (Unresolved horizon $k)
           (set:shadow-at (Levels $tables) 0 $d)))
       (Invalid shadow))))


; A child can be viewed one level less deeply than its parent. The
; parent's other branches never appear in that child's dictionary.
(= (set:children $view)
   (if (set:shadow? $view)
     (let (Shadow $n $tables) $view
       (if (== $n 0) (Unresolved horizon 0)
          (let (($first) $tail) (decons-atom $tables)
            (map-atom $first $i (set:shadow-at (Levels $tail) $i (- $n 1))))))
     (Invalid shadow)))
(= (set:isolated $view)
   (if (set:shadow? $view)
     (let (Shadow $n $tables) $view
       (if (== $n 0) False
         (== (index-atom $tables (- (size-atom $tables) 1)) (()))))
     (Invalid shadow)))
(= (set:probe-view $child $parent)
   (if (and (set:shadow? $child) (set:shadow? $parent))
     (let* (((Shadow $d $cs) $child) ((Shadow $n $ps) $parent))
       (if (== $n (+ $d 1))
          (if (ev:has (set:children $parent) $child)
             (if (set:isolated $child) (Established $d) (Possible $d))
             (Excluded $d))
          (Unresolved horizons ($d $n))))
     (Invalid shadow)))

(= (set:observe $source $depth)
   (if (and (set:closed $source) (set:closed $depth))
      (let $d (case $depth (((Depth $n) $n) ($n $n)))
        (case $source
          (((Shadow $k $ts) (set:project $source $d))
           ($other (set:observe-source $source $d)))))
      (Unresolved open observer)))
(= (set:observe-source $source $depth)
   (case (set:picture-at $source $depth)
     (((Material $mode $i $rows)
       (set:shadow-at (Repeated $rows) $i $depth))
      ($other $other))))

(= (set:refine (Depth $n) $more)
   (if (and (set:nat $more) (set:nat $n)) (Depth (+ $n $more)) (Invalid depth)))

; The earlier stage and its successor must agree when restricted.
; The certificate concerns the supplied stages, not every future one.
(= (set:coherent $old $new $depth)
   (case (set:compare Equal $old $new $depth)
      (((Yes $cert) True)
       ((Open $level $blocks) True)
       ((No $cert) False)
       ($bad $bad))))

; A pair of singleton rows has no branching choice to resolve. Compare
; their children in lockstep. After a fork (or a long unary cycle), the
; ordinary whole-partition comparison handles the remaining depth.
(= (set:walk $rows $i $j $offset $depth)
   (if (== $offset $depth) (AgreeThrough $depth)
     (let* (($x (index-atom $rows $i)) ($y (index-atom $rows $j)))
       (if (or (== $x ()) (== $y ()))
         (if (== $x $y) (AgreeThrough $depth) (DifferentAt (+ $offset 1)))
         (if (and (< $offset (size-atom $rows))
                  (and (== (size-atom $x) 1) (== (size-atom $y) 1)))
           (set:walk $rows (car-atom $x) (car-atom $y) (+ $offset 1) $depth)
           (case (set:round Equal $i $j $rows (set:initial $rows) 0 (- $depth $offset))
             (((No (Separated $k $blocks)) (DifferentAt (+ $offset $k)))
              ((Open $n $cs) (AgreeThrough $depth))
              ((Yes $cert) (AgreeThrough $depth))
              ($bad $bad))))))))
(= (set:distinguish (Depth $d) $p $q)
   (if (set:nat $d)
     (case (set:together (set:picture-at $p $d) (set:picture-at $q $d))
       (((JointSet $m $i $j $rows) (set:walk $rows $i $j 0 $d))
        ($bad $bad)))
     (Invalid depth)))
(= (set:series $p $q $prev $d)
   (case (set:picture-at $p $d)
     (((Material $ma $i $xs)
       (case (set:picture-at $q $d)
         (((Material $mb $j $ys)
           (set:series-at $p $q $prev $d (Material $ma $i $xs) (Material $mb $j $ys)))
          ($bad (UnavailableStage $d $bad)))))
      ($bad (UnavailableStage $d $bad)))))
(= (set:series-at $p $q $prev $d $a $b)
   (let $ok (case $prev
                ((Initial True)
                 ((Prior $x $y)
                   (and (== True (set:coherent $x $a (- $d 1)))
                        (== True (set:coherent $y $b (- $d 1)))))))
      (if $ok
        (case (set:distinguish (Depth $d) $a $b)
          (((AgreeThrough $k)
            (amb (AgreeThrough $k) (set:series $p $q (Prior $a $b) (+ $d 1))))
           ($report $report)))
        (IncompatibleStage $d))))
(= (set:investigate $p $q) (search (set:series $p $q Initial 0)))
(= (set:resume $job $budget) (take $job 1 $budget))

; Retain the source separately. A material match is not a licence
; to cite a note after the note or its port was withdrawn.
(= (set:study $frame $mode $op $left $right)
   (let* (($a (set:at $frame $left $mode)) ($b (set:at $frame $right $mode))
          ($proof (set:explain (quote ($op $a $b)))))
      (if (set:check $op $a $b $proof)
        (Finding $frame $mode $op $left $right $proof)
        $proof)))
(= (set:review $g $mode $finding)
   (if (set:closed $finding)
      (set:review-closed $g $mode $finding) (Unresolved open finding)))
(= (set:review-closed $g $mode $finding)
   (case $finding
     (((Finding (Frame $type $role $ids $rows $facts) $old $op $x $y $proof)
       (if (== $old $mode)
           (let $frame (set:snapshot $g $type $role)
             (if (== $frame (Frame $type $role $ids $rows $facts))
                 (if (set:check $op (set:at $frame $x $mode) (set:at $frame $y $mode) $proof)
                     (Confirmed (set:answer $proof)) (Invalid witness))
                 (Changed sources)))
           (Changed interpretation)))
      ($else (Invalid finding)))))

; A depth d observation of a child can be looked up in the depth d+1
; observation of a parent. A miss is definitive. A hit is uniform over
; every possible completion only for an isolated child at this depth.
; This statement is relative to the supplied picture of the parent.
(= (set:probe $child $source $d)
   (if (set:nat $d)
      (let $picture (set:picture-at $source (+ $d 1))
        (case (set:together $child $picture)
           (((JointSet $mode $i $j $rows)
              (let $test (set:round Member $i $j $rows (set:initial $rows) 0 $d)
                (case $test
                  (((No $e) (Excluded $d))
                   ($hit (if (set:accessible $i $rows () $d)
                             (Established $d) (Possible $d)))))))
            ($other $other))))
      (Invalid depth)))
