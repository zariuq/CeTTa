; Closed descriptions of compact sets. Keep explicit alternatives
; apart from the requirements on an otherwise unnamed candidate.
; These are material values: the article retains the source positions.
!(import! &self article)
!(import! &self set)
!(import-as! &self evidence ev)
!(import! &self theory)

(= (compact:universe) (Plan () All))
(= (compact:any $x $y)
   (if (== $x Never) $y (if (== $y Never) $x (Either $x $y))))
(= (compact:all $x $y)
   (if (or (== $x Never) (== $y Never)) Never (Both $x $y)))

(= (compact:join (Plan $a $x) (Plan $b $y))
   (Plan (set:cat $a $b) (compact:any $x $y)))
(= (compact:meet $a $b)
   (let* (((Plan $ps $x) $a) ((Plan $qs $y) $b)
          ($left (filter-atom $ps $p (compact:in $p $b)))
          ($right (filter-atom $qs $q (compact:in $q $a))))
      (Plan (set:cat $left $right) (compact:all $x $y))))
; Every nonempty system of positive requirements accepts U.
(= (compact:merge (Plan $xs $r))
   (if (== $r Never)
      (foldl-atom $xs (Plan () Never) $u $p (compact:join $u $p))
      (compact:universe)))

(= (compact:named $a $names)
   (foldl-atom $names False $hit $p (if $hit True (compact:same $a $p))))

; A trial is either a named candidate, its self test, or a fresh point
; with specified membership bits. Only the last needs a directory.
(= (compact:trial $r $point $mode)
   (ev:test compact:leaf (At $point $mode) $r))
(= (compact:leaf (At $point $mode) $r)
   (case $r
     ((Never False)
      (All True)
      (Self (case $mode
              ((Actual (compact:diagonal $point))
               (AssumeSelf True)
               ((Fresh $bit) $bit))))
      ((Contains $p) (case $mode
                        (((Fresh $bit) (compact:named $p $point))
                         ($other (compact:in $p $point))))))))
; This self assumption is sound only on the requirements. There is
; no test here for equality to a named point. Solve Y = X ∪ {Y}:
; with the other requirements met Y belongs to X, hence Y = X.
(= (compact:diagonal $a)
   (let (Plan $xs $r) $a
      (if (compact:named $a $xs) True (compact:trial $r $a AssumeSelf))))
(= (compact:in $a (Plan $xs $r))
   (if (compact:named $a $xs) True (compact:trial $r $a Actual)))

; A conjunction adds tasks; a disjunction tests two continuations.
; Stop at the first uncovered assignment. No product of lists.
(= (compact:find-gap $todo $target $loop $must)
   (if (== $todo ())
     (if (compact:trial $target $must (Fresh $loop)) Included (Free $loop $must))
     (let ($r $more) (decons-atom $todo)
       (case $r
        ((Never Included)
         (All (compact:find-gap $more $target $loop $must))
         (Self (compact:find-gap $more $target True $must))
         ((Contains $p) (compact:find-gap $more $target $loop (cons-atom $p $must)))
         ((Both $l $u)
           (compact:find-gap (cons-atom $l (cons-atom $u $more)) $target $loop $must))
         ((Either $l $u)
           (case (compact:find-gap (cons-atom $l $more) $target $loop $must)
             ((Included (compact:find-gap (cons-atom $u $more) $target $loop $must))
              ($w $w)))))))))
(= (compact:gap (Plan $ps $r) $b)
   (let* (((Plan $qs $s) $b)
          ($named (foldl-atom $ps Included $result $p
                    (if (== $result Included)
                       (if (compact:in $p $b) Included (Named $p)) $result))))
      (if (== $named Included)
         (if (or (== $s All) (== $s $r)) Included
             (compact:find-gap ($r) $s False ()))
         $named)))
(= (compact:subset $a $b) (== (compact:gap $a $b) Included))
(= (compact:same $a $b)
   (if (== $a $b) True
     (if (compact:subset $a $b) (compact:subset $b $a) False)))

(= (compact:step $label $args)
   (case ($label $args)
     (((EmptyDenotes ()) (Plan () Never))
      ((PairDenotes ($a $b)) (Plan ($a $b) Never))
      ((UnionDenotes ($a)) (compact:merge $a))
      ((ClassDenotes ($p)) $p)
      ((AllPoints ()) (compact:universe))
      ((SelfMember ()) (Plan () Self))
      ((Singleton ($a)) (Plan ($a) Never))
      ((Inside ($a)) $a)
      ((Contains ($a)) (Plan () (Contains $a)))
      ((Intersection ($a $b)) (compact:meet $a $b))
      ((BinaryUnion ($a $b)) (compact:join $a $b))
      ($other (Outside rule)))))

(= (compact:plan $term $budget)
   (let $q (quote (denotes $term))
     (case (theory:derive Compact $q $budget)
       (((Derived Compact $claim $proof) (article:read Compact $q $proof $budget compact:step))
        ($other $other)))))

; A single article for the ordered syntax PairSet(a,b) establishes
; that both arguments denote. Its material value is unordered; we
; still need the two premises in their original order.
(= (compact:answer $op $a $b)
   (case $op
     ((Equal (compact:same $a $b))
      (Member (compact:in $a $b))
      (Subset (compact:subset $a $b))
      ($other (Outside operation)))))
(= (compact:finish $op $q $proof $budget)
   (case (article:read Compact $q $proof $budget compact:step)
     (((Plan ($a $b) Never) (Comparison $op (compact:answer $op $a $b) $proof))
      ($other $other))))
(= (compact:request $claim $budget $action)
   (if (and (theory:closed $claim) (theory:closed $action))
     (case $claim
       ((($op $x $y)
          (if (ev:has (Equal Member Subset) $op)
            (let $q (quote (denotes (PairSet $x $y)))
              (case $action
                ((Discover
                  (case (theory:derive Compact $q $budget)
                    (((Derived Compact $goal $proof) (compact:finish $op $q $proof $budget))
                     ($other $other))))
                 ((Review $result)
                   (case $result
                     (((Comparison $kind $expected $proof)
                         (if (and (== $kind $op) (ev:has (True False) $expected))
                            (case (compact:finish $op $q $proof $budget)
                              (((Comparison $name $actual $article)
                                  (if (== $expected $actual) (Checked Compact $actual) (Rejected decision)))
                               ($other $other)))
                            (Rejected decision)))
                      ($other (Outside comparison)))))
                 ($other (Outside operation)))))
            (Outside operation)))
        ($other (Outside question))))
     (Outside open)))
(= (compact:explain $claim $budget) (compact:request $claim $budget Discover))
(= (compact:ask $claim $budget)
   (case (compact:explain $claim $budget)
     (((Comparison $op $answer $proof) $answer)
      ($other $other))))
(= (compact:review $claim $result $budget)
   (compact:request $claim $budget (quote (Review $result))))

; A receiver outside Relay can check the original terms against
; the same article using the recorded rule instantiations.
(= (compact:publish $claim $budget)
   (case (compact:explain $claim $budget)
     (((Comparison $op $answer $proof)
        (let ($kind $a $b) $claim
          (case (theory:evidence Compact (quote (denotes (PairSet $a $b))) $proof $budget)
            (((Evidence Compact $goal $article $bindings)
                (quote (Decision $op $answer $article $bindings)))
             ($other $other)))))
      ($other $other))))

; A named counterexample uses an index into the explicit alternatives.
; A fresh counterexample selects a self bit and positions among the
; Contains leaves of the left test. Both orders are zero based.
(= (compact:terms $t)
   (case $t
     (((Contains $p) ($p))
      ((Both $l $r) (set:cat (compact:terms $l) (compact:terms $r)))
      ((Either $l $r) (set:cat (compact:terms $l) (compact:terms $r)))
      ($none ()))))
(= (compact:address $a $b)
   (let (Plan $ps $r) $a
      (case (compact:gap $a $b)
         ((Included Included)
          ((Named $p) (Named (set:pos $ps $p)))
          ((Free $loop $must)
            (let $terms (compact:terms $r)
              (Fresh $loop (map-atom $must $p (set:pos $terms $p)))))))))
(= (compact:verify $a $b $w)
   (let* (((Plan $ps $r) $a) ((Plan $qs $s) $b))
      (case $w
       ((Included (compact:subset $a $b))
        ((Named $i)
          (if (set:index $i (size-atom $ps))
            (not (compact:in (index-atom $ps $i) $b)) False))
        ((Fresh $bit $ids)
          (if (and (ev:has (True False) $bit) (== (get-metatype $ids) Expression))
            (let* (($terms (compact:terms $r)) ($n (size-atom $terms)))
               (if (foldl-atom $ids True $ok $i (and $ok (set:index $i $n)))
                 (let $xs (map-atom $ids $i (index-atom $terms $i))
                   (and (compact:trial $r $xs (Fresh $bit))
                        (not (compact:trial $s $xs (Fresh $bit))))) False)) False))
        ($other False)))))

(= (compact:separate $x $y $budget)
   (case (compact:plan (quote (PairSet $x $y)) $budget)
     (((Plan ($a $b) Never) (compact:address $a $b))
      ($other $other))))
(= (compact:check-separation $x $y $w $budget)
   (if (theory:closed $w)
     (case (compact:plan (quote (PairSet $x $y)) $budget)
       (((Plan ($a $b) Never)
         (if (compact:verify $a $b $w) (Checked Compact $w) (Rejected witness)))
        ($other $other)))
     (Outside open)))
