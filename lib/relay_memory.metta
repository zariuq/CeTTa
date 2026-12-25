!(import-as! &self observed-types obs)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self finite-model fm)

; Finite memories for a named set of unary questions. Discovery produces
; witnesses. Replay checks reachability, the full constructor square, every
; declared observation, and one experiment per pair of retained states.
; The algebra is total: partial sorts remain available in obs:rows but are
; not silently completed here. Laws in this interface are equations.
(= (mem:question $revision (World $sig $see $laws) $tests)
   (if (and (check:valid-input $sig $laws) (sp:closed ($revision $see $tests)))
     (let (Signature $fs $ps) $sig
       (if (and (cl:sequence $tests) (== (get-metatype $see) Symbol))
         (if (and (foldl-atom $laws True $ok $law
                    (and $ok (case $law ((((Pos (eq $l $r))) True) ($bad False)))))
                  (and (foldl-atom $fs True $ok ($c $k)
                         (and $ok (and (<= $k 3) (not (obs:has (Here Hole Seen Skip Stuck) $c)))))
                    (and (foldl-atom $ps True $ok ($p $k)
                           (and $ok (and (== $k 1) (not (obs:has (Any None) $p)))))
                      (and (obs:distinct $tests)
                           (foldl-atom $tests True $ok $p (and $ok (obs:has $ps (quote ($p 1)))))))))
           (Observe $revision $sig $see (cl:pack $laws) $tests)
           (Outside signature))
         (Outside tests)))
     (Outside problem)))
(= (mem:target (Signature $fs $ps) $tests)
   (Signature $fs (map-atom $tests $t (quote ($t 1)))))
(= (mem:back $keys $x)
   (foldl-atom (range-atom 0 (size-atom $keys)) None $hit $i
     (if (== (index-atom $keys $i) $x) $i $hit)))
(= (mem:apply $map $args)
   (map-atom $args $x (index-atom $map $x)))
(= (mem:compose $ab $bc) (mem:apply $bc $ab))
; Given a section (one old state per new state), propose new tables.
(= (mem:push (Signature $fs $ps) (Model $n $fn $pred) $map $section)
   (Model (size-atom $section)
     (map-atom $fs ($c $k)
       (let $values (map-atom (obs:digits $section $k) $tuple
                      (index-atom $map (fm:lookup $n $fn $c $tuple)))
         (quote ($c $values))))
     (map-atom $ps ($p $k)
       (let $bits (map-atom $section $i (fm:lookup $n $pred $p ($i)))
         (quote ($p $bits))))))

(= (mem:propose $q)
   (case $q
     (((Observe $rev $sig $see $base $tests)
        (let $w (World $sig $see ())
          (case (obs:prepare $w $tests)
            (((Basis Base $rows $raw $rep $keys $tells)
               (let* (($map (map-atom $rep $r (mem:back $keys $r)))
                      ($names (map-atom $rows (At $v $t $size) ($v $t)))
                      ($model (mem:push (mem:target $sig $tests) $raw $map $keys))
                      ($pairs (map-atom $tells (Tell $i $j $c $p)
                              (Tell (index-atom $map $i) (index-atom $map $j) $c $p))))
                 (Image $q $names $raw $map $model $pairs)))
             ($other $other)))))
      ($other $other))))

; Map verification does not call discovery, choose representatives or
; trust a table because it answered a few queries correctly.
(= (mem:square (Signature $fs $ps) (Model $n $fn $pred) $map (Model $m $gn $test))
   (let $states (range-atom 0 $n)
     (and (foldl-atom $fs True $ok ($c $k)
            (if $ok
              (foldl-atom (obs:digits $states $k) True $good $tuple
                (and $good (== (index-atom $map (fm:lookup $n $fn $c $tuple))
                               (fm:lookup $m $gn $c (mem:apply $map $tuple))))) False))
          (foldl-atom $ps True $ok ($p $k)
            (if $ok
              (foldl-atom $states True $good $i
                (and $good (== (fm:lookup $n $pred $p ($i))
                               (fm:lookup $m $test $p ((index-atom $map $i)))))) False)))))
(= (mem:map? $sig $tests $raw $map $image)
   (if (and (cl:signature $sig) (and (cl:sequence $tests) (cl:sequence $map)))
     (let* (((Signature $fs $ps) $sig) ($target (mem:target $sig $tests)))
       (if (and (cl:signature $target)
             (and (foldl-atom $tests True $ok $p (and $ok (obs:has $ps (quote ($p 1)))))
               (and (fm:formed $sig $raw) (fm:formed $target $image))))
         (let* (((Model $n $fn $pred) $raw) ((Model $m $gn $test) $image))
           (if (and (== $n (size-atom $map))
                 (foldl-atom $map True $ok $j (and $ok (fm:entry $m element $j))))
             (mem:square $target $raw $map $image) False))
         False))
     False))
(= (mem:onto $m $map)
   (foldl-atom (range-atom 0 $m) True $all $i (and $all (obs:has $map $i))))

; Each source state needs a ground term attaining it. A correct table can
; have unused elements; these must not count towards a minimal memory.
(= (mem:generated $fs (Model $n $fn $pred) $names)
   (if (== (size-atom $names) $n)
     (foldl-atom (range-atom 0 $n) True $ok $i
       (if $ok
         (case (index-atom $names $i)
           ((($v $t) (if (and (sp:closed $t) (cl:term $fs $t))
                       (== (fm:value $n $fn $t) $i) False))
            ($bad False))) False))
     False))

; A live algebra callback is assumed pure. Reify one call at a time:
; a missing, inert or multiple answer cannot count as a Boolean false.
(= (mem:algebra (Signature $fs $ps) $see $names (Model $n $fn $pred))
   (let* (($states (range-atom 0 $n)) ($vs (map-atom $names ($v $t) $v)))
     (and (obs:distinct $vs)
       (and (foldl-atom $fs True $ok ($c $k)
              (if $ok
                (foldl-atom (obs:digits $states $k) True $all $tuple
                  (if $all
                    (let* (($node (obs:node $c (mem:apply $vs $tuple)))
                           ($v (index-atom $vs (fm:lookup $n $fn $c $tuple))))
                      (and (not (== $v (quote ($see $node))))
                           (== (answers:values (reify ($see $node))) (cons-atom $v ()))))
                    False)) False))
            (foldl-atom $ps True $ok ($p $k)
              (if $ok
                (foldl-atom $states True $all $i
                  (if $all
                    (== (answers:values (reify ($p (index-atom $vs $i))))
                        (cons-atom (fm:lookup $n $pred $p ($i)) ())) False)) False))))))
(= (mem:separates (Model $n $fn $pred) $i $j $c $p)
   (let* (($l (fm:value $n $fn (obs:plug $c $i)))
          ($r (fm:value $n $fn (obs:plug $c $j))))
     (not (== (fm:lookup $n $pred $p ($l)) (fm:lookup $n $pred $p ($r))))))

(= (mem:irreducible $fs $tests $model $pairs)
   (let* (((Model $m $gn $pred) $model)
          ($keys (obs:each-pair $m () (fn i (fn j ((i j)))))))
     (if (== (size-atom $pairs) (size-atom $keys))
       (foldl-atom $keys True $ok ($i $j)
         (if $ok
           (foldl-atom $pairs False $hit $pair
             (if $hit True
               (case $pair
                 (((Tell $a $b $c $p)
                    (if (and (== ($i $j) ($a $b)) (obs:has $tests $p))
                      (if (and (== 1 (cl:occurs Here $c))
                               (cl:term (cons-atom (Here 0) $fs) $c))
                        (mem:separates $model $i $j $c $p) False)
                      False))
                  ($bad False))))) False)) False)))

(= (mem:review (Observe $rev (Signature $fs $ps) $see $base $tests) $names $raw $map $small $pairs)
   (let* (($sig (Signature $fs $ps)) ($laws (map-atom $base $law (scope:fresh $law)))
          ($w (World $sig $see $laws)))
     (if (not (and (== (mem:question $rev $w $tests) (Observe $rev $sig $see $base $tests))
                   (== (obs:active $w) ()))) (Rejected language)
       (if (not (mem:map? $sig $tests $raw $map $small)) (Rejected transport)
         (let (Model $m $gn $pred) $small
           (if (not (and (mem:generated $fs $raw $names) (mem:onto $m $map))) (Rejected generation)
             (if (not (mem:algebra $sig $see $names $raw)) (Rejected interpretation)
               (case (fm:check $sig $laws $raw)
                 (((Satisfies $n)
                    (if (mem:irreducible $fs $tests $small $pairs) (Verified $m $n)
                      (Rejected minimality)))
                  ($other (Rejected laws)))))))))))
(= (mem:replay $q $packet)
   (case ($q $packet)
     ((((Observe $r $s $f $ls $ts) (Image $asked $names $source $map $target $pairs))
        (if (and (sp:closed $packet) (== $q $asked))
          (if (and (cl:sequence $names) (cl:sequence $pairs))
            (mem:review $q $names $source $map $target $pairs)
            (Rejected format))
          (Rejected request)))
      ($bad (Rejected format)))))

; A representation change is reversible for a particular old state iff
; all possible source rows in that fibre have one new state. This is
; stricter than re-evaluating the old state's chosen representative.
(= (mem:change $names $old $new $pairs $state)
   (let $possible (filter-atom (range-atom 0 (size-atom $old)) $i
                    (== (index-atom $old $i) $state))
     (if (== $possible ()) (Outside state)
       (let* (($i (car-atom $possible)) ($a (index-atom $new $i))
              ($diff (filter-atom (cdr-atom $possible) $j (not (== $a (index-atom $new $j))))))
         (if (== $diff ()) (Recover $a)
           (let* (($j (car-atom $diff)) ($b (index-atom $new $j))
                  (($v $x) (index-atom $names $i)) (($u $y) (index-atom $names $j)))
             (NeedSource $x $y (obs:told $pairs $a $b))))))))
(= (mem:at (Model $n $fn $pred) $term) (fm:value $n $fn $term))
(= (mem:read (Model $n $fn $pred) $p $i)
   (if (and (fm:entry $n element $i)
            (foldl-atom $pred False $ok ($q $vs) (or $ok (== $p $q))))
     (Answer (fm:lookup $n $pred $p ($i))) (Outside ($p $i))))

; Run against independently chosen requests. A common raw algebra with
; the same naming witnesses aligns the rows even across law edits.
(= (mem:revise $q $packet $next $updated $state $source)
   (case ((mem:replay $q $packet) (mem:replay $next $updated))
     ((((Verified $m $tests) (Verified $k $more))
        (let* (((Image (Observe $r (Signature $fs $ps) $see $ls $ts)
                       $names $raw $old $a $es) $packet)
               ((Image (Observe $s $sig $camera $laws $qs)
                       $other $target $new $b $pairs) $updated))
          (if (== ((Signature $fs $ps) $see $names $raw) ($sig $camera $other $target))
            (case $source
              ((Forgotten (mem:change $names $old $new $pairs $state))
               ((Saved $t)
                 (if (and (sp:closed $t) (cl:term $fs $t))
                   (if (== (mem:at $a $t) $state) (Rebuilt (mem:at $b $t)) (Rejected source))
                   (Rejected source)))
               ($bad (Rejected source))))
            (NeedAlignment $r $s))))
      ($bad (Rejected $bad)))))

; A pair of checked maps is stronger than three tables whose answers
; coincide on the current example. Restrict the intermediate signature
; to exactly the predicates promised by the first map.
(= (mem:through $sig $ps $qs $a $ab $b $bc $c)
   (if (mem:map? $sig $ps $a $ab $b)
     (if (mem:map? (mem:target $sig $ps) $qs $b $bc $c)
       (Transport (mem:compose $ab $bc))
       (Rejected second))
     (Rejected first)))
