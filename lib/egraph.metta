; Equality evidence for extended HE and PeTTa. A batch sees the alias
; projection at entry. Push and Pop delimit proof-local assumptions.
; Check replays a closed DAG against the current sources. The stamp of
; a premise is its alias-row index, adjacent-pair index and both terms.
!(import! &self smt)

(: __cetta_lib_smt_eq_batch (-> %Undefined% Atom %Undefined%))
(: eq:batch (-> %Undefined% Atom %Undefined%))
(: eq:explain (-> %Undefined% Atom Atom %Undefined%))
(: eq:core (-> %Undefined% Atom Atom %Undefined%))
(: eq:check (-> %Undefined% Atom Atom Atom %Undefined%))

(= (eq:batch $space $program) (__cetta_lib_smt_eq_batch $space $program))
; Unpack a finished batch without running applications inside its evidence.
(= (eq:answer $batch)
   (case (function (return $batch))
     (((Answers ($one)) (function (return $one)))
      ($error (function (return $error))))))
(= (eq:explain $space $a $b)
   (eq:answer (eq:batch $space ((Explain $a $b)))))
(= (eq:core $space $a $b)
   (eq:answer (eq:batch $space ((Core $a $b)))))
(= (eq:check $space $a $b $proof)
   (== (eq:answer (eq:batch $space ((Check $a $b $proof)))) EqVerified))

(= (eq:closed $x)
   (case (get-metatype $x)
     ((Variable False)
      (Expression (foldl-atom $x True $ok $child (and $ok (eq:closed $child))))
      ($_other True))))

; Bounded instantiation is explicit. In a separate theory of universally
; quantified rows, take the written direction as a trigger, reversing it
; for =e<. Each resulting equation can be used in both directions. The
; source Space is never updated. When a single trigger leaves variables
; undetermined, require both sides to match the current graph.
(= (eq:occurs $v $term)
   (if (== (get-metatype $term) Expression)
       (eq:contains $v $term)
       (== $v $term)))
(= (eq:contains $v $xs)
   (if (== $xs ()) False
       (let ($x $tail) (decons-atom $xs)
         (if (eq:occurs $v $x) True (eq:contains $v $tail)))))
(= (eq:covered $lhs $rhs)
   (case (get-metatype $rhs)
     ((Variable (eq:occurs $rhs $lhs))
      (Expression (eq:covered-list $lhs $rhs))
      ($_leaf True))))
(= (eq:covered-list $lhs $xs)
   (if (== $xs ()) True
       (let ($x $tail) (decons-atom $xs)
          (if (eq:covered $lhs $x) (eq:covered-list $lhs $tail) False))))
(= (eq:edges $reverse $first $rest)
   (if (== $rest ()) (empty)
       (let ($second $tail) (decons-atom $rest)
         (superpose ((if $reverse (Law $second $first) (Law $first $second))
                     (eq:edges $reverse $second $tail))))))
(= (eq:row $row)
   (if (== (get-metatype $row) Expression)
       (if (< (size-atom $row) 3) (empty)
           (let* ((($head $args) (decons-atom $row))
                  (($first $more) (decons-atom $args)))
              (if (or (== $head =e) (or (== $head =e>) (== $head =e<)))
                  (eq:edges (== $head =e<) $first $more)
                  (empty))))
       (empty)))
(= (eq:laws $s)
   (let* (($out (new-space set))
          ($_rows (collapse (match $s $row
             (let $law (eq:row $row) (add-atom $out $law))))))
     $out))

; The vocabulary is a private set of closed terms. Encountering a
; term again also means its children have already been visited.
(= (eq:visit $terms $t)
   (if (== (collapse (match $terms (Seen $t) known)) ())
       (let $_added (add-atom $terms (Seen $t))
         (if (== (get-metatype $t) Expression) (eq:seed $terms $t) ()))
       ()))
(= (eq:seed $terms $items)
   (foldl-atom $items () $_previous $t (eq:visit $terms $t)))
; A final round still contributes equations and proof leaves. Its
; subterms need no further matching index.
(= (eq:publish $work $terms $remaining (Pair $a $b))
   (let $_remember (add-atom $work (=e $a $b))
      (if (> $remaining 0) (eq:seed $terms ($a $b)) ())))

; A node records the result class and all argument classes, including
; the head. Compile a pattern to a conjunction of node reads. Repeating
; a variable in the pattern repeats one join coordinate. Rebuild the
; view after publication because a merge may change old coordinates.
(= (eq:arguments $work $ts)
   (if (== $ts ()) ()
       (let* ((($x $xs) (decons-atom $ts))
              ($arg (eq:norm $work $x))
              ($more (eq:arguments $work $xs)))
         (cons-atom $arg $more))))
(= (eq:index $work $terms)
   (let* (($index (new-space set))
          ($_done (collapse (match $terms (Seen $t)
            (let* (($root (eq:norm $work $t))
                   ($_class (add-atom $index (Class $root))))
                (if (== (get-metatype $t) Expression)
                    (let $args (eq:arguments $work $t)
                      (add-atom $index (ENode $args $root)))
                    (empty)))))))
     $index))
(= (eq:compile-args $work $terms $reads)
   (if (== $terms ()) (Args () $reads)
       (let* ((($t $tail) (decons-atom $terms))
              ((Slot $arg $next) (eq:compile $work $t $reads))
              ((Args $more $out) (eq:compile-args $work $tail $next)))
          (Args (cons-atom $arg $more) $out))))
(= (eq:compile $work $pattern $reads)
   (if (== (get-metatype $pattern) Variable)
       (Slot $pattern $reads)
       (if (eq:closed $pattern)
           (Slot (eq:norm $work $pattern) $reads)
           (let (Args $slots $next) (eq:compile-args $work $pattern $reads)
              (Slot $parent (cons-atom (ENode $slots $parent) $next))))))
; A bare variable or a ground side has no constructor reads. Supply
; its class relation explicitly, also when the other side has reads.
(= (eq:trigger $work $side $reads)
   (if (== (get-metatype $side) Variable)
       (cons-atom (Class $side) $reads)
       (if (eq:closed $side)
           (cons-atom (Class (eq:norm $work $side)) $reads)
           (let (Slot $_root $more) (eq:compile $work $side $reads) $more))))
(= (eq:fire $work $index $open)
   (match $open (Trigger $join $l $r)
      (let* (($extra (if $join (eq:trigger $work $r ()) ()))
             ($reads (eq:trigger $work $l $extra))
             ($query (cons-atom , $reads)))
         (match $index $query
           (if (== (collapse (match $work (=e $l $r) seen)) ())
               (Pair $l $r) (empty))))))
(= (eq:rounds $work $terms $open $fuel)
   (if (<= $fuel 0) (Closure Limited $work)
       (let* (($index (eq:index $work $terms))
              ($pairs (collapse (unique (eq:fire $work $index $open)))))
          (if (== $pairs ()) (Closure Fixed $work)
              (let* (($next (- $fuel 1))
                     ($_posted (foldl-atom $pairs () $_done $p
                                  (eq:publish $work $terms $next $p))))
                (eq:rounds $work $terms $open $next))))))
(= (eq:closure $source $seeds $rounds)
   (let* (($laws (eq:laws $source))
          ($work (new-space set))
          ($terms (new-space set))
          ($open (new-space set)))
     (if (not (eq:closed $seeds)) OutsideGrounding
         (let* (($_seeds (if (> $rounds 0) (eq:seed $terms $seeds) ()))
                ($_install (collapse (match $laws (Law $l $r)
                    (if (eq:closed ($l $r))
                        (eq:publish $work $terms $rounds (Pair $l $r))
                        (let $join (not (eq:covered $l $r))
                          (add-atom $open (Trigger $join $l $r))))))))
           (eq:rounds $work $terms $open $rounds)))))

; A query first finds matching classes, then joins back to raw
; occurrences. Close all proof obligations in one private batch.
(= (eq:source-index $s)
   (let* (($raw (new-space))
          ($terms (new-space set))
          ($_load (collapse (match $s $row
             (if (eq:closed $row)
                 (let* (($key (eq:norm $s $row))
                        ($_save (add-atom $raw (Occurrence $key $row))))
                     (eq:seed $terms ($row)))
                 (let (Law $l $r) (eq:row $row)
                    (if (eq:closed ($l $r)) (eq:seed $terms ($l $r)) (empty))))))))
     (Input $raw (eq:index $s $terms))))
(= (eq:candidates $s $pattern $template)
   (let* (((Input $raw $index) (eq:source-index $s))
          ((Slot $root $reads) (eq:compile $s $pattern ()))
          ($q (if (== $reads ()) (Class $root) (cons-atom , $reads)))
          ((Hit $key $instance $value)
             (unique (match $index $q (Hit $root $pattern $template)))))
      (match $raw (Occurrence $key $target) (Candidate $target $instance $value))))
(= (eq:matches $candidates $proofs)
   (if (== $candidates ()) (empty)
       (let* ((((Candidate $row $instance $value) $more) (decons-atom $candidates))
              (($proof $rest) (decons-atom $proofs)))
          (superpose ((let (EqProof $_uses $_root) $proof (Match $row $instance $value $proof))
                      (eq:matches $more $rest))))))
(= (eq:ematch $s $pattern $template)
   (let* (($rows (collapse (eq:candidates $s $pattern $template)))
          ($queries (foldl-atom $rows () $out $hit
                     (let (Candidate $raw $instance $_value) $hit
                       (cons-atom (Explain $instance $raw) $out))))
          ($ordered (foldl-atom $rows () $out $x (cons-atom $x $out)))
          ((Answers $proofs) (eq:batch $s $queries)))
     (eq:matches $ordered $proofs)))

; A derived proof depends only on the ground instances it used.
; Turn each private row reference into a proof-local assumption. The
; checker authorizes each pair against one occurrence in the live laws.
(= (eq:abstract $steps)
   (if (== $steps ()) ()
       (let* ((($step $rest) (decons-atom $steps))
              ($next (case $step
                (((eq-occ $i $j $a $b) (hyp (Instance $i $j) $a $b))
                 ($other $other))))
              ($tail (eq:abstract $rest)))
          (cons-atom $next $tail))))
(= (eq:justify (Closure $status $work) $a $b)
   (case (eq:explain $work $a $b)
     ((NoEquality (NoDerivation $status))
      ((EqProof $steps $last) (Derived (EqProof (eq:abstract $steps) $last)))
      ($other $other))))
(= (eq:derive $source $a $b $rounds)
   (case (eq:closure $source ($a $b) $rounds)
     (((Closure $phase $graph) (eq:justify (Closure $phase $graph) $a $b))
      ($other $other))))
; A theory of sorted objects may further restrict which ground
; substitution instances are admissible. Other steps are checked in
; the same DAG replay, independently of the search and trigger choices.
(= (eq:verify $source $a $b $proof)
   (eq:verify-with $source $a $b $proof eq:untyped))
(= (eq:untyped $l $r) True)
(= (eq:verify-with $source $a $b (Derived (EqProof $steps $last)) $admit)
   (if (eq:closed ($a $b $steps $last))
       (let* (($laws (eq:laws $source))
              ($allowed (collapse (let (hyp $id $l $r) (superpose $steps)
                  (if ($admit $l $r)
                      (if (== (collapse (match $laws (Law $l $r) yes)) ())
                          (empty) (Assume $id $l $r))
                      (empty)))))
              ($ask (foldl-atom $allowed ((Check $a $b (EqProof $steps $last)))
                        $commands $h (cons-atom $h $commands)))
              ($s (new-space)))
          (== (eq:answer (eq:batch $s $ask)) EqVerified))
       False))
