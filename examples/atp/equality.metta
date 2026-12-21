!(import! &self ../../lib/egraph.metta)
!(import! &self ./given_clause_certificate.metta)

; Ground instances of universally quantified positive unit equalities
; justify a refutation of a disequality or of two opposite predicate units.
; A constant (gc:c f) and the function symbol in (gc:t f ...) are distinct.
; Predicate applications have their own tag too.
(= (eu:object $t)
   (case $t
     (((gc:c $f) (not (== (get-metatype $f) Expression)))
      ((gc:t $f $args)
        (if (== (get-metatype $args) Expression)
            (and (not (== (get-metatype $f) Expression))
                 (foldl-atom $args True $ok $x (and $ok (eu:object $x))))
            False))
      ($_other False))))
(= (eu:objects $left $right) (and (eu:object $left) (eu:object $right)))
(= (eu:verified $theory $left $right $proof)
   (eq:verify-with $theory $left $right $proof eu:objects))

; For a single trigger prefer the written side. With separate variables
; on the two sides, require a joint match of two object patterns.
(= (eu:trigger $theory $l $r)
   (if (and (not (gc:var? $l)) (eq:covered $l $r))
       (add-atom $theory (=e $l $r))
       (if (and (not (gc:var? $r)) (eq:covered $r $l))
           (add-atom $theory (=e $r $l))
           (if (or (gc:var? $l) (gc:var? $r)) skipped
               (add-atom $theory (=e $l $r))))))
(= (eu:predicate (gc:c $p)) (eu:prop $p))
(= (eu:predicate (gc:t $p $args)) (eu:predicate-node $p $args))
(= (eu:unit $theory $units $i ($sign $atom))
   (case $atom
     (((gc:eq $l $r)
        (if (== $sign gc:pos) (eu:trigger $theory $l $r)
            (if (eq:closed $atom) (add-atom $units (Denied $i $l $r)) skipped)))
      ($p (if (eq:closed $p)
              (let $form (eu:predicate $p) (add-atom $units (Literal $sign $i $form)))
              skipped)))))
(= (eu:load $theory $units $i $clauses)
   (if (== $clauses ()) done
       (let* ((($c $rest) (decons-atom $clauses))
              ($_one (case $c
                ((($lit) (eu:unit $theory $units $i $lit))
                 ($_other skipped)))))
         (eu:load $theory $units (+ $i 1) $rest))))
; A checker looks up just the named source units.
(= (eu:read $units (Disequality $i))
   (match $units (Denied $i $l $r) (Goal $l $r)))
(= (eu:read $units (Opposite $i $j))
   (match $units (, (Literal gc:pos $i $p) (Literal gc:neg $j $q)) (Goal $p $q)))
(= (eu:input $digest $raw)
   (let* (($cs (gc:clauses $raw))
          ($theory (new-space))
          ($units (new-space)))
      (case $cs
         (((Refused $why) (NoCertificate $why))
          ($valid (let $_load (eu:load $theory $units 0 $valid)
                      (Units $digest $theory $units)))))))
(= (eu:problem $file $library)
   (case (gct:problem $file $library)
     (((fo-resolution:problem $digest $source)
        (case (gcc:reading $source)
          (((AsWritten $raw) (eu:input $digest $raw))
           ($why $why))))
      ($other (NoCertificate $other)))))

; A successful proof has to replay using just the current unit clauses.
(= (eu:check $file $library (UnitRefutation $stamp $pair $evidence))
   (if (eq:closed ($stamp $pair))
       (case (eu:problem $file $library)
         (((Units $stamp $theory $units)
            (let $checked (collapse
                 (let (Goal $l $r) (eu:read $units $pair)
                    (eu:verified $theory $l $r $evidence)))
               (== $checked (True))))
          ($_other False)))
       False))

; Compute one class per predicate occurrence. Only complementary units
; in the same class can clash. A successful search needs one explanation.
(= (eu:seed $units)
   (match $units (Denied $_i $l $r) (superpose ($l $r))))
(= (eu:seed $units)
   (match $units (Literal $_sign $_i $p) $p))
(= (eu:clash $graph $units)
   (match $units (Denied $i $l $r)
      (if (eq:same $graph $l $r) (Clash (Disequality $i) $l $r) (empty))))
(= (eu:clash $graph $units)
   (let* (($positive (new-space))
          ($_load (collapse (match $units (Literal gc:pos $i $p)
              (let $root (eq:norm $graph $p) (add-atom $positive (At $root $i $p)))))))
      (match $units (Literal gc:neg $j $q)
        (let $key (eq:norm $graph $q)
          (match $positive (At $key $id $term) (Clash (Opposite $id $j) $term $q))))))
(= (eu:solve $digest $theory $units $rounds)
   (let $closure (eq:closure $theory (collapse (eu:seed $units)) $rounds)
     (case $closure
       (((Closure $phase $graph)
          (let $found (collapse (eu:clash $graph $units))
            (if (== $found ()) (NoUnitRefutation $phase)
                (let* (((Clash $pair $l $r) (car-atom $found))
                       ($proof (eq:justify $closure $l $r)))
                   (if (eu:verified $theory $l $r $proof)
                       (UnitRefutation $digest $pair $proof)
                       Rejected)))))
        ($other $other)))))
(= (eu:prove $file $library $rounds)
   (case (eu:problem $file $library)
      (((Units $digest $theory $units) (eu:solve $digest $theory $units $rounds))
       ($why $why))))

; Given a first-order signature ranked by gc:start, extract a strictly
; smaller member with evidence. The printing preference in the alias
; Space is independent of this optional simplification order.
(= (eu:decrease $order $space $term)
   (let* (($members (collapse (eq:class $space $term)))
          ($best (foldl-atom $members $term $s $candidate
                    (if (eu:object $candidate)
                        (case (collapse (gc:greater $order $s $candidate))
                           (((True) $candidate) ($_incomparable $s)))
                        $s))))
       (if (== $best $term) Unchanged
           (let* (($proof (eq:explain $space $term $best))
                  ((EqProof $_uses $_root) $proof))
             (Decrease $best $proof)))))
