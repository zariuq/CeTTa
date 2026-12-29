; Ask for the output ports of an authored judgment. Read the conclusion
; from the proof (not from pretty-printed names in the answer) and replay
; the same proof at the reconstructed Relay question.
!(import! &self relay (reverse))
!(import-as! &self equations eqs)
!(import! &self pattern)

(= (theory:height $l)
   (case $l
     ((("Base") 0)
      (("Up" $n) (+ 1 (theory:height $n)))
      ($bad InvalidLevel))))
(= (theory:atom-name $label)
   (case $label
     (("Zero" zero) ("Succ" succ) ("Yes" True) ("No" False) ("Quote" quote)
      ($s (str:string->symbol $s)))))
(= (theory:read-index $site $x)
   (foldl-atom (range-atom 0 (pattern:width $site)) InvalidScope $prev $i
     (if (== $x (str:string->symbol (format-args "^{}" ($i))))
         (scope:make $site (Bound $i)) $prev)))
(= (theory:read-field $site $raw)
   (if (== (get-metatype $raw) Grounded) (eqs:symbol $site $raw)
     (if (== (get-metatype $raw) Symbol)
         (theory:read-index $site $raw)
         (case $raw
           (((lam $body) (eqs:abs $site (theory:read-field (eqs:deeper $site) $body)))
            (("BareLambda" (lam $body))
               (eqs:abs $site (theory:read-field (eqs:deeper $site) $body)))
            (("WrittenJ" $a $x $m $d $y $p)
               (eqs:node $site J
                 (map-atom ($a $x $m $d $y $p) $part (theory:read-field $site $part))))
            (("Params") (eqs:node $site Params ()))
            (("Indices") (eqs:node $site Indices ()))
            (("ZeroCase" $b)
              (eqs:node $site Case ((eqs:symbol $site zero) (theory:read-field $site $b))))
            (("NextCase" $b)
              (eqs:node $site Case ((eqs:symbol $site succ) (theory:read-field $site $b))))
            (("Sort" $l) (eqs:node $site Sort ((eqs:symbol $site (theory:height $l)))))
            (($op $a (lam $body))
                (let* (($x (theory:read-field $site $a))
                       ($y (theory:read-field (eqs:deeper $site) $body)))
                   (if (or (== $op "Pi") (or (== $op "Lam") (== $op "Sigma")))
                       (eqs:node $site (theory:atom-name $op) ($x $y))
                       (eqs:node $site (theory:atom-name $op) ($x (eqs:abs $site $y))))))
            (($label) (eqs:symbol $site (theory:atom-name $label)))
            ($call
               (let ($label $args) (decons-atom $call)
                  (eqs:node $site (theory:atom-name $label)
                    (map-atom $args $x (theory:read-field $site $x))))))))))
(= (theory:read-result $raw)
   (case (theory:read-field (eqs:root) $raw)
     (((Contextual 0 $term) $term)
      ($bad InvalidScope))))

; Exact label syntax for positional guests. Rebuild local occurrences
; through the scope service, not by parsing printed variable names.
(= (theory:literal-field $site $raw)
   (if (== (get-metatype $raw) Grounded) (eqs:symbol $site $raw)
     (if (== (get-metatype $raw) Symbol)
       (theory:read-index $site $raw)
       (case $raw
         (((lam $body) (eqs:abs $site (theory:literal-field (eqs:deeper $site) $body)))
          ($call
            (let ($label $args) (decons-atom $call)
              (eqs:node $site $label (map-atom $args $x (theory:literal-field $site $x))))))))))
(= (theory:guest-result $raw)
   (case (theory:literal-field (eqs:root) $raw)
     (((Contextual 0 $exact)
       (let $usual (theory:read-result $raw)
         (if (== (theory:lower $usual) (theory:lower $exact)) $usual $exact)))
      ($bad InvalidScope))))

(= (theory:last $xs) (index-atom $xs (- (size-atom $xs) 1)))
; In a positional article one tuple contains every field in declaration
; order. The proof compiler puts the inputs first. Keep the requested
; inputs when rebuilding the claim so replay checks them as well.
(= (theory:after-inputs $inputs $args)
   (map-atom (range-atom (size-atom $inputs) (size-atom $args)) $i (index-atom $args $i)))
(= (theory:source-outputs $inputs $columns)
   (theory:after-inputs $inputs (cons-atom (car-atom $inputs) $columns)))
(= (theory:conclusion $inputs $proof)
   (case $proof
     (((ByProof $target $call $columns)
       (let $outputs (theory:source-outputs $inputs $columns)
         (union-atom $inputs (map-atom $outputs $t (theory:read-result $t)))))
      ($other (Rejected article)))))
(= (theory:conclusion-with $read $inputs $proof)
   (case $proof
     (((ByProof $name $call $outputs)
       (union-atom $inputs (map-atom $outputs $t ($read $t))))
      ($other (Rejected article)))))
(= (theory:checked-output $name $inputs $proof $budget)
   (let $full (if (theory:member $name (theory:checkers))
                (theory:conclusion-with theory:read-result $inputs $proof)
                (theory:conclusion $inputs $proof))
     (case (theory:replay $name $full $proof $budget)
       (((Checked $n) (quote (Derived $name $full $proof)))
        ($other $other)))))
; A search can return several articles at the same conclusion. Keep
; their occurrences separate until the consumer selects an observation.
; No article in this tuple has yet passed conclusion replay.
(= (theory:candidates $name $inputs $budget)
   (theory:request $name $inputs $budget Infer))

; A choice of search order is not authority. Pin both the recovered
; outputs and the original inputs to a replay without the preference.
(= (theory:select $name $inputs $budget)
   (case (theory:request $name $inputs $budget Select)
     (((Candidates ($proof)) (theory:checked-output $name $inputs $proof $budget))
      ((Candidates $other) (Outside selection))
      ((NotDerived $n) (Pending selection))
      ($bad $bad))))

; Packed receipts use the same named proof terms as plain receipts.
; Decode them as data before checking the complete receiving judgment.
(= (theory:shared-results $inputs $proof $budget)
   (case (theory:open-proof $proof)
     (((ByProof $name $call $outputs)
       (let $n (size-atom $outputs)
         (if (< $budget $n) (Pending output) (Read $outputs (- $budget $n)))))
      ($other (Rejected article)))))

(= (theory:select-shared $name $inputs $budget)
   (case (theory:request $name $inputs $budget SelectShared)
     (((Candidates ($proof))
        (case (theory:shared-results $inputs $proof $budget)
          (((Read $raw $n)
            (let* (($columns (if (theory:member $name (theory:checkers)) $raw (theory:source-outputs $inputs $raw)))
                   ($results (map-atom $columns $x (theory:read-result $x)))
                   ($full (union-atom $inputs $results)))
               (case (theory:replay $name $full $proof $budget)
                 (((Checked $ok) (quote (Derived $name $full $proof)))
                  ($bad $bad)))))
           ($bad $bad))))
      ((Candidates $other) (Outside selection))
      ((NotDerived $n) (Pending selection))
      ($bad $bad))))

(= (theory:propose $name $inputs $budget)
   (if (theory:member $name (theory:checkers))
      (case (theory:candidates $name $inputs $budget)
        (((Candidates $proofs)
          (let $article (reflect $proofs)
             (theory:checked-output $name $inputs $article $budget)))
         ($other $other)))
      (theory:request $name $inputs $budget Propose)))
(= (theory:infer $name $inputs $budget)
   (case (theory:propose $name $inputs $budget)
      (((Derived $n $q $proof) (quote (Inferred $n $q)))
       ($other $other))))

(= (theory:label $i)
   (if (< $i 3) (index-atom ("x" "y" "z") $i) (format-args "x{}" ($i))))
(= (theory:display $term) (theory:render (Contextual 0 $term)))
(= (theory:render $site)
   (let $n (pattern:width $site)
     (case (scope:view $site)
       (((Bound $i) (theory:label (- $n (+ $i 1))))
        ((Leaf $v) (format-args "{}" ($v)))
        ((Children $all)
          (let* ((($op $args) (decons-atom $all)) ($key (theory:render $op)))
             (if (or (== $key "All") (== $key "Some"))
                (case (scope:view (car-atom $args))
                   (((Children ($lam $body))
                     (format-args "({} {}, {})" ((if (== $key "All") "∀" "∃")
                        (theory:label $n) (theory:render $body))))
                    ($other (theory:format $key (map-atom $args $x (theory:render $x)) (theory:label $n)))))
                (theory:format $key (map-atom $args $x (theory:render $x)) (theory:label $n)))))
        ($bad "?")))))
(= (theory:format $op $xs $x)
   (case ($op $xs)
     ((("Lam" ($b)) (format-args "(fun {} => {})" ($x $b)))
      (("Lam" ($a $b)) (format-args "(fun {} : {} => {})" ($x $a $b)))
      (("Pi" ($a $b)) (format-args "(Π ({} : {}), {})" ($x $a $b)))
      (("Sigma" ($a $b)) (format-args "(Σ ({} : {}), {})" ($x $a $b)))
      (("In" ($a $b)) (format-args "({} ∈ {})" ($a $b)))
      (("Same" ($a $b)) (format-args "({} =ₛ {})" ($a $b)))
      (("Implies" ($a $b)) (format-args "({} → {})" ($a $b)))
      ($else
        (let $rest (foldl-atom $xs $op $s $part (format-args "{} {}" ($s $part)))
          (format-args "({})" ($rest)))))))

; A display is not a serialization or a certificate. In the presented
; signatures x,y,z,x3,... are reserved for this local rendering.
(= (theory:show $result)
    (case $result
      (((Inferred $n (has $t $a))
        (format-args "{} ⊢ {} : {}" ($n (theory:display $t) (theory:display $a))))
       ((Inferred $n (proves $t $a))
        (format-args "{} ⊢ {}" ($n (theory:display $a))))
       ((Inferred $n (computes $t $v $a))
        (format-args "{} ⊢ {} ↦ {} : {}"
           ($n (theory:display $t) (theory:display $v) (theory:display $a))))
       ($other $other))))
