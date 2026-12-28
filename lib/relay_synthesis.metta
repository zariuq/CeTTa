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
                  (map-atom $args $x (theory:read-field $site $x)))))))))
(= (theory:read-result $raw)
   (case (theory:read-field (eqs:root) $raw)
     (((Contextual 0 $term) $term)
      ($bad InvalidScope))))

; Exact label syntax for positional guests. Rebuild local occurrences
; through the scope service, not by parsing printed variable names.
(= (theory:literal-field $site $raw)
   (if (== (get-metatype $raw) Symbol)
     (theory:read-index $site $raw)
     (case $raw
       (((lam $body) (eqs:abs $site (theory:literal-field (eqs:deeper $site) $body)))
        ($call
          (let ($label $args) (decons-atom $call)
            (eqs:node $site $label (map-atom $args $x (theory:literal-field $site $x)))))))))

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
(= (theory:conclusion $inputs $proof)
   (theory:conclusion-with theory:read-result $inputs $proof))
(= (theory:conclusion-with $read $inputs $proof)
   (let* (($root (theory:last $proof)) ($sequent (index-atom $root 1))
          ($xs (case $sequent
            (((sequent $j $args $ctx) (theory:after-inputs $inputs $args))
             ((sequent $j $in $out $ctx) (if (== $out arguments) () (cdr-atom $out))))))
          ($tail (map-atom $xs $x ($read $x))))
     (foldl-atom (reverse $inputs) $tail $rest $x (cons-atom $x $rest))))
(= (theory:checked-output $name $inputs $proof $budget)
   (let $full (theory:conclusion $inputs $proof)
     (case (theory:replay $name $full $proof $budget)
       (((Checked $n) (quote (Derived $name $full $proof)))
        ($other $other)))))
; A search can return several articles at the same conclusion. Keep
; their occurrences separate until the consumer selects an observation.
; No article in this tuple has yet passed conclusion replay.
(= (theory:candidates $name $inputs $budget)
   (theory:from-trace $name (theory:request $name $inputs $budget Infer)))

; A choice of search order is not authority. Pin both the recovered
; outputs and the original inputs to a replay without the preference.
(= (theory:select $name $inputs $budget)
   (case (theory:from-trace $name (theory:request $name $inputs $budget Select))
     (((Candidates ($proof)) (theory:checked-output $name $inputs $proof $budget))
      ((Candidates $other) (Outside selection))
      ((NotDerived $n) (Pending selection))
      ($bad $bad))))

; Input-mode derivations can use a shared dictionary. Reconstruct only
; the output operands of the final sequent. The normal judgment reader
; still checks the entire article against both inputs and outputs.
(= (theory:cells $table $bound $indices $fuel)
   (if (== $indices ()) (Read () $fuel)
     (let ($i $rest) (decons-atom $indices)
       (case (theory:cell $table $bound $i $fuel)
         (((Read $value $n)
           (case (theory:cells $table $bound $rest $n)
             (((Read $vs $m) (Read (cons-atom $value $vs) $m))
              ($bad $bad))))
          ($bad $bad))))))

(= (theory:cell $table $bound $i $fuel)
   (if (or (< $i 1) (>= $i $bound)) (Outside reference)
     (if (<= $fuel 0) (Pending output)
       (let* (($entry (index-atom $table $i)) ($n (- $fuel 1)))
         (case $entry
           (((lam $body)
             (case (theory:cell $table $i $body $n)
               (((Read $t $m) (quote (Read (lam $t) $m))) ($bad $bad))))
            ((bound $j) (Read (str:string->symbol (format-args "^{}" ($j))) $n))
            ($x (if (== (get-metatype $x) Expression)
                  (let ($op $args) (decons-atom $x)
                     (if (and (== $op app) (== (car-atom $args) "@tuple"))
                         (theory:cells $table $i (cdr-atom $args) $n)
                         (Outside cell)))
                  (Read $x $n)))))))))

(= (theory:outputs $proof $budget)
   (let* (($table (index-atom $proof 1)) ($root (theory:last $proof))
          ($i (index-atom (index-atom $root 1) 3)))
      (if (and (> $i 0) (< $i (size-atom $table)))
        (case (index-atom $table $i)
           (((app "arguments") (Read () $budget))
            ($entry (if (and (== (car-atom $entry) app) (== (index-atom $entry 1) "arguments"))
                         (theory:cells $table $i (cdr-atom (cdr-atom $entry)) $budget)
                         (Outside outputs)))))
        (Outside outputs))))

; A positional sequent holds one dictionary reference per field.
; Split sequents have a single reference to the output tuple.
(= (theory:shared-results $inputs $proof $budget)
   (case (index-atom (theory:last $proof) 1)
     (((sequent $j $args $ctx)
       (let $table (index-atom $proof 1)
         (theory:cells $table (size-atom $table) (theory:after-inputs $inputs $args) $budget)))
      ($split (theory:outputs $proof $budget)))))

(= (theory:select-shared $name $inputs $budget)
   (case (theory:from-trace $name (theory:request $name $inputs $budget SelectShared))
     (((Candidates ($proof))
        (case (theory:shared-results $inputs $proof $budget)
          (((Read $raw $n)
            (let* (($results (map-atom $raw $x (theory:read-result $x)))
                   ($full (union-atom $inputs $results)))
               (case (theory:replay $name $full $proof $budget)
                 (((Checked $ok) (quote (Derived $name $full $proof)))
                  ($bad $bad)))))
           ($bad $bad))))
      ((Candidates $other) (Outside selection))
      ((NotDerived $n) (Pending selection))
      ($bad $bad))))

(= (theory:from-trace $name $result)
   (case $result
      (((Outside $reason) (Outside $reason))
       ((Pending $reason) (Pending $reason))
       ($trace (case (theory:verdict $trace)
          (((queried $j answered)
             (Candidates (filter-atom $trace $row (== (car-atom $row) derivation))))
           ((queried $j refused) (NotDerived $name))
           ((queried $j undecided) (Pending selection))
           ((queried $j incomplete) (Pending search))
           ($other (Outside response))))))))
(= (theory:propose $name $inputs $budget)
   (case (theory:candidates $name $inputs $budget)
     (((Candidates $proofs)
       (let $article (reflect $proofs)
          (theory:checked-output $name $inputs $article $budget)))
      ($other $other))))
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
