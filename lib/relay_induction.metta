; One layer of a checked elimination in an immutable module.
; Extract only the calculation, keeping the motive and the original
; ordered source next to it for reassembly and dependent checking.
!(import! &self family)
!(import! &self relay (reverse))
!(import! &self pattern)
!(import-as! &self mathematics math)
!(import-as! &self conversion conv)
!(import! &self formation)
!(import-as! &self equations eqs)
!(import! &self theory)

(= (induction:width $fields)
   (foldl-atom (cdr-atom $fields) 0 $n $q
     (if (< $n 0) -1 (case $q ((Data (+ $n 1)) (Child (+ $n 2)) ($bad -1))))))

; Bare lambdas in the method prefix bind constructor fields, then
; recursive results. A typed lambda in the result is an object term.
(= (induction:body $site)
   (case (scope:view $site)
     (((Bound $i) True)
      ((Leaf $v)
        (formation:selected (quote (Nat zero Bool True False)) $v))
      ((Children $xs)
       (if (== $xs ()) False
         (let ($head $args) (decons-atom $xs)
           (case (scope:view $head)
              (((Leaf $op)
                (and (formation:selected (quote (succ Pair Fst Snd Id Refl Ann Pi Sigma Lam App)) $op)
                  (and (or (not (== $op Lam)) (== (size-atom $args) 2))
                     (foldl-atom $args True $ok $child (and $ok (induction:body $child))))))
               ($bad False))))))
      ($bad False))))

(= (induction:bind $n $site)
   (if (== $n 0)
     (if (induction:body $site) (eqs:node $site Return (cons-atom $site ())) Unsupported)
     (case (scope:view $site)
       (((Children ($op $body))
          (if (== (scope:view $op) (Leaf Lam))
             (eqs:node $site Accept
               (cons-atom (eqs:abs $site (induction:bind (- $n 1) $body)) ()))
             Unsupported))
        ($bad Unsupported)))))

(= (induction:method $cases $row)
   (let ($name $type $fields) $row
     (let* (($n (induction:width $fields))
            ($matches (filter-atom $cases (Case $key $body) (== $key $name))))
       (if (< $n 0) Unsupported
         (case $matches
           ((((Case $label $body)) (induction:bind $n (Contextual 0 $body)))
            ($bad Unsupported)))))))

(= (induction:arms $m $name $cases)
   (case (module:query $m (quote (type:induction $name)))
     (((Answers ((Induction $id (Inductive 0 $type $ctors))))
        (if (== (size-atom $cases) (size-atom $ctors))
           (foldl-atom (reverse (cdr-atom $ctors)) (Arms EndRows) $rest $row
             (case ($rest (induction:method (cdr-atom $cases) $row))
                ((((Arms $tail) (Contextual 0 $translated))
                     (quote (Arms (Row $translated $tail))))
                 ($bad (Outside method)))))
           (Outside coverage)))
      ($bad (Outside family)))))

(= (induction:prepare $m $e)
   (case $e
     (((IndG $name (Params) $motive $cases $is $t)
        (case (family:from $m $name)
          (((Presentation $ids $tags $ds $rows)
            (case (induction:arms $m $name $cases)
              (((Arms $cs)
                (case (family:word $tags (Contextual 0 $t))
                  (((Contextual 0 $w)
                     (quote (Eliminate $tags (unfoldAt $ds $rows $cs $w))))
                   ($bad (Outside ground)))))
               ($bad $bad))))
           ($bad $bad))))
      ($bad (Outside elimination)))))

(= (induction:lift $site $term)
   (foldl-atom (range-atom 0 (pattern:width $site)) (Contextual 0 $term) $cut $i
       (eqs:deeper $cut)))
(= (induction:tag $labels $site)
   (if (== $labels ()) Invalid
     (case (scope:view $site)
       (((Leaf FirstRow) (car-atom $labels))
        ((Children ($op $next))
           (if (== (scope:view $op) (Leaf AfterRow))
               (induction:tag (cdr-atom $labels) $next) Invalid))
        ($bad Invalid)))))

(= (induction:fields $tags $e $site)
   (case (scope:view $site)
     (((Leaf NoFields) ())
      ((Children ($op $x $rest))
        (if (== (scope:view $op) (Leaf Field))
            (cons-atom (induction:restore $tags $e $x)
                       (induction:fields $tags $e $rest))
            Invalid))
      ($bad Invalid))))

(= (induction:later $tags $e $site $indices $word)
   (let (IndG $name $params $motive $cases $old $t) $e
      (eqs:node $site IndG
        ((eqs:symbol $site $name)
         (induction:lift $site $params)
         (induction:lift $site $motive)
         (induction:lift $site $cases)
         (eqs:node $site Indices (induction:fields $tags $e $indices))
         (induction:restore $tags $e $word)))))

(= (induction:restore $tags $e $site)
   (case (scope:view $site)
     (((Children ($op $x $y))
       (case (scope:view $op)
         (((Leaf Again) (induction:later $tags $e $site $x $y))
          ((Leaf Build)
             (let* (($name (induction:tag $tags $x))
                    ($xs (induction:fields $tags $e $y)))
               (if (== $xs ()) (eqs:symbol $site $name) (eqs:node $site $name $xs))))
          ($other (scope:make $site (Children ($op (induction:restore $tags $e $x)
                                                   (induction:restore $tags $e $y))))))))
      ((Children $xs)
       (scope:make $site (Children (map-atom $xs $x (induction:restore $tags $e $x)))))
      ($leaf $site))))

; A successful proposal is pinned to the original indices. The
; residual is assembled only from a replayed conclusion.
(= (induction:result $e $tags $goal $proof $budget)
   (case (theory:evidence Dependent $goal $proof $budget)
     (((Evidence $system $answer $checked $env)
       (let* (((IndG $name $params $motive $cases $is $arg) $e)
              ((unfoldAt $ds $rows $arms $word $indices $value) $goal)
              ($needed (cons-atom Indices (family:tuple $indices))))
         (if (not (== $needed $is)) (Outside indices)
           (case (induction:restore $tags $e (Contextual 0 $value))
             (((Contextual 0 $rest)
               (quote (Opened $e $rest $goal (Evidence $system $answer $checked $env))))
              ($bad (Outside residual)))))))
      ($other $other))))

(= (induction:open $m $e $budget)
   (if (not (theory:budget $budget)) (Outside budget)
    (if (== $budget 0) (Pending budget)
     (case (math:review $m (quote (type:infer $e)))
       (((Judged $sig $req (Typed $T))
         (case (induction:prepare $m $e)
           (((Eliminate $tags $q)
              (case (theory:propose Dependent $q $budget)
                 (((Derived Dependent $goal $proof) (induction:result $e $tags $goal $proof $budget))
                  ($other $other))))
            ($bad $bad))))
        ((Judged $sig $req $error) (NotOpened $error))
        ($bad $bad))))))

; Comparison can force more computation than opening the branch.
(= (induction:compare $m $reading)
   (case $reading
     (((Opened $original $rest $goal $proof)
       (case (math:review $m (quote (type:infer $original)))
         (((Judged $sig $req (Typed $T))
           (math:review $m (quote (type:equal $T $original $rest))))
          ($bad $bad))))
      ($bad $bad))))

(= (induction:rebuild $m $e $goal $proof $budget)
   (case (math:review $m (quote (type:infer $e)))
     (((Judged $sig $req (Typed $T))
       (case (induction:prepare $m $e)
         (((Eliminate $tags $q)
           (case $goal
             (((unfoldAt $ds $rows $arms $word $is $value)
                (if (== $q (quote (unfoldAt $ds $rows $arms $word)))
                    (induction:result $e $tags $goal $proof $budget)
                    (Rejected question)))
              ($bad (Rejected question)))))
          ($other $other))))
      ($bad (Rejected declaration)))))

; A calculation alone need not expose its original motive or the
; spelling of the cases. Replay is a question at that original source.
(= (induction:replay $m $e $reading $budget)
   (if (not (theory:budget $budget)) (Outside budget)
    (if (== $budget 0) (Pending budget)
     (if (not (theory:closed (quote (For $e $reading)))) (Outside open)
       (case $reading
         (((Opened $original $rest $goal (Evidence Dependent $target $proof $sub))
           (if (not (== $original $e)) (Rejected source)
             (case (induction:rebuild $m $e $goal $proof $budget)
               (((Opened $a $b $c $d)
                 (if (== $reading (quote (Opened $a $b $c $d))) Replayed (Rejected reading)))
                ($bad $bad)))))
          ($bad (Outside reading))))))))

; A receiver supplies a type and motive level, not just the name
; of a method picked by a sender. Reproject the receiver's module.
(= (induction:packet $m $level $e $T $opening)
   (case $e
     (((IndG $name (Params) $motive $cases $is $t)
        (case (family:packet $m $name $e $T $opening)
          (((Packet $request $result) (quote (Layer $level $request $result)))
           ($bad $bad))))
      ($bad (Outside elimination)))))

(= (induction:submit $service $authority $budget $packets)
   (conv:audit $service $authority
     (map-atom $packets $row
       (case $row
         (((Layer $level $request $result) (quote (Opening $budget $row)))
          ($bad (quote (NotSubmitted $bad))))))))

; A pending call can be used several times, or not at all. Return
; each occurrence in the residual, at its own position and scope.
(= (induction:sites $site $path $acc)
   (case (scope:view $site)
     (((Children ()) $acc)
      ((Children $xs)
        (if (== (scope:view (car-atom $xs)) (Leaf IndG))
            (cons-atom (At (reverse $path) $site) $acc)
            (foldl-atom (range-atom 1 (size-atom $xs)) $acc $prev $i
               (induction:sites (index-atom $xs $i) (cons-atom $i $path) $prev))))
      ($atom $acc))))
(= (induction:pending (Opened $e $rest $goal $proof))
    (reverse (induction:sites (Contextual 0 $rest) () ())))

; Count references to the original argument slots, not to the
; innermost binder. In the raw term the domain of a lambda and
; the type in an annotation are erased; inspection still sees them.
(= (induction:read-count $site $outer $view)
   (case (scope:view $site)
     (((Bound $i) (if (== $outer (- (- (pattern:width $site) 1) $i)) 1 0))
      ((Children $xs)
       (let $terms (if (and (== $view Raw) (== (size-atom $xs) 3))
                       (case (scope:view (car-atom $xs))
                         (((Leaf Lam) (cons-atom (index-atom $xs 2) ()))
                          ((Leaf Ann) (cons-atom (index-atom $xs 2) ()))
                          ($other $xs))) $xs)
          (foldl-atom $terms 0 $n $x (+ $n (induction:read-count $x $outer $view)))))
      ($other 0))))

(= (induction:usage $cases $row $view)
   (let ($name $type $fields) $row
     (case (induction:method $cases $row)
       (((Contextual 0 $method)
          (let* (($site (Contextual 0 $method))
                 ($slots (cdr-atom $fields))
                 ($n (size-atom $slots))
                 ($args (range-atom 0 $n))
                 ($usage (map-atom $args $i (induction:read-count $site $i $view)))
                 ($recursive (filter-atom $args $i (== (index-atom $slots $i) Child)))
                 ($calls (map-atom (range-atom 0 (size-atom $recursive)) $j
                    (From (index-atom $recursive $j) (induction:read-count $site (+ $n $j) $view)))))
            (Uses $name (cons-atom Fields $usage) (cons-atom Calls $calls))))
        ($bad (Outside method))))))

(= (induction:uses $m $e $view)
   (if (not (or (== $view Raw) (== $view Written))) (Outside view)
     (case ($e (math:review $m (quote (type:infer $e))))
       ((((IndG $name (Params) $motive $cases $is $t) (Judged $sig $req (Typed $T)))
          (let* (($label (if (== (get-metatype $t) Expression) (car-atom $t) $t))
                 ((Answers ((Induction $id (Inductive 0 $kind $rows))))
                     (module:query $m (quote (type:induction $name)))))
            (case (filter-atom (cdr-atom $rows) ($tag $type $fields) (== $tag $label))
              ((($row) (induction:usage (cdr-atom $cases) $row $view))
               ($bad (Outside constructor))))))
        ($bad (Outside elimination))))))
