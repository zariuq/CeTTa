; Share scoped premise proofs by applying native lexical binders.

(= (gslt:bound-index-atom $index) (parse (format-args "^{}" ($index))))

(= (gslt:evidence-index $term)
   (let $name (repr $term)
     (if (str:starts-with $name "^")
         (let $index (parse (str:byte-slice $name 1 (str:byte-length $name)))
           (if (== (get-type $index) Number) (some $index) none))
         none)))

; A proof argument can be moved outside the claim when its object binders
; already close it. Guard evidence with an ambient index stays at its use.
(= (gslt:closed-evidence $term $depth)
   (case $term
     (((lam $body) (gslt:closed-evidence $body (+ $depth 1)))
      ($other
       (if (== (get-metatype $term) Expression)
           (gslt:closed-evidence-items (gslt:tuple-list $term) $depth)
           (case (gslt:evidence-index $term)
             (((some $index) (< $index $depth)) (none True))))))))

(= (gslt:closed-evidence-items LNil $depth) True)
(= (gslt:closed-evidence-items (LCons $term $rest) $depth)
   (and (gslt:closed-evidence $term $depth) (gslt:closed-evidence-items $rest $depth)))

(= (gslt:proof-argument $proof)
   (if (gslt:closed-evidence $proof 0) (ProofArgument $proof) $proof))

(= (gslt:map-proof-ports $visit $claim)
   (case $claim
     (((scope $sorts $body) (scope $sorts (gslt:map-proof-ports $visit $body)))
      ((lam $body) (lam (gslt:map-proof-ports $visit $body)))
      ((prove $sort $a $op $b $witness) (prove $sort $a $op $b (gslt:map-witness-ports $visit $op $witness)))
      ((step $sort $a $b $witness) (step $sort $a $b (gslt:map-witness-ports $visit ~> $witness)))
      ($leaf
       (if (== (car-atom $claim) each-proof)
           (cons-atom each-proof (gslt:map-premise-ports $visit (cdr-atom $claim))) $claim)))))

(= (gslt:map-premise-ports $visit $tuple)
   (map-atom $tuple $use ($visit (gslt:map-proof-ports $visit $use))))

(= (gslt:map-edge-ports $visit $edge)
   (case $edge
     (((symmetry $value $body) (symmetry $value (gslt:map-edge-ports $visit $body)))
      (($action $label $address $value $premises)
       (if (== (car-atom $premises) premises)
           (let $args (gslt:map-premise-ports $visit (cdr-atom $premises))
             (cons-atom $action ($label $address $value (cons-atom premises $args))))
           $edge))
      ($other $other))))

(= (gslt:map-witness-ports $visit $op $witness)
   (let $steps (cdr-atom $witness)
     (cons-atom witness (if (== $op ~>*)
                          (map-atom $steps $segment (gslt:map-proof-ports $visit $segment))
                          (map-atom $steps $edge (gslt:map-edge-ports $visit $edge))))))

; Count uses and discover dependencies once. Later arguments can cite
; earlier ones.
(= (gslt:count-proof-arguments $term $seen)
   (case $term
     (((ProofArgument $proof)
       (case (gslt:lookup-type $seen $proof)
         (((some $uses) (gslt:count-proof-use $proof $seen))
          (none (LCons ($proof 1) (gslt:count-proof-arguments $proof $seen))))))
      ($other (if (== (get-metatype $term) Expression)
                  (gslt:count-proof-argument-items (gslt:tuple-list $term) $seen)
                  $seen)))))

(= (gslt:count-proof-use $proof (LCons ($known $uses) $rest))
   (if (== $known $proof) (LCons ($known (+ $uses 1)) $rest)
       (LCons ($known $uses) (gslt:count-proof-use $proof $rest))))

(= (gslt:count-proof-argument-items LNil $seen) $seen)
(= (gslt:count-proof-argument-items (LCons $term $rest) $seen)
   (gslt:count-proof-argument-items $rest (gslt:count-proof-arguments $term $seen)))

(= (gslt:repeated-proof-arguments LNil) LNil)
(= (gslt:repeated-proof-arguments (LCons ($proof $count) $rest))
   (let $tail (gslt:repeated-proof-arguments $rest)
     (if (> $count 1) (LCons $proof $tail) $tail)))

(= (gslt:inline-proof-arguments $shared $term)
   (case $term
     (((ProofArgument $proof)
       (if (gslt:member $proof $shared) (ProofArgument $proof)
           (gslt:inline-proof-arguments $shared $proof)))
      ($other (if (== (get-metatype $term) Expression)
                  (map-atom $term $part (gslt:inline-proof-arguments $shared $part)) $term)))))

(= (gslt:abstract-proof-argument $argument $depth $term)
   (case $term
     (((ProofArgument $proof)
       (if (== $argument $proof) (gslt:bound-index-atom $depth) (ProofArgument $proof)))
      ((lam $body) (lam (gslt:abstract-proof-argument $argument (+ $depth 1) $body)))
      ($other (if (== (get-metatype $term) Expression)
                  (map-atom $term $part (gslt:abstract-proof-argument $argument $depth $part))
                  (case (gslt:evidence-index $term)
                    (((some $i) (if (< $i $depth) $term (gslt:bound-index-atom (+ $i 1))))
                     (none $term))))))))

(= (gslt:bind-proof-arguments $shared LNil $claim) $claim)
(= (gslt:bind-proof-arguments $shared (LCons $proof $rest) $claim)
   (let* (($body (gslt:abstract-proof-argument $proof 0 $claim))
          ($input (gslt:inline-proof-arguments $shared $proof))
          ($cut (cons-atom @apply ((lam $body) $input))))
     (gslt:bind-proof-arguments $shared $rest $cut)))

(= (gslt:share-witness $op $witness)
   (let* (($marked (gslt:map-witness-ports gslt:proof-argument $op $witness))
          ($shared (gslt:repeated-proof-arguments (gslt:count-proof-arguments $marked LNil))))
     (gslt:bind-proof-arguments $shared $shared (gslt:inline-proof-arguments $shared $marked))))

(= (gslt:share-computation (scope $sorts $body)) (scope $sorts (gslt:share-computation $body)))
(= (gslt:share-computation (lam $body)) (lam (gslt:share-computation $body)))
(= (gslt:share-computation (prove $sort $a $op $b $witness))
   (prove $sort $a $op $b (gslt:share-witness $op $witness)))

; A checked reading numbers definitions in dependency order. Lower its
; references to the same lexical witness applications as shared arguments.
(= (gslt:reading-argument $use)
   (case $use (((proof-ref $id) (ProofArgument (Citation $id))) ($other $other))))

(= (gslt:proof-definitions $next LNil) LNil)
(= (gslt:proof-definitions $next (LCons $proof $rest))
   (LCons (ProofDefinition $next $proof) (gslt:proof-definitions (+ $next 1) $rest)))

(= (gslt:mark-proof-definitions LNil) LNil)
(= (gslt:mark-proof-definitions (LCons (ProofDefinition $id $proof) $rest))
   (LCons ((Citation $id) (gslt:map-proof-ports gslt:reading-argument $proof))
     (gslt:mark-proof-definitions $rest)))

(= (gslt:insert-proof-argument $key $input $term)
   (case $term
     (((ProofArgument $argument)
       (if (== $argument $key) $input $term))
      ($other (if (== (get-metatype $term) Expression)
                  (map-atom $term $part (gslt:insert-proof-argument $key $input $part)) $term)))))

(= (gslt:bind-proof-definitions LNil $uses $witness) $witness)
(= (gslt:bind-proof-definitions (LCons ($key $input) $rest) $uses $witness)
   (let $count (gslt:get-or (gslt:lookup-type $uses $key) 0)
     (if (== $count 0)
         (gslt:bind-proof-definitions $rest $uses $witness)
         (gslt:bind-proof-definitions $rest (gslt:count-proof-arguments $input $uses)
           (if (== $count 1)
               (gslt:insert-proof-argument $key $input $witness)
               (cons-atom @apply ((lam (gslt:abstract-proof-argument $key 0 $witness)) $input)))))))

(= (gslt:bind-proof-reading $definitions (scope $sorts $body))
   (scope $sorts (gslt:bind-proof-reading $definitions $body)))
(= (gslt:bind-proof-reading $definitions (lam $body))
   (lam (gslt:bind-proof-reading $definitions $body)))
(= (gslt:bind-proof-reading $definitions (prove $sort $a $op $b $witness))
   (let* (($marked (gslt:map-witness-ports gslt:reading-argument $op $witness))
          ($inputs (gslt:mark-proof-definitions $definitions))
          ($uses (gslt:count-proof-arguments $marked LNil)))
     (prove $sort $a $op $b (gslt:bind-proof-definitions (gslt:reverse $inputs) $uses $marked))))

(= (gslt:reading-claim (ComputationReading $definitions $root))
   (gslt:bind-proof-reading $definitions $root))
