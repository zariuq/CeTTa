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
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body)) (gslt:closed-evidence $body (+ $depth 1)))
      (none
       (if (== (get-metatype $term) Expression)
           (gslt:closed-evidence-items (gslt:tuple-list $term) $depth)
           (case (gslt:evidence-index $term)
             (((some $index) (< $index $depth)) (none True))))))))

(= (gslt:closed-evidence-items LNil $depth) True)
(= (gslt:closed-evidence-items (LCons $term $rest) $depth)
   (and (gslt:closed-evidence $term $depth) (gslt:closed-evidence-items $rest $depth)))

(= (gslt:proof-argument $proof)
   (if (gslt:closed-evidence $proof 0) (ProofArgument $proof) $proof))

; Only the premise ports of a proof contain citations. A language term in
; the same proof can itself have a constructor called judgment or proof-ref.
; Visiting the ports in replay order also works after a change of signature
; has permuted the members of a carrier.
(= (gslt:walk-fields $part $state LNil) (Pair LNil $state))
(= (gslt:walk-fields $part $state (LCons $a $rest))
   (let* (((Pair $first $next) ($part $state $a))
          ((Pair $tail $after) (gslt:walk-fields $part $next $rest)))
     (Pair (LCons $first $tail) $after)))

(= (gslt:walk-tuple $part $state $tuple)
   (let* ((($head $args) (decons-atom $tuple))
          ((Pair $items $after) (gslt:walk-fields $part $state (gslt:tuple-list $args))))
     (Pair (gslt:tagged $head $items) $after)))

(= (gslt:walk-claim $state $proof)
   (case $proof
     (((scope $sorts $body)
       (let (Pair $new $after) (gslt:walk-claim $state $body) (Pair (scope $sorts $new) $after)))
      ((prove $sort $a $op $b $witness)
       (let (Pair $new $after) (gslt:walk-witness $state $op $witness)
         (Pair (prove $sort $a $op $b $new) $after)))
      ((step $sort $a $b $witness)
       (let (Pair $new $after) (gslt:walk-witness $state ~> $witness)
         (Pair (step $sort $a $b $new) $after)))
      ($leaf
       (case (gslt:binder-form $proof)
         (((some (Binder $head $label $body))
           (let (Pair $new $after) (gslt:walk-claim $state $body)
             (Pair (gslt:rebind $head $new) $after)))
          (none (if (and (== (get-metatype $proof) Expression) (not (== $proof ())))
                    (if (gslt:member (car-atom $proof) (LCons each-proof (LCons premises LNil)))
                        (gslt:walk-tuple gslt:walk-port $state $proof) (Pair $proof $state))
                    (Pair $proof $state)))))))))

(= (gslt:walk-witness $state $op $witness)
   (gslt:walk-tuple (if (== $op ~>*) gslt:walk-claim gslt:walk-edge) $state $witness))

(= (gslt:walk-edge $state $edge)
   (case $edge
     (((symmetry $value $body)
       (let (Pair $new $after) (gslt:walk-edge $state $body) (Pair (symmetry $value $new) $after)))
      (($action $label $address $value $premises)
       (if (== (car-atom $premises) premises)
           (let (Pair $new $after) (gslt:walk-tuple gslt:walk-port $state $premises)
             (Pair (gslt:prepend-field $action ($label $address $value $new)) $after))
           (Pair $edge $state)))
      ($other (Pair $other $state)))))

; Selection belongs to the caller. Visit the cited proof exactly
; once, so callers with different choices can share the same body.
(= (gslt:walk-port $state $use)
   (case $use
     (((matched $choice $body)
       (let (Pair $new $after) (gslt:walk-port $state $body)
         (Pair (matched $choice $new) $after)))
      ($plain
       (let (Pair $proof $next) (gslt:walk-claim $state $plain)
         (gslt:visit-port $next $proof))))))

(= (gslt:visit-port (MapPorts $f) $proof) (Pair ($f $proof) (MapPorts $f)))
(= (gslt:map-proof-ports $visit $claim)
   (let (Pair $proof $after) (gslt:walk-claim (MapPorts $visit) $claim) $proof))
(= (gslt:map-witness-ports $visit $op $witness)
   (let (Pair $proof $after) (gslt:walk-witness (MapPorts $visit) $op $witness) $proof))

; A local port is an occurrence, even if another port cites the same child.
; A shared definition is checked once at its first use.
(= (gslt:definition-at LNil $port) none)
(= (gslt:definition-at (LCons (ProofDefinition $id $proof) $rest) $port)
   (if (== $id $port) (some $proof) (gslt:definition-at $rest $port)))

(= (gslt:visit-port (LinkPorts $parents $definitions $seen $next $rev) $use)
   (let $state (LinkPorts $parents $definitions $seen $next $rev)
     (case $use
       (((RuleParent $graph $slot)
         (Pair (judgment $next)
               (LinkPorts $parents $definitions $seen (+ $next 1) (LCons $use $rev))))
        ((judgment $old)
         (let (some $parent) (gslt:nth $parents (- $old 1))
           (Pair (judgment $next)
                 (LinkPorts $parents $definitions $seen (+ $next 1) (LCons $parent $rev)))))
        ((proof-ref $id)
         (case (gslt:definition-at $seen $id)
           (((some $body) (Pair $use $state))
            (none
             (let* (((some $body) (gslt:definition-at $definitions $id))
                    ((Pair $new (LinkPorts $ps $defs $visited $i $rs)) (gslt:walk-claim $state $body)))
               (Pair $use (LinkPorts $ps $defs (LCons (ProofDefinition $id $new) $visited) $i $rs)))))))
        ($other (Pair $other $state))))))

(= (gslt:link-reading $reading LNil) (Pair $reading LNil))
(= (gslt:link-reading $reading (LCons $first $rest))
   (gslt:link-arguments $reading (LCons $first $rest)))

(= (gslt:link-arguments (ComputationReading $defs $claim) $children)
   (let* (($state (LinkPorts $children $defs LNil 1 LNil))
          ((Pair $image (LinkPorts $parents $ignored $used $next $rev)) (gslt:walk-claim $state $claim)))
     (Pair (ComputationReading (gslt:reverse $used) $image) (gslt:reverse $rev))))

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
      ($other
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (gslt:rebind $head (gslt:abstract-proof-argument $argument (+ $depth 1) $body)))
          (none
           (if (== (get-metatype $term) Expression)
               (map-atom $term $part (gslt:abstract-proof-argument $argument $depth $part))
               (case (gslt:evidence-index $term)
                 (((some $i) (if (< $i $depth) $term (gslt:bound-index-atom (+ $i 1))))
                  (none $term)))))))))))

; A shared premise binds inside the path and keeps its original frame
; policy. Transform the body under each binder, leaving the arguments
; and their order intact. A pending result carries no proof to rebind.
(= (gslt:map-witness-body $visit $state $w)
   (case $w
     (((@apply $function $input)
       (case (gslt:binder-form $function)
         (((some (Binder $head $_ $body))
           (case (gslt:map-witness-body $visit $state $body)
             (((Ok $new)
               (Ok (gslt:prepend-field @apply ((gslt:rebind $head $new) $input))))
              ($other $other))))
          (none ($visit $state $w)))))
      ($other ($visit $state $w)))))

(= (gslt:bind-proof-arguments $shared LNil $claim) $claim)
(= (gslt:bind-proof-arguments $shared (LCons $proof $rest) $claim)
   (let* (($body (gslt:abstract-proof-argument $proof 0 $claim))
          ($input (gslt:inline-proof-arguments $shared $proof))
          ($cut (gslt:prepend-field @apply ((lam $body) $input))))
     (gslt:bind-proof-arguments $shared $rest $cut)))

(= (gslt:share-witness $op $witness)
   (let* (($marked (gslt:map-witness-ports gslt:proof-argument $op $witness))
          ($shared (gslt:repeated-proof-arguments (gslt:count-proof-arguments $marked LNil))))
     (gslt:bind-proof-arguments $shared $shared (gslt:inline-proof-arguments $shared $marked))))

(= (gslt:share-computation $claim)
   (case $claim
     (((scope $sorts $body) (scope $sorts (gslt:share-computation $body)))
      ((prove $_ $_1 $_2 $_3 (recorded $_4)) $claim)
      ((prove $sort $a $op $b $witness) (prove $sort $a $op $b (gslt:share-witness $op $witness)))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body)) (gslt:rebind $head (gslt:share-computation $body)))
          (none $claim)))))))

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
               (gslt:prepend-field @apply ((lam (gslt:abstract-proof-argument $key 0 $witness)) $input)))))))

(= (gslt:bind-proof-reading $definitions $claim)
   (case $claim
     (((scope $sorts $body) (scope $sorts (gslt:bind-proof-reading $definitions $body)))
      ((prove $sort $a $op $b $witness)
       (let* (($marked (gslt:map-witness-ports gslt:reading-argument $op $witness))
              ($inputs (gslt:mark-proof-definitions $definitions))
              ($uses (gslt:count-proof-arguments $marked LNil)))
         (prove $sort $a $op $b (gslt:bind-proof-definitions (gslt:reverse $inputs) $uses $marked))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (gslt:rebind $head (gslt:bind-proof-reading $definitions $body)))
          (none $claim)))))))

(= (gslt:reading-claim (ComputationReading $definitions $root))
   (gslt:bind-proof-reading $definitions $root))
