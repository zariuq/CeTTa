; A checked public goal has data at the declared ports. In particular a
; Turing-complete guest may name its own controls, but a client cannot
; address a private continuation of the compiled program.
!(import! &self family-equations (tel:fresh))

(= (theory:member $x $xs)
   (foldl-atom $xs False $seen $y (or $seen (== $x $y))))

(= (theory:program $page $role)
   (str:join "" (map-atom (theory:instructions $page $role) $i (theory:block $i))))

; Terms on the boundary have constructor strings and native, named
; binders. Check each sort including the sorts of local occurrences.
; Simultaneously recover the lexical address for Relay's scoped reader.
(= (theory:local $scope $type $x)
   (if (== (get-metatype $x) Symbol)
      (let* (($label (str:concat (str:symbol->string $x) "."))
             ($n (size-atom $scope)))
        (foldl-atom (range-atom 0 $n) Invalid $prior $i
          (let (At $key $ty) (index-atom $scope $i)
            (if (== $key $label)
               (if (== $type $ty)
                  (str:string->symbol (format-args "^{}" ((- $n (+ 1 $i))))) Invalid)
               $prior))))
      Invalid))

(= (theory:fields $page $scope $types $args)
   (if (== (size-atom $types) (size-atom $args))
      (foldl-atom (range-atom 0 (size-atom $types)) (Fields ()) $acc $i
        (case $acc
          (((Fields $xs)
            (case (theory:field-at $page $scope (index-atom $types $i) (index-atom $args $i))
              ((Invalid Invalid) ($t (Fields (union-atom $xs (cons-atom $t ())))))))
           ($bad $bad))))
      Invalid))

(= (theory:binder-key $key)
   (if (== (get-metatype $key) Symbol)
       (let $name (str:symbol->string $key)
         (and (not (== $name ".")) (str:ends-with $name ".")))
       False))

(= (theory:field-at $page $scope $type $raw)
   (if (== (get-metatype $raw) Expression)
      (if (== $raw ()) Invalid
        (let ($key $args) (decons-atom $raw)
          (case $type
            (((Arrow $a $b)
              (if (and (theory:binder-key $key) (== (size-atom $args) 1))
                 (let* (($label (str:symbol->string $key))
                        ($next (union-atom $scope (cons-atom (At $label $a) ()))))
                   (case (theory:field-at $page $next $b (car-atom $args))
                     ((Invalid Invalid) ($body (quote (lam $body))))))
                 Invalid))
             ($base
              (if (== (get-type $key) (Typed String))
                (case (theory:shape-at $page $key)
                  (((Shape $sort $types)
                     (if (== $sort $base)
                       (case (theory:fields $page $scope $types $args)
                         (((Fields $xs) (cons-atom $key $xs)) ($bad Invalid)))
                       Invalid))
                   ($other Invalid)))
                Invalid))))))
      (if (== (get-metatype $raw) Symbol)
          (theory:local $scope $type $raw)
          (if (== (get-type $raw) (Typed String)) (theory:literal-at $page $type $raw) Invalid))))

; The observer stops on a closed singleton answer. A positive selection
; witnesses reachability. Only exhaustion permits a negative conclusion.
(= (theory:answer $name $trace)
   (case $trace
     ((($_ (selected (answer)) $report) (Found ()))
      (($_ (selected $reply) $report)
       (if (== (car-atom $reply) answer) (Found (cdr-atom $reply)) (Outside response)))
      (($_ (explored (states $s) (work $w) (finished true) (cycle false))) (NotDerived $name))
      (($_ (explored (states $s) (work $w) (finished true) (cycle true))) (Pending search))
      (($_ (explored (states $s) (work $w) (finished false) (cycle $c))) (Pending search))
      ($other (Outside response)))))

(= (theory:ask-program $name $image $role $call $outputs $budget)
   (case (theory:query-program $name (theory:program $image $role) $call $outputs True $budget)
     (((Replies ($args)) (Found $args))
      ($bad $bad))))

(= (theory:decide $name $row $goal $budget)
   (let* (($types (cdr-atom (index-atom $row 4)))
          ($role (case (theory:proof-family $name) (((For $source $labels) check) ($plain plain)))))
     (case (theory:fields $name () $types (cdr-atom $goal))
       (((Fields $read)
         (case (theory:ask-program $name $name $role $goal () $budget)
           (((Found ()) (Checked $name)) ($other $other))))
        (Invalid (NotDerived $name))))))

; Recognition can merge states differing only in a proposed proof.
; Derive no proof at all on a negative search. The recorder returns
; a proof at the first output position of the same public judgment.
(= (theory:record $name $target $row $goal $budget)
   (case (theory:decide $name $row $goal $budget)
     (((Checked $page)
       (let* ((($head $fields) (decons-atom $goal))
              ($n (- (size-atom (index-atom $row 2)) 1))
              ($slot (tel:fresh 1))
              ($prefix (map-atom (range-atom 0 $n) $i (index-atom $fields $i)))
              ($rest (map-atom (range-atom $n (size-atom $fields)) $i (index-atom $fields $i)))
              ($call (cons-atom $head (union-atom $prefix (union-atom $slot $rest)))))
         (case (theory:ask-program $name $target record $call $slot $budget)
           (((Found ($witness))
             (let (Fields $values) (theory:fields $name () (cdr-atom (index-atom $row 4)) $fields)
               (quote (ByProof $target ($head $witness) $values))))
            ((NotDerived $who) (Rejected missing-witness))
            ($bad $bad)))))
      ($other $other))))

; A proof-input page computes the remaining fields from its one
; supplied proof. The result remains a proposal until replay at the
; receiving claim. Nobody can select the checking program in the data.
(= (theory:receive $name $row $goal $budget)
   (let* (($types (cdr-atom (index-atom $row 4)))
          ($slots (tel:fresh (- (size-atom $types) 1)))
          ($call (union-atom $goal $slots)))
     (case (theory:fields $name () (cons-atom (car-atom $types) ()) (cdr-atom $goal))
       ((Invalid (NotDerived $name))
        ((Fields $given)
         (case (theory:ask-program $name $name check $call $slots $budget)
           (((Found $args)
             (case (theory:fields $name () (cdr-atom $types) $args)
               (((Fields $results) (quote (Candidates ((ByProof $name $goal $results)))))
                (Invalid (Rejected proof-term)))))
            ($bad $bad))))))))

; A receipt binds both the proof input and all recovered outputs.
; Compare the supplied output columns under their binders, then run
; the same checker at the caller's independent conclusion.
(= (theory:recheck $name $row $goal $receipt $budget)
   (case $receipt
     (((ByProof $page ($head $term) $values)
       (if (and (== $page $name) (and (== $head (car-atom $goal)) (== $term (index-atom $goal 1))))
          (let $types (cdr-atom (index-atom $row 4))
             (case (theory:fields $name () $types (cdr-atom $goal))
               (((Fields $computed)
                 (if (== (cdr-atom $computed) $values)
                    (case (theory:ask-program $name $name check $goal () $budget)
                      (((Found ()) (Checked $name))
                       ((NotDerived $n) (Rejected article))
                       ((Pending $why) (Pending replay))
                       ($status $status)))
                    (Rejected article)))
                ($other (Rejected article)))))
          (Rejected article)))
      ($other (Rejected article)))))

; A shared receipt uses the same witness as the direct request. Decoding
; recovers data only. Replay must compare the original question and check
; the proof even if the frame, references and scope are all well formed.
(= (theory:store-proof $how $proof)
   (if (== $how Shared)
     (let $data (transform:pack $proof)
       (if (== (get-type $data) (Typed String)) (QDag $data) (Pending output)))
     $proof))
(= (theory:open-proof $receipt)
   (case $receipt
     (((QDag $data)
       ; The 4 MiB limit is on decoded Relay text. The firing budget
       ; measures work. A shortage of work cannot make a bad article.
       (case (transform:unpack $data 4194304)
         (((ByProof $name $call $outputs) (quote (ByProof $name $call $outputs)))
          ($other (Rejected article)))))
      ($plain $plain))))

(= (theory:report-proof $name $claim $goal $receipt $mode $budget)
   (case $mode
     ((Discover (FoundProof $receipt))
      ((Shared Discover) (quote (Derived $name $claim $receipt)))
      (Check (Checked $name))
      ($explain
       (case (theory:open-proof $receipt)
         (((ByProof $page $call $values)
           (quote (Evidence $name $goal $receipt (ProofFields $call $values))))
          ($bad $bad)))))))

(= (theory:check-receipt $name $row $goal $article $budget)
   (theory:recheck $name $row $goal (theory:open-proof $article) $budget))

(= (theory:receiver $name $claim $row $goal $action $budget)
   (case $action
     ((Check (theory:decide $name $row $goal $budget))
      ((Replay $article) (theory:check-receipt $name $row $goal $article $budget))
      ((Instances $article)
       (case (theory:check-receipt $name $row $goal $article $budget)
         (((Checked $ok) (theory:report-proof $name $claim $goal $article Explain $budget))
          ($bad $bad))))
      (Infer (theory:receive $name $row $goal $budget))
      (Select (theory:receive $name $row $goal $budget))
      (SelectShared
       (case (theory:receive $name $row $goal $budget)
         (((Candidates ($proof))
           (case (theory:store-proof Shared $proof)
             (((QDag $wire) (quote (Candidates ((QDag $wire))))) ($failure $failure))))
          ($bad $bad))))
      ($other
       (let* (($input (cons-atom (car-atom $goal) (cons-atom (index-atom $goal 1) ())))
              ($how (case $action (((Shared $use) Shared) ($mode Plain)))))
         (case (theory:receive $name $row $input $budget)
           (((Candidates ($proof))
             (case (theory:recheck $name $row $goal $proof $budget)
               (((Checked $ok)
                 (case (theory:store-proof $how $proof)
                   (((Pending $cut) (Pending $cut))
                    ($stored (theory:report-proof $name $claim $goal $stored $action $budget)))))
                ((Rejected $why) (NotDerived $name))
                ($status $status))))
            ($bad $bad))))))))
; Recording produces a proposal. A consumer requesting evidence also
; replays that proposal against its independently specified endpoint.
(= (theory:issue $name $target $row $claim $goal $action $budget)
   (case (theory:record $name $target $row $goal $budget)
     (((ByProof $page $call $values)
       (let* (($proof (quote (ByProof $page $call $values)))
              ($how (case $action (((Shared $use) Shared) ($mode Plain))))
              ($stored (theory:store-proof $how $proof)))
         (case $stored
           (((Pending $cut) $stored)
            ($article
             (case $action
               ((Discover (FoundProof $article))
                ((Shared Discover) (quote (Derived $name $claim $article)))
                (Explain (theory:replay-at-source $name $target $claim $goal $article $budget Explain))
                ((Shared Explain) (theory:replay-at-source $name $target $claim $goal $article $budget Explain))
                ($other (Outside operation)))))))))
      ($bad $bad))))

; A proof using only the shared part of two signatures can travel
; even if neither theory contains the other. The source and receiver
; must each admit the entire supplied term at the requested conclusion.
; A public proof-input interface has its own explicit owner.
(= (theory:local-article $page $head $term $goal $values $budget)
   (let* (($fields (cons-atom $term (cdr-atom $goal)))
          ($full (cons-atom $head $fields))
          ($modes (theory:records (theory:modes $page)))
          ($row (theory:question-mode $modes $full False)))
     (if (== $row False) (Rejected article)
         (theory:recheck $page $row $full (quote (ByProof $page ($head $term) $values)) $budget))))
(= (theory:source-authority $page $target $head $term $goal $values $budget)
   (if (== $page $target) Ok
     (case (theory:proof-family $page)
       (((For $source $labels)
         (case (theory:local-article $page $head $term $goal $values $budget)
           (((Checked $from-page) Ok) ($bad $bad))))
        ($bad (Rejected article))))))
(= (theory:replay-at-source $name $target $claim $goal $article $budget $mode)
   (case (theory:open-proof $article)
     (((ByProof $page ($head $term) $values)
       (if (== $head (car-atom $goal))
          (case (theory:source-authority $page $target $head $term $goal $values $budget)
            ((Ok (case (theory:local-article $target $head $term $goal $values $budget)
                   (((Checked $ok) (theory:report-proof $name $claim $goal $article $mode $budget))
                    ($other $other))))
             ($bad $bad)))
          (Rejected article)))
      ($bad (Rejected article)))))

; Enumerating a relation and selecting one witness have different
; completion conditions. A partial frontier cannot stand for every
; output of a modal step.
(= (theory:all-answers $name $trace)
   (case (theory:last $trace)
     (((explored (states $s) (work $w) (finished true) (cycle false) (other-outcomes $other))
       (let* (($rows (filter-atom $trace $r (== (car-atom $r) outcome)))
              ($replies (map-atom $rows $r
                 (case $r (((outcome $v) (cdr-atom $v)) ($bad Invalid))))))
         (if (== $rows ()) (NotDerived $name)
           (if (theory:member Invalid $replies) (Outside response)
             (if (theory:closed $replies) (Replies $replies) (Pending outputs))))))
      ($other (Pending search)))))

(= (theory:query-text $call $slots)
   (let* (($reply (cons-atom answer $slots))
          ($source (quote (Source (Record (goal $call (@ $reply))))))
          ($text (source:write metta $source)))
     (if (=alpha (source:read metta $text) $source) (Command $text) (Outside command))))

(= (theory:query-text-at $name $program $text $select $budget)
   (let* (($how (if $select "first" "outcomes"))
          ($profile (format-args "budget={},{}=answer" ($budget $how)))
          ($trace (transform:outcomes (str:concat $program $text) $profile)))
     (if $select
        (case (theory:answer $name $trace)
          (((Found $xs) (Replies (cons-atom $xs ()))) ($bad $bad)))
        (theory:all-answers $name $trace))))

(= (theory:query-program $name $program $call $slots $select $budget)
   (case (theory:query-text $call $slots)
     (((Command $text) (theory:query-text-at $name $program $text $select $budget))
      ($bad $bad))))

; A search for one witness may merge states that differ only in the
; proof accumulated so far. Its only proposal is a firing word. Replay
; it in the full recorder before returning anything, then the caller
; checks the resulting witness at the independent conclusion.
(= (theory:guide $name $target $call $slots $budget)
   (case (theory:query-text $call $slots)
     (((Command $text)
       (let* (($profile (format-args "budget={},first=answer,record=steps" ($budget)))
              ($image (str:concat (theory:program $target guide) $text)))
         (case (transform:outcomes $image $profile)
           ((($_ (selected $ignored) $steps (explored (states $s) (work $w) (finished $done) (cycle $c)))
             (theory:guided-replay $name $target $text $steps (- $budget $w)))
            (($_ (explored (states $s) (work $w) (finished $done) (cycle $c)))
             (theory:remaining $name $target $text (- $budget $w)))
            ($bad (Outside response))))))
      ($bad $bad))))

(= (theory:remaining $name $target $text $left)
   (if (<= $left 0) (Pending search)
     (theory:query-text-at $name (theory:program $target record) $text True $left)))

(= (theory:guided-replay $name $target $text $steps $left)
   (if (<= $left 0) (Pending search)
     (let* (($profile (format-args "budget={},first=answer,replay=steps" ($left)))
            ($image (str:concat (theory:program $target record) $text)))
       (case (theory:command-text $image $steps)
         (((Command $program)
           (case (transform:outcomes $program $profile)
             ((($_ (selected $answer) (checked steps) $_report)
               (if (== (car-atom $answer) answer) (Replies (cons-atom (cdr-atom $answer) ()))
                   (Outside response)))
              ($other
               (case (theory:last $other)
                 (((explored (states $s) (work $w) (finished $done) (cycle $c))
                   (theory:remaining $name $target $text (- $left $w)))
                  ($bad (Outside response))))))))
          ($bad $bad))))))

; A recording with instances returns proof, top rule with the entire
; source substitution, then the ordinary outputs. Keep one proof per
; instance. A second derivation of the same premise is immaterial here,
; while a different intermediate value of a transitive rule is visible.
; Constructor names are strings, lexical binders and locals are symbols.
(= (theory:instance-key $scope $value)
   (if (== (get-metatype $value) Expression)
      (case $value
        ((($op $body)
          (if (theory:binder-key $op)
              (let* (($label (str:symbol->string $op))
                     ($next (union-atom $scope (cons-atom (At $label Data) ()))))
                (Binder (theory:instance-key $next $body)))
              (map-atom $value $x (theory:instance-key $scope $x))))
         ($other (map-atom $value $x (theory:instance-key $scope $x)))))
      (case (theory:local $scope Data $value)
        ((Invalid $value) ($index (Local $index))))))

(= (theory:instance-row $row)
   (cons-atom (car-atom $row) (cdr-atom (cdr-atom $row))))

(= (theory:instances $rows)
   (let (Collected $seen $answers)
      (foldl-atom $rows (Collected () ()) $state $row
        (let* (((Collected $prior $out) $state)
               ($key (theory:instance-key () (cdr-atom $row))))
          (if (theory:member $key $prior) $state
            (Collected (cons-atom $key $prior)
               (union-atom $out (cons-atom (theory:instance-row $row) ()))))))
      $answers))

(= (theory:instance-query $name $program $call $slots $select $budget)
   (case (theory:query-program $name $program $call $slots $select $budget)
     (((Replies $rows)
       (Replies (if $select (map-atom $rows $row (theory:instance-row $row))
                   (theory:instances $rows))))
      ($bad $bad))))

(= (theory:take-prefix $xs $n)
   (map-atom (range-atom 0 $n) $i (index-atom $xs $i)))
(= (theory:propose-input $name $target $row $goal $select $action $budget)
   (let* (($types (cdr-atom (index-atom $row 4)))
          ($source (cdr-atom $goal))
          ($known (theory:take-prefix $types (size-atom $source)))
          ($width (size-atom (index-atom $row 3)))
          ($slots (tel:fresh (if $select $width (+ 1 $width))))
          ($call (union-atom $goal $slots)))
     (case (theory:fields $name () $known $source)
       ((Invalid (NotDerived $name))
        ((Fields $given)
         (case (if $select
           (theory:guide $name $target $call $slots $budget)
           (theory:instance-query $name (theory:program $target instances) $call $slots False $budget))
           (((Replies $rows)
             (let* (($op (car-atom $goal))
                    ($how (if (== $action SelectShared) Shared Plain))
                    ($receipts (map-atom $rows $r
                      (let ($term $outputs) (decons-atom $r)
                        (case (theory:fields $name () $types (union-atom $source $outputs))
                          (((Fields $values)
                            (theory:store-proof $how (quote (ByProof $target ($op $term) $values))))
                           (Invalid Invalid)))))))
               (if (theory:member Invalid $receipts) (Pending output)
                 (if (theory:member (Pending output) $receipts) (Pending output)
                    (Candidates $receipts)))))
            ($bad $bad))))))))
; For a query asking for the conclusions, enumerate the actual public
; relation before recording a witness. This shares states reached by
; different proofs of the same premise. A conclusion is offered only
; after recording at that endpoint and replaying its witness.
(= (theory:proposals $name $target $row $inputs $goal $budget)
   (let* (($types (cdr-atom (index-atom $row 4)))
          ($source (cdr-atom $goal))
          ($known (theory:take-prefix $types (size-atom $source)))
          ($slots (tel:fresh (- (size-atom (index-atom $row 3)) 1)))
          ($call (union-atom $goal $slots)))
     (case (theory:fields $name () $known $source)
       ((Invalid (NotDerived $name))
        ((Fields $given)
         (case (theory:query-program $name (theory:program $name plain) $call $slots False $budget)
           (((Replies $rows)
             (let* (($outputs (reflect $rows)) ($full (union-atom $goal $outputs)))
               (case (theory:record $name $target $row $full $budget)
                 (((ByProof $page $term $fields)
                    (theory:checked-output $name $inputs (quote (ByProof $page $term $fields)) $budget))
                  ($other $other)))))
            ($bad $bad))))))))
(= (theory:source-request $name $claim $row $goal $action $select $budget)
   (case (theory:proof-layout $name)
     (((ProofLayout $target $layout)
       (case $action
         ((Propose (theory:proposals $name $target $row $claim $goal $budget))
          ((Replay $article) (theory:replay-at-source $name $target $claim $goal $article $budget Check))
          ((Instances $article) (theory:replay-at-source $name $target $claim $goal $article $budget Explain))
          ($other (if (or $select (== $action Infer))
                    (theory:propose-input $name $target $row $goal $select $action $budget)
                    (theory:issue $name $target $row $claim $goal $action $budget))))))
      ($other (Outside proof-layout)))))
