; Structural induction from the operator declarations of an installed
; theory. No inference from the guest is an assumption of this program.
!(import! &self theory)
!(import! &self article)
!(import! &self relay (reverse))
!(import-as! &self family-equations ind)
!(import! &self family-equations (tel:fresh))

(= (syntax:member $x $xs)
   (foldl-atom $xs False $hit $y (or $hit (== $x $y))))

(= (syntax:spine $ty)
   (case $ty
     (((Arrow $a $b)
       (let (Body $args $sort) (syntax:spine $b) (Body (cons-atom $a $args) $sort)))
      ($atom (Body () $atom)))))

(= (syntax:field $cuts $row)
   (let* (($head (index-atom $row 1)) ($position (index-atom $row 2))
          ($ty (index-atom $row 3)) ((Body $locals $sort) (syntax:spine $ty))
          ($base (if (== $cuts ()) Inherit
                     (if (syntax:member (quote ($head $position)) $cuts) Reset Inherit))))
     (Port $position $base $locals $sort $ty)))

(= (syntax:position $names $x)
   (foldl-atom (range-atom 0 (size-atom $names)) -1 $p $i
     (if (== (index-atom $names $i) $x) $i $p)))

; A function-valued parameter can carry a proof under local binders
; without declaring a reduction context. If a body is declared, its
; domain must still agree with the first arrow.
(= (syntax:valid-type $sorts $ty)
   (let (Body $locals $sort) (syntax:spine $ty)
     (foldl-atom $locals (syntax:member $sort $sorts) $ok $s
        (and $ok (syntax:member $s $sorts)))))

(= (syntax:valid-field $row)
   (case $row
     (((congruence $op $i $ty) True)
      ((congruence $op $i (Arrow $a $b) (body $a)) True)
      ($other False))))

(= (syntax:valid $sorts $ops)
   (let $names (map-atom $ops (result-sort $op $s) $op)
     (and (== (size-atom $names) (size-atom (unique-atom $names)))
       (and (not (== $sorts ())) (not (syntax:member "FieldStage" $sorts))))))

; Sort fields ahead of their declaration, preserving source order within
; each group. Sorting by the supplied ordinal would hide swapped fields.
(= (syntax:tagged $rows $kind)
   (map-atom (range-atom 0 (size-atom $rows)) $i
     (let* (($row (index-atom $rows $i)) ($key (index-atom $row 1)))
       (quote ($key $kind $i)))))

(= (syntax:collect $values $state ($key $kind $i))
   (case $state
     (((Fields $last $args $groups)
       (if (or (== $args ()) (== $key $last))
         (if (== $kind 0)
           (let $row (index-atom $values $i)
             (if (and (== (index-atom $row 2) (size-atom $args)) (syntax:valid-field $row))
                (Fields $key (union-atom $args (quote ($row))) $groups) Invalid))
           (Fields () () (cons-atom (quote ($i $args)) $groups)))
         Invalid))
      ($bad Invalid))))

(= (syntax:groups $ops $args)
   (let $items (union-atom (syntax:tagged $ops 1) (syntax:tagged $args 0))
     (foldl-atom (ind:sort $items) (Fields () () ()) $st $row
       (syntax:collect $args $st $row))))

; Carry only keys and positions into the sort. Term size plays no
; part in constructor order. Restore that order by declaration rank.
(= (syntax:ordered $ops $groups $resets)
   (let $order (map-atom (range-atom 0 (size-atom $groups)) $j
                   (let ($i $rows) (index-atom $groups $j) (quote ($i $j))))
     (map-atom (ind:sort $order) ($i $j)
        (let* (((result-sort $op $type) (index-atom $ops $i))
               ($rows (index-atom (index-atom $groups $j) 1)))
          (Constructor $op $type (map-atom $rows $r (syntax:field $resets $r)))))))

; A supplied vocabulary is data, never an executable rule block.
; Accept just result and field declarations. All names will be printed
; by the quoted atom writer; the generated rule names are internal.
(= (syntax:text? $x)
   (if (== (get-metatype $x) Grounded)
     (and (== (get-type $x) (Typed String)) (not (== $x ""))) False))

(= (syntax:row? $row)
   (case $row
     (((result-sort $op $s) (and (syntax:text? $op) (syntax:text? $s)))
      ((congruence $op $i $ty) (and (syntax:text? $op) (theory:budget $i)))
      ((congruence $op $i $ty (body $s)) (and (syntax:text? $op) (theory:budget $i)))
      ($bad False))))

(= (syntax:identity $name)
   (case $name
     (((Vocabulary $rows) (FieldsOf (sha256 (source:write atoms (Source (Record $name))))))
      ($installed $installed))))

(= (syntax:source $name)
   (if (theory:installed $name)
     (Fields (theory:forms $name))
     (case $name
       (((Vocabulary $rows)
         (if (and (theory:closed $rows) (== (get-metatype $rows) Expression))
           (if (foldl-atom $rows True $ok $row (and $ok (syntax:row? $row)))
             (Fields (union-atom (quote ((step one) (native-binder lam)))
                       (union-atom $rows (quote ((object-signature))))))
             (Outside declarations))
           (Outside declarations)))
        ($bad (Outside theory))))))

; A port is selected by its constructor and ordinal, never by its sort
; alone. Every reset must name a real field exactly once.
(= (syntax:describe $name $resets)
   (if (not (and (theory:closed $resets) (== (get-metatype $resets) Expression)))
     (Outside resets)
     (case (syntax:source $name)
       (((Fields $forms) (syntax:layers (syntax:identity $name) $resets $forms))
        ($bad $bad)))))

(= (syntax:layers $name $resets $forms)
   (let* (($ops (filter-atom $forms $r (== (car-atom $r) result-sort)))
          ($args (filter-atom $forms $r (== (car-atom $r) congruence)))
          ($keys (if (== $resets ()) () (map-atom $args $r
             (let* (($op (index-atom $r 1)) ($i (index-atom $r 2))) (quote ($op $i))))))
          ($lexical (map-atom (theory:tokens $forms) (Token $sort $dfa) $sort))
          ($results (union-atom (map-atom $ops (result-sort $op $s) $s) $lexical))
          ($sorts (unique-atom (foldl-atom $args $results $seen $row
             (let (Body $locals $sort) (syntax:spine (index-atom $row 3))
               (union-atom $seen (cons-atom $sort $locals))))))
          ($known (theory:known-keys $keys $resets)))
     (if (not $known)
         (Outside resets)
       (if (and (foldl-atom $sorts True $ok $s (and $ok (syntax:text? $s)))
                (syntax:valid $sorts $ops))
         (case (syntax:groups $ops $args)
           (((Fields () () $groups)
             (let* (($header (filter-atom $forms $r
                       (syntax:member (car-atom $r)
                         (quote (step native-binder result-sort congruence object-signature)))))
                    ($layers (syntax:ordered $ops $groups $resets)))
               (Signature $name $sorts $layers $header)))
            ($bad (Outside signature))))
         (Outside signature)))))

; Only generated names are formatted into rules. Object sorts and
; constructor labels pass through the same writer as the header.
(= (syntax:render $atom) (source:write metta (Source (Record $atom))))
(= (syntax:lines $xs) (foldl-atom $xs "" $prior $x (str:concat $prior $x)))

; Formation checks each field at its declared type. Passing the empty
; context at a reset hides inherited assumptions. Any lambda binders
; belonging to the field are then opened by the shared formation rules.
(= (syntax:input (Port $i $base $locals $sort $ty))
   (format-args " (@apply $field{} e)" ($i)))

(= (syntax:visit-port (Port $i $base $locals $sort $ty) $next)
   (let $context (if (== $base Reset) "(e. empty)" "$context")
     (format-args "(@ (well {} (e. {}) $field{} {}))"
       ($context (syntax:render $ty) $i $next))))

(= (syntax:rule $j (Constructor $op $sort $fields))
   (let* (($args (str:join "" (map-atom $fields $f (syntax:input $f))))
          ($ask (foldl-atom (reverse $fields) "$next" $more $port (syntax:visit-port $port $more))))
     (format-args "(transform Node.{} (take (inspect $context (e. {}) (e. ({}{})) $next)) (make (* {})))\n"
       ($j (syntax:render $sort) (syntax:render $op) $args $ask))))

(= (syntax:compile (Signature $name $sorts $ctors $header))
   (let* (($ids (range-atom 0 (size-atom $ctors)))
          ($rules (map-atom $ids $i (syntax:rule $i (index-atom $ctors $i))))
          ($program (str:concat "(step one)\n(native-binder lam)\n"
                      (str:concat (syntax:formation) (str:join "" $rules)))))
     (Scheme $name $sorts $ctors $program)))

(= (syntax:scheme $name $resets)
   (case (syntax:describe $name $resets)
     (((Signature $n $ss $cs $hs) (syntax:compile (quote (Signature $n $ss $cs $hs))))
      ($bad $bad))))

; Reconstruct the question and its rulebook locally. Neither a scheme
; supplied as data nor an asserted verdict is authority to fold a term.
(= (syntax:prove $name $resets $sort $t $budget)
   (syntax:request $name $resets $sort $t $budget Prove))
(= (syntax:replay $name $resets $sort $t $article $budget)
   (syntax:request $name $resets $sort $t $budget (quote (Replay $article))))
(= (syntax:fold $name $resets $sort $t $method $budget)
   (syntax:request $name $resets $sort $t $budget (Fold $method)))

(= (syntax:entry $name $resets $sort)
   (if (not (theory:closed (quote ($name $resets $sort)))) (Outside open)
     (syntax:choose (syntax:scheme $name $resets) $sort)))

(= (syntax:choose $scheme $sort)
     (case $scheme
       (((Scheme $n $sorts $labels $program)
         (let $i (syntax:position $sorts $sort)
           (if (< $i 0) (Outside sort)
             (quote (Entry $n $sort $labels $program)))))
        ($bad $bad))))

; A single prepared scheme can check all the input and output sorts of
; a service. Each term still needs a derivation and conclusion replay.
(= (syntax:checker $name $resets)
   (let $scheme (syntax:scheme $name $resets)
     (case $scheme
       (((Scheme $n $sorts $labels $program)
          (Ready (fn request (syntax:verify $scheme request))))
        ($bad $bad)))))

(= (syntax:checked-words $scheme $owner $tokens $sort $term $budget)
   (case (syntax:boundary $scheme $sort)
     (((Entry $n $type $labels $program)
       (let $text (str:concat $program (theory:word-rules $tokens $term))
         (case (syntax:answer-at $owner $n $labels $text (quote ($type $term)) $budget Prove)
           (((Admitted $proof) Ok)
            ((NotDerived $who) (Rejected scope))
            ($other $other)))))
      ($other $other))))

; Validate the finite scanner before opening the service. In each row
; transitions are disjoint ordered ranges over Unicode scalar values.
(= (syntax:below $x $size)
   (if (theory:budget $x) (< $x $size) False))
(= (syntax:scanner-row $size $row)
   (if (not (== (get-metatype $row) Expression)) False
     (if (== $row ()) False
       (if (not (syntax:below (car-atom $row) 2)) False
         (>= (foldl-atom (cdr-atom $row) 0 $lower $edge
               (case $edge
                 ((($lo $hi $next)
                   (if (and (>= $lower 0) (and (syntax:below $next $size)
                            (and (syntax:below $lo 1114112) (syntax:below $hi 1114112))))
                       (if (and (>= $lo $lower) (<= $lo $hi)) (+ $hi 1) -1) -1))
                  ($bad -1)))) 0)))))
(= (syntax:scanner $table)
   (if (not (== (get-metatype $table) Expression)) False
     (if (< (size-atom $table) 3) False
       (let* (($rows (cdr-atom (cdr-atom $table))) ($n (size-atom $rows)))
         (and (== (car-atom $table) dfa)
           (and (syntax:below (index-atom $table 1) $n)
                (foldl-atom $rows True $ok $row (if $ok (syntax:scanner-row $n $row) False))))))))
(= (syntax:scanners $tokens)
   (if (not (== (get-metatype $tokens) Expression)) False
     (let $keys (map-atom $tokens $item
                   (case $item
                     (((Token $sort $table)
                       (if (and (syntax:text? $sort) (syntax:scanner $table)) $sort Invalid))
                      ($bad Invalid))))
       (and (not (syntax:member Invalid $keys)) (== (size-atom $keys) (size-atom (unique-atom $keys)))))))

(= (syntax:describe (Vocabulary $rows) $resets $tokens)
   (if (not (and (theory:closed (quote ($rows $tokens $resets))) (== (get-metatype $resets) Expression)))
       (Outside declarations)
       (case (syntax:source (Vocabulary $rows))
         (((Fields $source)
           (if (syntax:scanners $tokens)
               (let* (($forms (cons-atom (cons-atom object-signature $tokens) $rows))
                      ($key (syntax:identity (Vocabulary $forms))))
                 (syntax:layers $key $resets $forms))
               (Outside declarations)))
          ($bad $bad)))))

(= (syntax:checker $name $resets $tokens)
   (let $prepared (syntax:describe $name $resets $tokens)
     (case $prepared
       (((Signature $n $sorts $ops $header)
         (let* (($scheme (syntax:compile $prepared))
                ($owner (theory:catalogue $header)))
           (Ready (fn request
             (case request
               ((($kind $sort $t $budget)
                 (case (theory:preflight $t $budget)
                   ((Ok (case $kind
                          ((For (syntax:checked-words $scheme $owner $tokens $sort (theory:lower $t) $budget))
                           (Image (syntax:checked-words $scheme $owner $tokens $sort $t $budget))
                           ($bad (Outside request)))))
                    ($bad $bad))))
                ($other (Outside request))))))))
        ($bad $bad)))))

(= (syntax:verify $scheme $request)
   (case $request
     (((For $sort $t $budget) (syntax:verify-term $scheme $sort $t $budget Written))
      ((Image $sort $t $budget) (syntax:verify-term $scheme $sort $t $budget Native))
      ($bad (Outside request)))))

; Check the supplied fields against the receiving signature. A previous
; check may already have covered the inputs of a synthesized answer.
(= (syntax:ports $verify $kind $head $sorts $args $start $budget)
   (foldl-atom (range-atom $start (size-atom $args)) Ok $status $i
     (if (== $status Ok)
       (let* (($sort (index-atom $sorts $i)) ($t (index-atom $args $i)))
         (case ($verify (quote ($kind $sort $t $budget)))
           (((Rejected scope) (Rejected (Scope $head $i $sort)))
            ((Pending $why) (Pending (Scope $head $i $sort $why)))
            ($other $other))))
       $status)))

; A goal asks whether a closed judgment follows. Its public head, arity
; and operand sorts all come from the original page. Internal judgments
; of a compiled presentation are never additional entry points.
(= (syntax:goals $name)
   (if (not (theory:closed $name)) (Outside open)
     (if (not (theory:installed $name)) (Outside theory)
       (case (syntax:checker $name ())
         (((Ready $verify)
           (let $modes (theory:records (theory:modes $name))
             (Ready (fn request (syntax:goal $name $modes $verify request)))))
          ($bad $bad))))))

(= (syntax:goal $name $modes $verify $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       (((For $claim $budget) (syntax:prepare $name $modes $verify $claim $budget False))
        ((Infer $inputs $budget) (syntax:prepare $name $modes $verify $inputs $budget True))
        ($bad (Outside request))))))

(= (syntax:prepare $name $modes $verify $claim $budget $infer)
   (case (theory:preflight $claim $budget)
     ((Ok
       (case (theory:question-mode $modes $claim $infer)
         ((False (Outside judgment))
          ($row
           (let* (($call (theory:question-for $name $claim $row))
                  ($sorts (cdr-atom (index-atom $row 4)))
                  (($head $args) (decons-atom $call)))
             (case (syntax:ports $verify Image $head $sorts $args 0 $budget)
               ((Ok (syntax:emit $name $call $infer (- (size-atom $sorts) (size-atom $args))))
                ($bad $bad))))))))
      ($bad $bad))))

; Only the receiver's declared output positions get logical variables.
; A returned tuple is a candidate for the original closed question.
(= (syntax:emit $name $call $infer $n)
   (if $infer
     (let* (($slots (tel:fresh $n))
            ($all (union-atom $call $slots))
            ($reply (cons-atom answer $slots))
            ($record (quote (Source (Record (goal $all (@ $reply))))))
            ($text (source:write metta $record)))
       (if (=alpha (source:read metta $text) $record) (Goal $name $text) (Outside command)))
     (case (theory:command-text "" (quote (goal $call (@ (accepted)))))
       (((Command $text) (Goal $name $text))
        ($bad $bad)))))

; A function-valued judgment port is itself a field. Open its
; telescope at a fresh stage and check the body under its own locals.
; Only the receiver's checker uses this rule, not the fold labels.
(= (syntax:boundary (Scheme $n $sorts $labels $program) $ty)
   (case $ty
     (((Arrow $a $b)
       (if (syntax:valid-type $sorts $ty)
         (quote (Entry $n $ty $labels $program))
         (Outside sort)))
      ($plain (syntax:choose (Scheme $n $sorts $labels $program) $ty)))))

; A checked Transform reading is already in the generated grammar.
; Do not reinterpret its constructor labels as source notation.
(= (syntax:verify-term $scheme $sort $t $budget $notation)
   (case (theory:preflight $t $budget)
     ((Ok
       (let $code (if (== $notation Native) $t (theory:lower $t))
         (case (syntax:use-image (syntax:boundary $scheme $sort) $code $budget Prove)
           (((Admitted $proof) Ok)
            ((NotDerived $who) (Rejected scope))
            ($other $other)))))
      ($bad $bad))))

(= (syntax:use $entry $t $budget $action)
   (syntax:use-image $entry (theory:lower $t) $budget $action))

(= (syntax:use-image $entry $code $budget $action)
   (case $entry
     (((Entry $n $head $labels $program)
       (syntax:answer $n $labels $program (quote ($head $code)) $budget $action))
      ($bad $bad))))

(= (syntax:request $name $resets $sort $t $budget $action)
   (case (theory:preflight $t $budget)
     ((Ok (syntax:use (syntax:entry $name $resets $sort) $t $budget $action))
      ($bad $bad))))

; Capture the generated rules, never a successful derivation. Every
; request still has its own scope check, level bound and replay.
(= (syntax:folder $name $resets $sort $method)
   (let $entry (syntax:entry $name $resets $sort)
     (case $entry
       (((Entry $n $head $labels $program)
         (Ready (fn request (syntax:invoke $entry $method request))))
        ($bad $bad)))))

(= (syntax:invoke $entry $method $request)
   (case $request
     (((For $t $budget)
        (case (theory:preflight $t $budget)
          ((Ok (syntax:use $entry $t $budget (Fold $method)))
           ($bad $bad))))
      ($bad (Outside request)))))

; Pin the normalized subject and type. The receiver reconstructs the
; checking program from the chosen vocabulary. The receipt controls
; only which enabled matches to follow.
(= (syntax:answer $n $labels $program $input $budget $action)
   (syntax:answer-at (ConstructorTable $labels) $n $labels $program $input $budget $action))
(= (syntax:answer-at $owner $n $labels $program ($type $term) $budget $action)
   (case (theory:field-at $owner () $type $term)
     ((Invalid (NotDerived $n))
      ($subject
        (let $request (quote (well (e. empty) (e. $type) (e. $term) (@ (answer formed))))
          (case (theory:command-text $program $request)
            (((Command $image)
              (case $action
                (((Replay $proof)
                  (if (theory:closed $proof)
                    (case $proof
                      (((Traversal $s $x $steps)
                        (if (and (== $s $type) (== $x $subject))
                           (syntax:replay-steps $n $image $steps $budget) (Rejected article)))
                       ($bad (Outside article))))
                    (Outside open)))
                 ($operation
                  (case (theory:path-select $image "first" $budget)
                    (((Selected formed $steps $work)
                      (case (syntax:replay-steps $n $image $steps $budget)
                        (((Checked $who)
                          (case $operation
                            ((Prove (quote (Admitted (Traversal $type $subject $steps))))
                             (Watch (syntax:watch-result $labels (syntax:reduce $labels $steps syntax:needs)))
                             ((Fold $method) (Folded (syntax:reduce $labels $steps $method)))
                             ($bad (Outside operation)))))
                         ($bad $bad))))
                     ((Exhausted $w) (NotDerived $n))
                     ((Interrupted $w) (Pending search))
                     ($bad $bad)))))))
             ($bad $bad))))))))

(= (syntax:replay-steps $n $image $steps $budget)
   (case (theory:path-check $image $steps $budget)
     (((Replayed formed) (Checked $n))
      ((Pending $why) (Pending $why))
      ($bad (Rejected article)))))

; Read only successfully replayed events. An actual lookup ending
; at here records the variable it used through its there transitions.
; Other events open fields or return a completed visit.
(= (syntax:events $steps)
   (let (Stream $n $items)
     (foldl-atom (reverse (cdr-atom $steps)) (Stream 0 ()) $state ($choice $label)
       (let (Stream $skip $tail) $state
         (case $label
           (("formation.here" (Stream 0 $tail))
            ("formation.there" (Stream (+ 1 $skip) $tail))
            ("formation.variable" (Stream 0 (cons-atom (ReadVariable $skip) $tail)))
            ($other (case (str:split "." $label)
              ((("Node" $j) (Stream 0 (cons-atom (ReadNode (str:string->number $j)) $tail)))
               ($silent $state))))))))
     $items))

; These names belong only to the client of the fold. Object occurrences
; have already been checked in their native lexical environment.
(= (syntax:address $i) (str:string->symbol (format-args "@{}" ($i))))
(= (syntax:locals $ports $stage $env $fresh)
   (foldl-atom $ports (Scopes $fresh () ()) $prev (Port $i $base $locals $sort $ty)
     (let* (((Scopes $next $names $more) $prev)
            ($reset (== $base Reset))
            ($at (if $reset (syntax:address $next) $stage))
            ($start (if $reset (+ $next 1) $next))
            ($ids (range-atom 0 (size-atom $locals)))
            ($new (map-atom $ids $j (syntax:address (+ $start $j))))
            ($ctx (foldl-atom $ids (if $reset () $env) $older $j
               (cons-atom (Local (index-atom $locals $j) (index-atom $new $j)) $older))))
       (Scopes (+ $start (size-atom $locals)) (union-atom $names $new)
               (cons-atom (In $at $ctx) $more)))))

(= (syntax:reduce $labels $steps $method)
   (let (Visit () $n $value)
        (syntax:walk $labels $method (syntax:events $steps) (syntax:address 0) () 1)
      $value))

(= (syntax:walk $labels $method $events $stage $env $next)
   (let ($first $tail) (decons-atom $events)
     (case $first
       (((ReadVariable $index)
         (let (Local $sort $name) (index-atom $env $index)
           (Visit $tail $next ($method (Variable $sort $stage $name) ()))))
        ((ReadNode $index)
         (let* (((Constructor $name $s $ports) (index-atom $labels $index))
                ((Scopes $after $names $scopes) (syntax:locals $ports $stage $env $next))
                ((Visits $left $unused $kids)
                  (foldl-atom (reverse $scopes) (Visits $tail $after ()) $prev (In $at $scope)
                    (let* (((Visits $remaining $fresh $done) $prev)
                           ((Visit $rest $next-free $answer)
                              (syntax:walk $labels $method $remaining $at $scope $fresh)))
                      (Visits $rest $next-free (cons-atom $answer $done))))))
           (Visit $left $unused ($method (Constructor $name $s $ports $names) (reverse $kids)))))))))

; One unrestricted derivation records every position at which the
; child uses an inherited variable. A watch answers only scope changes
; at a fixed signature. It never grants permission to reuse an article.
(= (syntax:watch $name $sort $t $budget)
   (syntax:request $name () $sort $t $budget Watch))

(= (syntax:needs (Variable $s $stage $x) ()) (Needs ($x) ()))
(= (syntax:needs (Constructor $op $s $ports $names) $kids)
   (let (At $end $all $keys)
     (foldl-atom $ports (At 0 () ()) $prev (Port $i $base $locals $type $field)
       (let* (((At $first $reads $blocked) $prev)
              ((Needs $xs $below) (index-atom $kids $i))
              ($last (+ $first (size-atom $locals)))
              ($own (map-atom (range-atom $first $last) $j (index-atom $names $j)))
              ($outer (filter-atom $xs $x (not (syntax:member $x $own))))
              ($more (if (== $outer ()) $below (cons-atom (quote ($op $i)) $below))))
         (At $last (unique-atom (union-atom $reads $outer))
                   (unique-atom (union-atom $blocked $more)))))
     (Needs $all $keys)))

(= (syntax:keys $labels)
   (foldl-atom $labels () $keys $label
     (case $label
       (((Constructor $op $s $ports)
         (union-atom $keys (map-atom $ports (Port $i $base $locals $type $field)
                               (quote ($op $i)))))
        ($other $keys)))))

(= (syntax:watch-result $labels (Needs $free $deps))
   (if (not (== $free ())) (Outside locals)
     (let $keys (syntax:keys $labels)
       (Watching $deps (fn resets (syntax:reconsider $keys $deps resets))))))

(= (syntax:valid-resets $keys $resets)
   (if (and (theory:closed $resets) (== (get-metatype $resets) Expression))
       (theory:known-keys $keys $resets) False))

(= (syntax:reconsider $keys $deps $resets)
   (if (not (syntax:valid-resets $keys $resets))
     (Outside resets)
     (let $blocked (filter-atom $resets $key (syntax:member $key $deps))
       (if (== $blocked ()) InScope (Captures $blocked)))))

; A finite table of sufficient witnesses for closed bodies. Each entry
; may use only earlier entries. Arrows introduce unused binders. A sort
; absent from this table may still admit a term using local variables.
(= (syntax:sorts $seeds)
   (map-atom $seeds (Seed $sort $op $inputs) $sort))

(= (syntax:seed $seeds (Constructor $op $sort $ports))
   (let $have (syntax:sorts $seeds)
     (if (syntax:member $sort $have) $seeds
       (let $inputs (map-atom $ports $p (index-atom $p 4))
         (if (foldl-atom $inputs True $ok $s (and $ok (syntax:member $s $have)))
           (cons-atom (Seed $sort $op $inputs) $seeds) $seeds)))))

(= (syntax:basis $sorts $ctors $seeds)
   (if (== (size-atom $seeds) (size-atom $sorts)) (reverse $seeds)
     (let $next (foldl-atom $ctors $seeds $prior $c (syntax:seed $prior $c))
       (if (== $next $seeds) (reverse $seeds)
         (syntax:basis $sorts $ctors $next)))))

; For existence alone the local context is a set of sorts. Keep it
; in declaration order even when binders are repeated or shadowed.
(= (syntax:question $sorts $env (Port $i $base $locals $s $ty))
   (let $all (if (== $base Reset) $locals (union-atom $locals $env))
     (Body $s (filter-atom $sorts $k (syntax:member $k $all)))))

(= (syntax:requirements $sorts (Constructor $op $s $ports))
   (let $hidden (filter-atom $ports $p (== (index-atom $p 2) Reset))
     (NeedsBodies $op (map-atom $hidden $p (syntax:question $sorts () $p)))))

(= (syntax:ways $sorts $ctors $ground (Body $s $env))
   (if (syntax:member $s $env) (quote ((Way Local ())))
     (if (syntax:member $s $ground) (quote ((Way Ground ())))
       (let $choices (filter-atom $ctors $c (== (index-atom $c 2) $s))
         (map-atom $choices (Constructor $op $result $ports)
            (Way $op (map-atom $ports $p (syntax:question $sorts $env $p))))))))

; Expand just the questions reachable from the selected reset fields.
; Each question is expanded once, including a cycle without a base case.
(= (syntax:questions $sorts $ctors $ground $front $seen $rows)
   (if (== $front ()) $rows
     (let* (($next (map-atom $front $q (Alternatives $q (syntax:ways $sorts $ctors $ground $q))))
            ($known (union-atom $seen $front))
            ($children (foldl-atom $next () $all (Alternatives $q $ways)
                (foldl-atom $ways $all $prev (Way $how $needs) (union-atom $prev $needs))))
            ($new (filter-atom (unique-atom $children) $q (not (syntax:member $q $known)))))
       (syntax:questions $sorts $ctors $ground $new $known (union-atom $next $rows)))))

; A positive entry can cite only earlier entries. At quiescence
; every alternative for every remaining question lacks a premise.
(= (syntax:possible $have $questions)
   (foldl-atom $questions True $ok $q (and $ok (syntax:member $q $have))))

(= (syntax:settle $rows $have $made)
   (let (Round $ready $proofs $left)
     (foldl-atom $rows (Round $have $made ()) $state $row
       (let* (((Round $prev $steps $later) $state)
              ((Alternatives $q $ways) $row)
              ($found (foldl-atom $ways None $choice (Way $how $needs)
                         (if (== $choice None)
                           (if (syntax:possible $prev $needs) (Built $q $how $needs) None)
                           $choice))))
         (if (== $found None) (Round $prev $steps (cons-atom $row $later))
           (Round (cons-atom $q $prev) (cons-atom $found $steps) $later))))
     (if (== $have $ready)
       (Settled (reverse $proofs) (map-atom $left $row (index-atom $row 1)))
       (syntax:settle (reverse $left) $ready $proofs))))

(= (syntax:resolve $sorts $ctors $basis $requirements)
   (let* (($roots (unique-atom (foldl-atom $requirements () $all (NeedsBodies $op $qs)
                     (union-atom $all $qs))))
          ($rows (syntax:questions $sorts $ctors (syntax:sorts $basis) $roots () ()))
          ((Settled $made $blocked) (syntax:settle $rows () ())))
     (Bodies $basis $made $blocked)))

(= (syntax:bodies $name $resets)
   (case (syntax:describe $name $resets)
     (((Signature $n $sorts $ctors $header)
       (syntax:resolve $sorts $ctors (syntax:basis $sorts $ctors ())
          (map-atom $ctors $c (syntax:requirements $sorts $c))))
      ($bad $bad))))

(= (syntax:covered $have (Constructor $op $sort $ports))
   (foldl-atom $ports True $ok (Port $i $base $locals $s $ty)
     (and $ok (or (== $base Inherit) (syntax:member $s $have)))))

(= (syntax:decide $sorts $ctors $basis $added)
   (let* (($heads (map-atom $added $key (car-atom $key)))
          ($affected (filter-atom $ctors $c (syntax:member (index-atom $c 1) $heads)))
          ($have (syntax:sorts $basis)))
     (if (foldl-atom $affected True $ok $c (and $ok (syntax:covered $have $c)))
       (LosesScopes $added $basis)
       (let* (($goals (map-atom $affected $c (syntax:requirements $sorts $c)))
              ($result (syntax:resolve $sorts $ctors $basis $goals))
              ((Bodies $seeds $made $blocked) $result)
              ($solved (map-atom $made $row (index-atom $row 1)))
              ($live (map-atom (filter-atom $goals $g (syntax:possible $solved (index-atom $g 2)))
                         $g (index-atom $g 1)))
              ($lost (filter-atom $added $key (syntax:member (car-atom $key) $live))))
         (if (== $lost ()) PreservesScopes (LosesScopes $lost $result))))))

; A single newly reset port on a usable constructor suffices. Other
; ports which already reset must have bodies; inherited ports can all
; refer to distinct outer variables of the corresponding sorts.
(= (syntax:revision $name $old $new)
   (case (syntax:describe $name $old)
     (((Signature $n $sorts $ctors $header)
       ; Only the reset set changes. Its keys refer to the same signature.
       (if (not (syntax:valid-resets (syntax:keys $ctors) $new)) (Outside resets)
         (let $added (filter-atom $new $key (not (syntax:member $key $old)))
           (if (== $added ()) PreservesScopes
             (syntax:decide $sorts $ctors (syntax:basis $sorts $ctors ()) $added)))))
      ($bad $bad))))
