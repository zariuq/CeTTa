; Receiver-owned views of a compiled page. An article carries a witness
; and the values of the public fields. The receiver supplies both the
; interpreting program and its declarations, including binder domains.

!(import! &self family-equations (tel:fresh))
(= (theory:shape-at $owner $key)
   (case $owner
     (((ConstructorTable $items)
       (let $group (filter-atom $items $c (== (index-atom $c 1) $key))
         (case $group
           ((((Constructor $op $type $ports))
              (Shape $type (map-atom $ports $p (index-atom $p 5))))
            ($bad Unknown)))))
      ((LocalSignature $constructors $fields $sites $tokens)
       (let $group (filter-atom $constructors $r (== (index-atom $r 1) $key))
         (case $group
           ((((result-sort $op $type))
             (let* (($rows (filter-atom $fields $r (== (index-atom $r 1) $key)))
                    ($slots (map-atom $rows $r (index-atom $r 3))))
               (quote (Shape $type $slots))))
            ($bad Unknown)))))
      ($page (theory:shape $page $key)))))

; The scanner belongs to the receiver. Read Unicode scalar values in
; order. Failure of any edge is permanent, and only the state reached
; at the end of the operand can accept.
(= (theory:word $automaton $text)
   (let* (($start (index-atom $automaton 1))
          ($end (foldl-atom (str:codepoint-values $text) $start $q $cp
                  (if (< $q 0) -1
                    (let $row (index-atom $automaton (+ $q 2))
                      (foldl-atom (cdr-atom $row) -1 $target ($lo $hi $next)
                        (if (and (>= $cp $lo) (<= $cp $hi)) $next $target)))))))
     (if (< $end 0) False (== (car-atom (index-atom $automaton (+ $end 2))) 1))))

; The receiver checks the whole word again when rebuilding a scoped
; observation. Only ground words receive leaf rules. Variables still
; have to be found by the ordinary lexical lookup after each reset.
(= (theory:word-candidates $value $found)
   (case (get-metatype $value)
     ((Expression (foldl-atom $value $found $seen $x (theory:word-candidates $x $seen)))
      (Grounded (if (== (get-type $value) (Typed String)) (cons-atom $value $found) $found))
      ($other $found))))
(= (theory:word-rules $tokens $term)
   (let* (($words (unique-atom (theory:word-candidates $term ())))
          ($rules (foldl-atom $tokens () $all (Token $sort $table)
             (foldl-atom $words $all $seen $word
               (if (theory:word $table $word)
                 (let $rule (format-args "(transform Word.{} (take (inspect $g (e. {}) (e. {}) $k)) (make (* $k)))\n"
                              ((size-atom $seen) (source:write metta (Source (Record $sort)))
                               (source:write metta (Source (Record $word)))))
                   (cons-atom $rule $seen)) $seen)))))
     (str:join "" $rules)))

(= (theory:tokens $forms)
   (case (filter-atom $forms $r (== (car-atom $r) object-signature))
     ((($row) (filter-atom (cdr-atom $row) $entry (== (car-atom $entry) Token)))
      ($none ()))))
(= (theory:literal-at $page $sort $raw)
   (case $page
     (((LocalSignature $ctors $fields $sites $tokens)
       (case (filter-atom $tokens (Token $name $dfa) (== $sort $name))
         ((((Token $name $dfa)) (if (theory:word $dfa $raw) $raw Invalid))
          ($other Invalid))))
      ($other Invalid))))

(= (theory:catalogue $forms)
   (let* (($ops (filter-atom $forms $r (== (car-atom $r) result-sort)))
          ($args (filter-atom $forms $r (== (car-atom $r) congruence)))
          ($tokens (theory:tokens $forms))
          ($layout (filter-atom $forms $r (== (car-atom $r) proof-fields)))
          ($sites (map-atom $layout $r (car-atom (index-atom $r 4)))))
     (quote (LocalSignature $ops $args $sites $tokens))))

(= (theory:declarations $views)
   (case $views
     (((Images $declarations $plain $receivers) $declarations)
      ($other (Outside declarations)))))

(= (theory:known-keys $keys $resets)
   (or (== $resets ())
     (and (== (size-atom (unique-atom $resets)) (size-atom $resets))
          (== (size-atom (unique-atom (union-atom $keys $resets)))
              (size-atom (unique-atom $keys))))))

(= (theory:width $types)
   (case $types
     (((TypedPorts $n $tel) $n)
      ($ordinary (size-atom $types)))))

(= (theory:interface $views $goal $infer)
   (case $views
     (((Images $_ $_1 (Receivers (TypedInterface $op $view) $_2 $_3))
       (let (Interface $n $types $_4 $_5 $_6) $view
         (if (and (== $op (car-atom $goal))
                  (== (size-atom (cdr-atom $goal)) (if $infer $n (theory:width $types))))
             $view (Outside judgment))))
      ((Images $declarations $plain (Receivers $layout $record $check))
       (let* (($forms (theory:records $declarations))
              ($metadata (theory:records $layout))
              ($row (theory:question-mode $forms $goal $infer))
              ($op (car-atom $goal))
              ($check-row (theory:question-mode $metadata (quote ($op witness)) True)))
          (if (== $row False) (Outside judgment)
            (if (== $check-row False) (Outside signature)
              (let* (($types (cdr-atom (index-atom $row 4)))
                     ($proof-type (index-atom (index-atom $check-row 4) 1))
                     ($inputs (- (size-atom (index-atom $row 2)) 1))
                     ($signature (theory:catalogue $forms))
                     ($checker (theory:catalogue $metadata)))
                (Interface $inputs $types $signature $proof-type $checker))))))
      ($other (Outside program)))))

(= (theory:arguments $interface $goal)
   (let* (((Interface $n $types $source $pt $target) $interface)
          ($args (cdr-atom $goal)))
     (case $source
       (((Checker $read) ($read $args))
        ($ordinary (theory:fields $source () (theory:take-prefix $types (size-atom $args)) $args))))))

(= (theory:proof-at $target $type $proof)
   (case $target
     (((Checker $read) ($read $proof))
      ($ordinary (theory:field-at $target () $type $proof)))))

; Recover the actual order of proof constructors in the declaration
; table. A local assumption is a lexical occurrence, not a rule. Fields
; whose result sort is object data cannot acquire proof authority by
; spelling their constructors like the names of rules.
(= (theory:sites $signature $proof-sort $sort $term)
   (case $sort
     (((Arrow $domain $codomain)
       (theory:sites $signature $proof-sort $codomain (index-atom $term 1)))
      ($plain
       (if (not (== $plain $proof-sort)) ()
         (if (== (get-metatype $term) Symbol) (quote (assumption))
           (let* ((($op $args) (decons-atom $term))
                  ((Shape $type $types) (theory:shape-at $signature $op))
                  ($names (index-atom $signature 3))
                  ($at (foldl-atom (range-atom 0 (size-atom $names)) -1 $prior $i
                         (if (== (index-atom $names $i) $op) $i $prior)))
                  ($children (foldl-atom (range-atom 0 (size-atom $args)) () $rows $i
                     (let $child (theory:sites $signature $proof-sort
                               (index-atom $types $i) (index-atom $args $i))
                       (union-atom $rows $child)))))
             (union-atom $children (cons-atom $at ())))))))))

; A guest's identity accompanies each response. A witness may also be
; tried at another guest carrying that public port. Matching the port
; grants nothing. Its new receiver must check the addressed constructors
; and run the complete proof against its own rules.
(= (theory:receipt-site $owner (Interface $n $types $source $pt $target) $proof)
   (case $target
     (((Checker $_) $owner)
      ($ordinary
       (case $owner
         (((GuestRules $key) (GuestPort $n $types (theory:sites $target $pt $pt $proof)))
          ((ScopedGuest (GuestRules $key) $resets)
            (GuestPort $n $types (theory:sites $target $pt $pt $proof)))
          ($fixed $fixed)))))))

; Both the claim supplied at a wire boundary and the independently
; reconstructed claim pass through the same declared telescope.
(= (theory:formed-in $views $goal)
   (if (theory:closed $goal)
     (case (theory:interface $views $goal False)
       (((Interface $n $types $source $pt $target)
         (case (theory:fields $source () $types (cdr-atom $goal))
           (((Fields $xs) (Formed (car-atom $goal) $xs))
            ($bad (Rejected formation)))))
        ($bad $bad)))
     (Outside open)))

(= (theory:proposal $owner $interface $goal $reply)
   (let* ((($proof $outputs) (decons-atom $reply))
          ($site (theory:receipt-site $owner $interface $proof))
          (($name $fields) (decons-atom $goal))
          ($all (union-atom $fields $outputs)))
     (case (theory:arguments $interface (cons-atom $name $all))
       (((Fields $values) (quote (ByProof $site ($name $proof) $values)))
        ($bad Invalid)))))

; The proof and instance slots precede the outputs. A supplied output
; stays fixed. The receiver accepts only the ordinary proof field.
(= (theory:projections $owner $record $interface $goal $budget $select)
   (let* (((Interface $n $types $source $pt $target) $interface)
          (($name $fields) (decons-atom $goal))
          ($head (theory:take-prefix $goal (+ 1 $n)))
          ($tail (theory:after-inputs $head $goal))
          ($slots (tel:fresh (+ 2 (- (theory:width $types) (size-atom $fields)))))
          ($call (union-atom $head (union-atom $slots $tail))))
     (case (theory:instance-query $owner $record $call $slots $select $budget)
       (((Replies $rows)
         (let $ps (map-atom $rows $r (theory:proposal $owner $interface $goal $r))
           (if (theory:member Invalid $ps) (Pending output) (Candidates $ps))))
        ($bad $bad)))))

(= (theory:review-input $owner $check $interface $goal $article $budget $how)
   (case (theory:open-proof $article)
     (((ByProof $id ($head $proof) $values)
       (case (theory:arguments $interface $goal)
         (((Fields $actual)
           (if (or (not (== $head (car-atom $goal))) (not (== $actual $values)))
               (Rejected article)
               (theory:review-witness $owner $check $interface $goal $article $id $proof $budget $how)))
          ((Pending $why) (Pending $why))
          ($bad (Rejected article)))))
      ($bad (Rejected article)))))

(= (theory:review-witness $owner $check $interface $goal $article $id $proof $budget $how)
   (let (Interface $n $types $source $pt $target) $interface
     (case (theory:proof-at $target $pt $proof)
       ((Invalid (Rejected article))
        ((Pending $why) (Pending $why))
        ($valid
         (if (not (== (theory:receipt-site $owner $interface $proof) $id))
             (Rejected article)
             (let $full (cons-atom (car-atom $goal) (cons-atom $proof (cdr-atom $goal)))
               (case (theory:query-program $owner $check $full () True $budget)
                 (((Replies (())) (theory:report-proof $owner () $goal $article $how $budget))
                  ((NotDerived $_) (Rejected article))
                  ((Pending $_) (Pending replay))
                  ($bad $bad))))))))))

(= (theory:review-in $owner $views $goal $article $budget $how)
   (if (not (and (theory:closed $article) (theory:closed $goal))) (Outside open)
     (case (theory:interface $views $goal False)
       (((Interface $n $types $source $pt $target)
         (let* (($check (index-atom (index-atom $views 3) 3))
                ($interface (Interface $n $types $source $pt $target)))
           (theory:review-input $owner $check $interface $goal $article $budget $how)))
        ($bad $bad)))))

(= (theory:inquire $owner $views $goal $action $budget)
   (case (theory:interface $views $goal (== $action Infer))
     (((Interface $n $types $source $pt $target)
       (let* (($interface (Interface $n $types $source $pt $target))
              ((Images $declarations $plain (Receivers $layout $record $check)) $views))
         (case (theory:arguments $interface $goal)
           ((Invalid (NotDerived $owner))
            ((Pending $why) (Pending $why))
            ((Fields $given)
             (case $action
               ((Check
                 (case (theory:query-program $owner $plain $goal () True $budget)
                   (((Replies (())) (Checked $owner)) ($bad $bad))))
                (Infer (theory:projections $owner $record $interface $goal $budget False))
                ($mode
                  (case (theory:projections $owner $record $interface $goal $budget True)
                    (((Candidates ($proof))
                      (theory:review-input $owner $check $interface $goal $proof $budget $mode))
                     ($bad $bad)))))))))))
      ($bad $bad))))

; A path receipt contains just the actual firings. Selection never
; supplies a proof of absence before the exploration is complete.
; A finite closed path search may exhaust a cyclic graph. Every
; successor of every reachable vertex has then been considered.
(= (theory:path-select $text $strategy $budget)
   (let $profile (format-args "budget={},{}=answer,record=steps" ($budget $strategy))
     (case (transform:outcomes $text $profile)
       ((($_ (selected (answer $value)) $word (explored (states $s) (work $w) (finished $done) (cycle $c)))
         (quote (Selected $value $word $w)))
        (($_ (explored (states $s) (work $w) (finished true) (cycle $cyclic))) (Exhausted $w))
        (($_ (explored (states $s) (work $w) (finished $done) (cycle $c))) (Interrupted $w))
        ($bad (Outside response))))))

(= (theory:path-word $steps)
   (if (and (== (get-metatype $steps) Expression) (not (== $steps ())))
      (and (== (car-atom $steps) steps)
           (foldl-atom (cdr-atom $steps) True $valid $row
             (case $row
               ((($i $label) (and $valid (and (theory:budget $i)
                  (and (<= $i 4294967295) (== (get-type $label) (Typed String))))))
                ($other False)))))
      False))

(= (theory:path-check $text $steps $budget)
   (if (not (theory:path-word $steps)) Invalid
     (case (theory:command-text $text $steps)
       (((Command $image)
         (let $profile (format-args "budget={},first=answer,replay=steps" ($budget))
           (case (transform:outcomes $image $profile)
             ((($_ (selected (answer $value)) (checked steps) $_report)
               (quote (Replayed $value)))
              (($_ (invalid steps) $_report) Invalid)
              (($_ (explored (states $s) (work $w) (finished false) (cycle $c))) (Pending replay))
              ($bad Invalid)))))
        ($bad Invalid)))))
