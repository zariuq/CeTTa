; The receiver reads one declared Pi at a time. Only after the supplied
; value checks at this domain does the native binder open in the tail.
; The public mode has already fixed the arity, so inference may stop at
; the input prefix. Replay supplies every field.
!(import! &self theory)
!(import! &self relay (reverse))
(= (guest:word-image $tokens $program)
   (if (== $tokens ()) $program (TokenReader $tokens $program)))
(= (guest:image-for $reader $term)
   (case $reader
     (((TokenReader $tokens $program) (str:concat $program (theory:word-rules $tokens $term)))
      ($plain $plain))))

(= (guest:port-reader $typing)
   (let* (($rows (gslt:tuple-list (
            ("domain" "(take (arguments (Pi $a $b) (field $x $xs))) (make (well (e. empty) (e. $a) (e. $x) (@ (arguments (@apply $b $x) $xs))))")
            ("done" "(take (arguments $rest nil)) (make (answer formed))"))))
          ($lines (gslt:step-lines (image:unused $typing "argument.") $rows LNil)))
     (str:concat $typing (gslt:inference-text $lines))))

(= (guest:domain $signature)
   (case $signature
     (((telescope $tree) $tree)
      ($ordinary
       (foldl-atom (reverse (cdr-atom $ordinary)) end $tail $sort
         (quote (Pi $sort (x. $tail))))))))

; A reset names a declared field. Pi binds one value in its tail,
; regardless of the number of binders inside the field's own type.
(= (guest:addresses $op $type $i $acc)
   (if (== (car-atom $type) result) $acc
       (let $body (index-atom (index-atom $type 2) 1)
         (guest:addresses $op $body (+ $i 1) (cons-atom (quote ($op $i)) $acc)))))

(= (guest:indexed-scope $typing (Vocabulary $forms) $resets)
   (if (not (== (get-metatype $resets) Expression)) (Outside resets)
     (let $keys (foldl-atom $forms () $all $row
            (case $row
              (((telescope $op $tree) (guest:addresses $op $tree 0 $all))
               ($other
                (if (== (car-atom $row) congruence)
                  (let* (($label (index-atom $row 1)) ($field (index-atom $row 2)))
                    (cons-atom (quote ($label $field)) $all))
                  $all)))))
       (if (theory:known-keys $keys $resets)
         (Ready (guest:indexed-checker $typing $resets)) (Outside resets)))))

; Receiver-owned syntax before submission to Transform. Constructor
; heads are strings and the only symbol leaves are bound occurrences.
; This pass computes the article's lexical addresses. Actual sorts are
; checked by the scoped formation clauses of the receiving declaration.
(= (guest:lexical $resets $scope $term)
   (case (get-metatype $term)
     ((Expression
       (if (== $term ()) Invalid
         (let ($head $args) (decons-atom $term)
           (if (theory:binder-key $head)
             (case $args
               ((($body)
                 (let* (($binding (At (str:symbol->string $head) Data))
                        ($next (union-atom $scope (cons-atom $binding ()))))
                   (case (guest:lexical $resets $next $body)
                     ((Invalid Invalid) ($value (quote (lam $value)))))))
                ($other Invalid)))
             (if (compiler:is "string" $head)
               (let $values (map-atom (range-atom 0 (size-atom $args)) $i
                      (let $env (if (theory:member (quote ($head $i)) $resets) () $scope)
                        (guest:lexical $resets $env (index-atom $args $i))))
                 (if (theory:member Invalid $values) Invalid (cons-atom $head $values)))
               Invalid)))))
      (Symbol (theory:local $scope Data $term))
      (Grounded (if (compiler:is "string" $term) $term Invalid))
      ($other Invalid))))

(= (guest:typed-fields $image $domain $args $resets $budget)
   (let $values (map-atom $args $x (guest:lexical $resets () $x))
     (if (theory:member Invalid $values) Invalid
       (let* (($fields (foldl-atom (reverse $args) nil $tail $value (quote (field $value $tail))))
              ($question (quote (arguments $domain $fields))))
         (case (guest:formed $image $question $budget)
           ((Ok (quote (Fields $values)))
            ((Pending $why) (Pending $why))
            ((Rejected scope) Invalid)
            ($other (Pending formation))))))))

; The proof stage has its own signature, extended with proof constructors.
; Never use those constructors for formation of the ordinary arguments.
(= (guest:proof-reader $name $value $check)
   (case (scheme:elaborate $value)
     (((Ok $plain $_)
       (case (gslt:with-proofs $plain)
         (((Ok $page)
           (case (gslt:transform-presentation $name $page ())
             (((Presentation $lang (gvalue $items $_1 $_2 $_3 $_4))
               (places:inspection $lang $items $check (gslt:language-terms $lang) (stage:with-laws $check)))
              ($bad $bad))))
          ($bad (gslt:diagnostic $bad)))))
      ($bad (gslt:diagnostic $bad)))))

(= (guest:typed-images $name $value $decls $plain $typing $tokens)
   (case (guest:proof-images $name $value $decls $plain)
     (((Images $_ $_1 NoJudgments)
       (Images $decls $plain (IndexedChecks (guest:word-image $tokens $typing) NoJudgments)))
      ((Images $_2 $_3 (Receivers $layout $record $check))
       (let $proofs (guest:proof-reader $name $value $check)
         (if (compiler:is "string" $proofs)
           (let* (($forms (theory:records $layout)) ($ports (guest:port-reader $typing))
                  ($rules (TypedLayout $forms (guest:word-image $tokens $ports)
                                        (guest:word-image $tokens $proofs))))
             (Images $decls $plain (IndexedChecks (guest:word-image $tokens $typing)
                                           (Receivers $rules $record $check))))
           $proofs)))
      ($bad $bad))))

(= (guest:proof-field $image $sort $proof $budget)
   (if (== (guest:lexical () () $proof) Invalid) Invalid
     (case (guest:well $image $sort $proof $budget)
       ((Ok Ok) ((Pending $why) (Pending $why))
        ((Rejected scope) Invalid) ($other (Pending formation))))))

; Restrict the compiled proof operation to this public head. The
; receiver supplies all signatures, executable code and the quota.
(= (guest:typed-query $id $decls $plain
                      (Receivers (TypedLayout $forms $ports $proofs) $record $check)
                      $action $claim $budget $sorts $i $o)
   (let* (($head (car-atom $claim))
          ($row (theory:question-mode $forms (quote ($head witness)) True))
          ($domain (guest:domain $sorts)))
     (case $row
       ((False (gslt:no-reading proof-port))
        ($mode
         (let* (($pt (index-atom (guest:domain (index-atom $mode 4)) 1))
                ($read (fn args (guest:typed-fields $ports $domain args () $budget)))
                ($proof (fn p (guest:proof-field $proofs $pt p $budget)))
                ($fields (TypedPorts (+ $i $o) $sorts))
                ($view (Interface $i $fields (Checker $read) $pt (Checker $proof)))
                ($table (TypedInterface $head $view))
                ($program (Images $decls $plain (Receivers $table $record $check)))
                ($policy (case $id
                    (((ScopedGuest $_ $resets)
                      (IndexedPolicy (fn args (guest:typed-fields $ports $domain args $resets $budget))))
                     ($ordinary Plain)))))
           (case (guest:boundary $policy $head $fields (cdr-atom $claim) 0 $budget)
             ((Ok (guest:query $id $program $policy $action $claim $budget $fields $i))
              ($issue $issue)))))))))
