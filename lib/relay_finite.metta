!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import-as! &self clause-check check)

; Number every table exactly once. A constant consumes one base-n
; digit. A predicate of arity k consumes n^k binary digits.
(= (fm:slots $n $decls)
  (foldl-atom $decls 0 $sum ($f $k) (+ $sum (fm:power $n $k))))
(= (fm:capacity (Signature $fs $ps) $n)
   (* (fm:power $n (fm:slots $n $fs)) (fm:power 2 (fm:slots $n $ps))))
(= (fm:digits $base $length $rank $truth)
   (if (== $length 0) (ReadDigits $rank ())
      (let* (($x (% $rank $base))
             ((ReadDigits $left $digits)
                (fm:digits $base (- $length 1) (// $rank $base) $truth)))
         (ReadDigits $left (cons-atom (if $truth (== $x 1) $x) $digits)))))
(= (fm:read-tables $n $decls $rank $truth)
   (if (== $decls ()) (ReadTables $rank ())
     (let* (((($f $k) $rest) (decons-atom $decls))
            ((ReadDigits $next $fields) (fm:digits (if $truth 2 $n) (fm:power $n $k) $rank $truth))
            ((ReadTables $left $tail) (fm:read-tables $n $rest $next $truth)))
       (ReadTables $left (cons-atom (quote ($f $fields)) $tail)))))

(= (fm:table (Signature $fs $ps) $n $rank)
   (let* (((ReadTables $remaining $fn) (fm:read-tables $n $fs $rank False))
          ((ReadTables 0 $rel) (fm:read-tables $n $ps $remaining True)))
      (Model $n $fn $rel)))

(= (fm:bound (Signature $fs $ps))
   (if (foldl-atom $fs True $ok ($name $arity) (and $ok (== $arity 0)))
       (if (== $fs ()) 1 (size-atom $fs)) Unbounded))

; Discovery chooses the first failing assignment in depth-first order.
; Even a ground clause has one assignment, the empty tuple.
(= (fm:fails $m $schema $args)
   (let $opened (fm:open $schema $args)
     (not (foldl-atom $opened False $ok $lit (or $ok (fm:literal $m $lit))))))
(= (fm:locate $m $n $schema $left $digits)
   (if (== $left 0)
     (case (fm:fails $m $schema $digits) ((True (At $digits)) (False None)))
     (fm:try-digit $m $n $schema (- $left 1) $digits 0)))
(= (fm:try-digit $m $n $schema $left $digits $i)
   (if (== $i $n) None
     (case (fm:locate $m $n $schema $left (cons-atom $i $digits))
       ((None (fm:try-digit $m $n $schema $left $digits (+ $i 1)))
        ($witness $witness)))))
(= (fm:challenge $m $n $xs $i)
   (if (== $xs ()) None
      (let* ((($schema $rest) (decons-atom $xs)) ((Contextual $k $body) $schema))
         (case (fm:locate $m $n $schema $k ())
           ((None (fm:challenge $m $n $rest (+ $i 1)))
            ((At $assignment) (Fails $i $assignment)))))))

(= (fm:frontier $sig $cs)
   (if (check:valid-input $sig $cs)
      (let $bound (fm:bound $sig)
        (if (== $bound Unbounded) OutsideFragment
            (Tables $sig (cl:pack $cs) $bound 1 0 ())))
      InvalidProblem))

; The number and rank in every row are checked, not trusted as a
; statement of coverage. The unfinished state can be resumed later.
(= (fm:advance $budget $state)
   (case $state
     (((Tables $sig $clauses $bound $n $rank $rev)
        (if (> $n $bound) (Cover (foldl-atom $rev () $xs $r (cons-atom $r $xs)))
          (if (== $rank (fm:capacity $sig $n))
            (fm:advance $budget (Tables $sig $clauses $bound (+ $n 1) 0 $rev))
            (if (<= $budget 0) $state
              (let $m (fm:table $sig $n $rank)
                 (case (fm:challenge $m $n $clauses 0)
                   ((None (Candidate $m))
                    ((Fails $i $xs)
                       (fm:advance (- $budget 1)
                         (Tables $sig $clauses $bound $n (+ $rank 1)
                                 (cons-atom (Against $n $rank $i $xs) $rev)))))))))))
      ($done $done))))

; Check a single submitted counterexample without searching for one.
(= (fm:bad-at $n $table $clauses $i $assignment)
   (if (and (cl:arity $i) (cl:sequence $assignment))
     (if (< $i (size-atom $clauses))
       (let* (($schema (index-atom $clauses $i)) ((Contextual $k $body) $schema))
         (if (and (== (size-atom $assignment) $k)
                  (foldl-atom $assignment True $ok $v (and $ok (fm:entry $n element $v))))
             (== True (fm:fails $table $schema $assignment)) False))
       False) False))

(= (fm:replay $sig $clauses $bound $n $rank $seen $rows)
   (if (> $n $bound)
       (if (== $rows ()) (NoModel $seen) Rejected)
       (if (== $rank (fm:capacity $sig $n))
           (fm:replay $sig $clauses $bound (+ $n 1) 0 $seen $rows)
           (if (== $rows ()) Rejected
             (let ($row $rest) (decons-atom $rows)
               (case $row
                 (((Against $domain $id $i $values)
                    (if (and (== $n $domain) (== $rank $id))
                      (if (fm:bad-at $n (fm:table $sig $n $rank) $clauses $i $values)
                          (fm:replay $sig $clauses $bound $n (+ $rank 1) (+ $seen 1) $rest)
                          Rejected)
                      Rejected))
                  ($bad Rejected))))))))

(= (fm:verify $sig $cs $evidence)
  (if (check:valid-input $sig $cs)
    (case $evidence
      (((Candidate $m) (fm:check $sig $cs $m))
       ((Cover $rows)
          (let $k (fm:bound $sig)
             (if (== $k Unbounded) OutsideFragment
               (if (and (cl:sequence $rows) (sp:closed $rows))
                  (fm:replay $sig (cl:pack $cs) $k 1 0 0 $rows)
                  Rejected))))
       ((Tables $basis $claims $k $n $r $rev) (Paused $n $r))
       ($bad Rejected))) InvalidProblem))

(= (fm:decide $sig $cs $budget)
   (case (fm:frontier $sig $cs)
      (((Tables $s $claims $k $n $r $rev)
         (fm:verify $sig $cs (fm:advance $budget (Tables $s $claims $k $n $r $rev))))
       ($other $other))))
