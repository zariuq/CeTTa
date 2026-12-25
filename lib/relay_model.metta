!(import-as! &self clause-check check)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))

; A finite structure for a signature. A table follows the declaration
; order. Arguments are digits in base n, leftmost most significant.
; Ground elements are 0,...,n-1, disjoint from the symbolic syntax.
(= (fm:power $n $k)
   (if (== $k 0) 1 (* $n (fm:power $n (- $k 1)))))
(= (fm:entry $n element $v) (if (cl:arity $v) (< $v $n) False))
(= (fm:entry $n truth $v) (or (== $v True) (== $v False)))
(= (fm:tables $n $kind $decls $tabs)
   (if (== $decls ()) (== $tabs ())
     (if (== $tabs ()) False
       (let* (((($f $arity) $rest) (decons-atom $decls))
              (($row $others) (decons-atom $tabs)))
         (case $row
           ((($name $values)
             (if (and (== $name $f) (cl:sequence $values))
               (and (and (== (size-atom $values) (fm:power $n $arity))
                         (foldl-atom $values True $ok $v (and $ok (fm:entry $n $kind $v))))
                    (fm:tables $n $kind $rest $others)) False))
            ($bad False)))))))

(= (fm:formed (Signature $fs $ps) $model)
  (if (sp:closed $model)
    (case $model
      (((Model $n $fn $pred)
         (if (and (cl:arity $n) (and (cl:sequence $fn) (cl:sequence $pred)))
            (and (> $n 0) (and (fm:tables $n element $fs $fn)
                               (fm:tables $n truth $ps $pred))) False))
       ($other False))) False))

(= (fm:lookup $n $table $name $values)
   (let* (($row (foldl-atom $table () $found ($label $body)
                  (if (== $name $label) $body $found)))
          ($i (foldl-atom $values 0 $code $digit (+ (* $n $code) $digit))))
     (index-atom $row $i)))

(= (fm:value $n $fs $t)
   (if (== (get-metatype $t) Grounded) $t
     (let (Node $f $args) (sp:node $t)
       (fm:lookup $n $fs $f (map-atom $args $a (fm:value $n $fs $a))))))
(= (fm:literal (Model $n $fs $ps) ($sign $atom))
   (let* (((Node $p $args) (sp:node $atom))
          ($values (map-atom $args $a (fm:value $n $fs $a)))
          ($b (if (== $p eq) (let ($x $y) $values (== $x $y))
                            (fm:lookup $n $ps $p $values))))
      (if (== $sign Pos) $b (not $b))))

; Substitute a valuation at all occurrences of its variables together.
; This opens a contextual value. It never evaluates clause symbols.
(= (fm:open $schema $args) (cons-atom ctx (cons-atom $schema $args)))
(= (fm:count $model $n $schema $left $digits)
   (if (== $left 0)
     (let $clause (fm:open $schema $digits)
       (if (foldl-atom $clause False $any $lit (or $any (fm:literal $model $lit))) 0 1))
     (foldl-atom (range-atom 0 $n) 0 $sum $i
       (+ $sum (fm:count $model $n $schema (- $left 1) (cons-atom $i $digits))))))

(= (fm:clause (Model $n $fs $ps) (Contextual $k $body))
   (Trial (fm:power $n $k)
     (fm:count (Model $n $fs $ps) $n (Contextual $k $body) $k ())))

(= (fm:check $sig $clauses $model)
  (if (check:valid-input $sig $clauses)
    (if (fm:formed $sig $model)
      (let (Trial $total $bad)
           (foldl-atom (cl:pack $clauses) (Trial 0 0) (Trial $all $errors) $row
             (let (Trial $visits $misses) (fm:clause $model $row)
               (Trial (+ $all $visits) (+ $errors $misses))))
        (if (== $bad 0) (Satisfies $total) (Falsified $bad $total)))
      InvalidModel)
    InvalidProblem))

; Search is optional. A proposed table can always be checked on its own.
(= (fm:values $choices $length)
   (if (== $length 0) ()
      (cons-atom (superpose $choices) (fm:values $choices (- $length 1)))))
(= (fm:draw $n $choices $decls)
   (if (== $decls ()) ()
       (let (($name $arity) $rest) (decons-atom $decls)
          (cons-atom (cons-atom $name (cons-atom (fm:values $choices (fm:power $n $arity)) ()))
                     (fm:draw $n $choices $rest)))))
(= (fm:candidates (Signature $fs $ps) $n)
   (Model $n (fm:draw $n (range-atom 0 $n) $fs) (fm:draw $n (True False) $ps)))
(= (fm:search $sig $clauses $n)
   (if (and (check:valid-input $sig $clauses) (cl:arity $n))
     (if (> $n 0)
       (let* (($m (fm:candidates $sig $n))
              ((Satisfies $k) (fm:check $sig $clauses $m)))
          (Witness $m $k))
       InvalidSize)
     InvalidProblem))
