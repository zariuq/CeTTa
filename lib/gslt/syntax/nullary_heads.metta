; ---- Nullary constructors are visible outside the declared variable scope ----
; Test a free name only after ruling out a local binding. Readers
; supply either ordinary list membership or a declaration lookup.
(= (gslt:resolve $ls $bound $p) (gslt:resolve-by gslt:member $ls $bound $p))
(= (gslt:resolve-list $ls $bound $ps) (gslt:resolve-list-by gslt:member $ls $bound $ps))
(= (gslt:resolve-by $test $ls $bound $p)
   (case $p
     (((fvar $n) (if (gslt:member $n $bound) $p (if ($test $n $ls) (apply $n LNil) $p)))
      ((apply $c $args) (apply $c (gslt:resolve-list-by $test $ls $bound $args)))
      ((lambda $o $body) (lambda $o (gslt:resolve-by $test $ls $bound $body)))
      ((mlambda $k $ns $body) (mlambda $k $ns (gslt:resolve-by $test $ls $bound $body)))
      ((subst $a $b) (subst (gslt:resolve-by $test $ls $bound $a) (gslt:resolve-by $test $ls $bound $b)))
      ((coll $k $elems $rest) (coll $k (gslt:resolve-list-by $test $ls $bound $elems) $rest))
      ($other $other))))
(= (gslt:resolve-list-by $test $ls $bound LNil) LNil)
(= (gslt:resolve-list-by $test $ls $bound (LCons $p $ps))
   (LCons (gslt:resolve-by $test $ls $bound $p) (gslt:resolve-list-by $test $ls $bound $ps)))
(= (gslt:resolve-premise $ls $bound $pr)
   (case $pr
     (((fresh $x $t) (fresh $x (gslt:resolve $ls $bound $t)))
      ((step $s $t) (step (gslt:resolve $ls $bound $s) (gslt:resolve $ls $bound $t)))
      ((path $s $t) (path (gslt:resolve $ls $bound $s) (gslt:resolve $ls $bound $t)))
      ((scoped $sorts $sort $s $t)
       (scoped $sorts $sort (gslt:resolve $ls $bound $s) (gslt:resolve $ls $bound $t)))
      ((scoped-path $sorts $from $to $s $t)
       (scoped-path $sorts $from $to (gslt:resolve $ls $bound $s) (gslt:resolve $ls $bound $t)))
      ((query $r $args) (query $r (gslt:resolve-list $ls $bound $args)))
      ((allof $c $x $body) (allof $c $x (gslt:resolve-premise $ls (LCons $x $bound) $body)))
      ($other $other))))
