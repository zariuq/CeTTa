; Equality of numerical answers on the binary natural equation grammar.
; Compare the actual source with its checked reading. Neither a compiled
; result nor a reviewer is needed to display the distinguishing input.
!(import! &self relay_equation_method)

(= (aff:numeral zero) True)
(= (aff:numeral (succ $n)) (aff:numeral $n))

(= (aff:sample $module $name $n $x)
   (let* (($run (module:query $module (quote ($name $n $x))))
          ($ref (module:query $module (quote (Ref $name $n $x)))))
     (case $run
       (((Answers ($y))
          (if (and (== $run $ref) (== (aff:numeral $y) True))
              (Value $y) (Unresolved $n $x $run $ref)))
        ($other (Unresolved $n $x $run $ref))))))

(= (aff:samples $module $name)
   (let* (($one (succ zero)) ($two (succ $one))
          ($a (aff:sample $module $name zero zero))
          ($b (aff:sample $module $name zero $one))
          ($c (aff:sample $module $name $one zero))
          ($d (aff:sample $module $name $one $one))
          ($e (aff:sample $module $name $two zero)))
      (case ($a $b $c $d $e)
         ((((Value $p) (Value $q) (Value $r) (Value $s) (Value $t))
            (Five $p $q $r $s $t))
          ($other (Unresolved $other))))))

; Admission here checks both the exact declaration and the body grammar.
; A method need not have been prepared or installed.
(= (aff:observe $module)
   (let $doc (aff:source $module)
     (case $doc
       (((Source (Record (: $name $T)) $r $s)
          (case (aff:emit $doc 0)
             (((Lowered $f $e) (aff:samples $module $name))
              ($bad Outside))))
        ($bad $bad)))))

(= (aff:compare $left $right)
   (case ((aff:observe $left) (aff:observe $right))
     ((((Five $a $b $c $d $e) (Five $p $q $r $s $t))
         (if (== $a $p)
           (if (== $b $q)
             (if (== $c $r)
               (if (== $d $s)
                 (if (== $e $t) SameNumbers (Different 2 0 $e $t))
                 (Different 1 1 $d $s))
               (Different 1 0 $c $r))
             (Different 0 1 $b $q))
           (Different 0 0 $a $p)))
      ($bad (Unresolved $bad)))))
