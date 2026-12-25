; Translation works on closed syntax. Bind the shared arguments in
; each saved method and independently close the live equation's slots.
; The proof is already closed over all of its arguments.
!(import-as! &self family-equations ind)
!(import! &self family-equations (tel:apply tel:cut))
!(import-as! &self equations eqs)

(= (memo:close $prefix $arm)
   (case $arm
     (((Arm (Case $label $method) $row $law)
        (let* (($fn (tel:cut $prefix $method)) ($body (scope:generalize $row)))
           (case ($fn $body)
             ((((Contextual $n $a) (Contextual $m $b))
                 (quote (Arm (Case $label $fn) $body $law)))
              ($bad InvalidScope)))))
      ($why $why))))

(= (memo:open $prefix (Arm (Case $label $fn) $body $law))
   (let* (($method (tel:apply $fn $prefix)) ($row (scope:fresh $body)))
     (quote (Arm (Case $label $method) $row $law))))

; Source order need not match constructor order. A position is only
; a hint; compare the complete constructor entry and scoped equation.
(= (memo:find $cells $i $ctor)
   (if (if (< $i (size-atom $cells))
           (== (memo:label (index-atom $cells $i)) $ctor) False)
       (index-atom $cells $i)
       (foldl-atom $cells None $old $cell
          (if (== (memo:label $cell) $ctor) $cell $old))))
(= (memo:label (Saved $name $key $arm)) $name)

(= (memo:branch $prior $context $entry $row $old $i)
   (let* (((Context $name $prefix $ps $types $out $xs) $context)
          ($ctor (car-atom $entry)) ($cut (scope:generalize $row))
          ($key (quote (Clause $entry $cut)))
          ($past (memo:find $old $i $ctor)))
      (case $past
        (((Saved $id $input $closed)
          (if (== $input $key)
              (let $open (memo:open $prefix $closed)
                 (quote (Used Reused $past $open)))
              (memo:derive $prior $context $name $prefix $entry $row $key)))
         ($none (memo:derive $prior $context $name $prefix $entry $row $key))))))
(= (memo:derive $prior $context $name $prefix $entry $row $key)
   (let* (($branch (ind:branch $context $entry))
          ($arm (ind:choose $prior $name (size-atom $prefix) $branch $row))
          ($closed (memo:close $prefix $arm)))
     (case $closed
       (((Arm (Case $label $fn) $live $law)
          (quote (Used Derived (Saved $label $key $closed) $arm)))
        ($why $why)))))

(= (memo:branches $prior $F $sig $context $ctors $rows $old)
   (let* (($steps (map-atom (range-atom 0 (size-atom $ctors)) $i
                    (memo:branch $prior $context (index-atom $ctors $i)
                       (index-atom $rows $i) $old $i)))
          ($ok (foldl-atom $steps Ready $state $step
                (case $step (((Used $how $cell $a) $state) ($why $why))))))
     (if (== $ok Ready)
         (let* (($arms (map-atom $steps (Used $how $saved $arm) $arm))
                ($cells (map-atom $steps (Used $how $saved $arm) $saved))
                ($log (map-atom $steps (Used $how $saved $arm)
                         (Branch $how (memo:label $saved))))
                ($answer (ind:finish $F $sig $context $arms)))
           (case $answer
             (((Compiled $arity $block $laws)
               (let $body (map-atom (eqs:append $block $laws) (Record $r) (scope:generalize $r))
                 (quote (Compiled $arity $cells $body $log))))
              ($why $why))))
         $ok)))

; A method sees the family kind, its own constructor and clause,
; the function signature and the visible arities. Earlier definition
; bodies belong to admission, not to this syntactic translation.
(= (memo:rebuild $prior $F $shape $spec $rows $input $old)
    (case (ind:layout $prior $F $shape $spec $rows)
      (((Layout $sig $context $ctors $ordered)
         (let* (((Inductive $params $kind $entries) $shape)
                ((Context $name $prefix $ps $types $out $xs) $context)
                ($arity (size-atom $xs))
                ($basis (quote (Basis $prior $F $params $kind $name $sig $arity)))
                ($kept (case $old
                         (((Group $k $hdr $saved $a $program)
                            (if (== $basis $hdr) $saved ()))
                          ($none ())))))
           (case (memo:branches $prior $F $sig $context $ctors $ordered $kept)
             (((Compiled $ar $cells $body $log)
                (let $group (quote (Group $input $basis $cells $ar $body))
                  (quote (Result $group (Cases $name $log)))))
              ($bad $bad)))))
       ($bad $bad))))

(= (memo:group $prior (Request $F $shape $records) $old)
   (let $input (quote (Input $prior $F $shape $records))
     (case $old
       (((Group $key $hdr $cells (Arity $name $count) $body)
          (if (== $key $input)
              (quote (Result $old (Reused $name)))
              (memo:open-group $prior $F $shape $records $input $old)))
        ($none (memo:open-group $prior $F $shape $records $input None))))))
(= (memo:open-group $prior $F $shape $records $input $old)
   (let ($spec $rows) (decons-atom (map-atom $records $record (scope:fresh $record)))
      (memo:rebuild $prior $F $shape $spec $rows $input $old)))

(= (memo:advance $old $request $i $state)
   (case $state
     (((Batch $prior $saved $reports)
        (let $last (if (< $i (size-atom $old)) (index-atom $old $i) None)
          (case (memo:group $prior $request $last)
            (((Result $group $report)
                (let (Group $key $hdr $cells $ar $body) $group
                  (Batch (cons-atom $ar $prior) (cons-atom $group $saved)
                      (cons-atom $report $reports))))
             ($bad (NotTranslated $bad))))))
      ($bad $bad))))

(= (memo:reverse $xs) (foldl-atom $xs () $out $x (cons-atom $x $out)))
(= (memo:translate $requests $old)
   (case (foldl-atom (range-atom 0 (size-atom $requests)) (Batch () () ()) $st $i
            (memo:advance $old (index-atom $requests $i) $i $st))
      (((Batch $prior $saved $reports)
        (Translation (memo:reverse $saved) (memo:reverse $reports)))
       ($bad $bad))))
