; A scope applies its body to a formal input. Give nested scopes distinct
; names when an inner body also needs the outer input.
(= (proof:scope $name $body) (Bind $name ($body $name)))
(= (under $body) (proof:scope Bound $body))

; A question about a formal part stays as it is written. The kernel asks it
; when the part is known.
(= (proof:ask $question $part) (cons-atom $question ($part)))

; Combine a nonempty sequence without assuming an identity element.
(= (proof:foldr1 $combine $items)
   (let $tail (cdr-atom $items)
     (if (== $tail ()) (car-atom $items)
         ($combine (car-atom $items) (proof:foldr1 $combine $tail)))))

; An ordered choice among values. Concrete tests can decide immediately.
; A symbolic test leaves the choice at the sort of the result.
(= (proof:cases $choose $cases $otherwise)
   (if (== $cases ()) $otherwise
       (let (($test $value) $rest) (decons-atom $cases)
         (case $test
           ((true $value)
            (false (proof:cases $choose $rest $otherwise))
            ($_ ($choose $test $value (proof:cases $choose $rest $otherwise))))))))

; A finite domain can be traversed now. An unknown domain leaves a
; scoped operation to run when its elements become available.
(= (proof:every $domain $name $f)
   (case $domain
     (((Finite $xs) (proof:all-of $xs $f))
      ($_ (Every $domain (proof:scope $name $f))))))
(= (proof:some $domain $name $f)
   (case $domain
     (((Finite $xs) (proof:any-of $xs $f))
      ($_ (SomeOf $domain (proof:scope $name $f))))))
(= (proof:collect $domain $name $f)
   (case $domain
     (((Finite $xs) (Finite (proof:concat-map $xs $f)))
      ($_ (Collect $domain (proof:scope $name $f))))))

(= (proof:all-of $xs $f)
   (if (== $xs ()) true
       (if ($f (car-atom $xs)) (proof:all-of (cdr-atom $xs) $f) false)))
(= (proof:any-of $xs $f)
   (if (== $xs ()) false
       (if ($f (car-atom $xs)) true (proof:any-of (cdr-atom $xs) $f))))
(= (proof:concat-map $xs $f)
   (if (== $xs ()) ()
       (let (Finite $ys) ($f (car-atom $xs))
         (append $ys (proof:concat-map (cdr-atom $xs) $f)))))

; A fold keeps the accumulator and the item in distinct scopes.
(= (proof:binary $f)
   (proof:scope State (|-> ($s)
     (proof:scope Item (|-> ($x) ($f $s $x))))))

(= (proof:fold $f $state $xs)
   (case $xs
     (((Finite $values) (foldl-atom $values $state $s $x ($f $s $x)))
      ($_ (Fold $state $xs (proof:binary $f))))))

; Return the last item satisfying a predicate of the incoming state
; and that item. Zero or one witness is collected, in input order.
(= (proof:select-last $f $predicate $state $xs)
   (case $xs
     (((Finite $values)
       (let (AtEnd $_last $found)
         (foldl-atom $values (AtEnd $state ()) $pair $x
           (let (AtEnd $s $old) $pair
             (AtEnd ($f $s $x) (if ($predicate $s $x) ($x) $old))))
         (Finite $found)))
      ($_ (SelectLast $state $xs (proof:binary $f) (proof:binary $predicate))))))
