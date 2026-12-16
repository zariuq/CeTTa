; A scope applies its body to a formal input. Give nested scopes distinct
; names when an inner body also needs the outer input.
(= (proof:scope $name $body) (Bind $name ($body $name)))
(= (under $body) (proof:scope Bound $body))

; Combine a nonempty sequence without assuming an identity element.
(= (proof:foldr1 $combine $items)
   (let $tail (cdr-atom $items)
     (if (== $tail ()) (car-atom $items)
         ($combine (car-atom $items) (proof:foldr1 $combine $tail)))))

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
