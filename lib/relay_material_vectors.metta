; A packet of Boolean observations interpreted as a set of ordinals.
; The length n is the greatest member. Positions < n are present iff
; their readings are true. This is not a conversion rule for Vec.
!(import! &self vectors (Cons Nil Vec))
!(import! &self relay (reverse))
!(import-as! &self evidence ev)

(= (set:bits $xs $acc)
   (case $xs
      (((Nil Bool) (Samples (reverse $acc)))
       ((Cons Bool $n $b $tail)
          (if (ev:has (True False) $b)
            (set:bits $tail (cons-atom $b $acc))
            (Unresolved reading $b)))
       ($other (Unresolved vector $xs)))))
(= (set:record $bits)
   (let* (($n (size-atom $bits))
          ($on (filter-atom (set:indices $bits) $i (index-atom $bits $i)))
          ($root (cons-atom $n $on)))
     (Picture (+ $n 1) (set:cat (set:ordinal-rows $n) (cons-atom $root ())))))
(= (set:encode-vector $term)
   (case (type:normal $term)
     (((Normal (Vec Bool $n) $body)
        (case (set:bits $body ())
           (((Samples $bits) (set:record $bits)) ($other $other))))
      ((Normal $other $body) (Outside vector Bool))
      ($refusal $refusal))))

; A carrier query uses a marker and an upper bound. In particular this
; does not look at the root number or test a canonical source spelling.
(= (set:in-vector $p $n)
   (if (set:nat $n)
      (case (set:member (set:ordinal $n) $p)
         ((True (set:subset $p (set:ordinal (+ $n 1))))
          ($other $other)))
      (Invalid length)))
(= (set:decode-vector $p $n)
   (case (set:in-vector $p $n)
     ((True
       (let (AtLength $k $v)
         (foldl-atom (reverse (range-atom 0 $n)) (AtLength zero (Nil Bool))
           (AtLength $size $tail) $i
           (AtLength (succ $size)
              (Cons Bool $size (set:member (set:ordinal $i) $p) $tail)))
         (type:normal $v)))
      (False (Outside vector $n))
      ($other $other))))
