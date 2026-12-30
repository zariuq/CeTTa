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

; Which ordinals belong to the image of a partially read vector?
; Position n is the marker. Below it a missing entry matters exactly
; when the two checked images differ. Each question keeps its place.
(= (set:image-bit $samples $n $no $yes $i)
   (if (>= $i $n) (== $i $n)
     (if (== $no $yes) $no
       (case (index-atom $samples $i)
         ((True $yes) (False $no) (Unknown (Residual (reading $i))))))))

(= (set:image-table $f)
   (case (type:check $f (Pi b Bool Bool))
     (((Checked $_)
       (let $images (map-atom (False True) $b
                      (type:normal (App (Ann (Pi x Bool Bool) $f) $b)))
          (case $images
            ((((Normal Bool $no) (Normal Bool $yes))
               (if (and (ev:has (True False) $no) (ev:has (True False) $yes))
                 (Table $no $yes) (Unresolved images $images)))
             ($_ (Unresolved images $images))))))
      ($other $other))))

(= (set:mapped-bits $f $samples $positions)
   (if (not (set:closed (quote ($f $samples $positions)))) (Unresolved open observer)
     (if (not (and (== (get-metatype $samples) Expression)
                   (== (get-metatype $positions) Expression))) (Invalid inputs)
       (if (not (foldl-atom $samples True $ok $s (and $ok (ev:has (True False Unknown) $s))))
           (Invalid reading)
         (if (not (foldl-atom $positions True $ok $i (and $ok (set:nat $i))))
             (Invalid position)
           (case (set:image-table $f)
             (((Table $no $yes)
               (let $n (size-atom $samples)
                 (Answers (map-atom $positions $i (set:image-bit $samples $n $no $yes $i)))))
              ($other $other))))))))
