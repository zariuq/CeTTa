; Select pairs of integer positions without erasing equal entries.
!(import! &self (library lib_combinatorics))

(= (integer-value $x)
   (and (== (get-metatype $x) Grounded) (== (get-type $x) Number)))
(= (pair-result $pairs)
   (if (foldl-atom $pairs True $ok $pair
         (and $ok (case $pair
           ((($x $y) (and (integer-value $x) (integer-value $y)))
            ($bad False)))))
       (Delivered $pairs)
       (Outside response)))

(: receive (-> Atom Atom %Undefined%))
(= (receive $op $xs)
   (if (== $op pairs)
       (if (== (get-metatype $xs) Expression)
           (if (foldl-atom $xs True $ok $x (and $ok (integer-value $x)))
               (let $pairs (choose2l $xs) (pair-result $pairs))
               (Outside data))
           (Outside data))
       (Outside operation)))
