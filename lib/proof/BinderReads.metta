; An ordered set of free de Bruijn indices. A nonempty initial
; interval [0,n) is represented by (FirstSlots n). All other sets
; are increasing lists without duplicates. Positions start at zero.
; The list of other keys, if present, follows the local variables.
!(import! &self "Environment.metta")

(= (indices:one $i) (if (== $i 0) (FirstSlots 1) ($i)))
(= (indices:count $is)
   (case $is (((FirstSlots $n) $n) ($_ (size-atom $is)))))
(= (indices:list $is)
   (case $is (((FirstSlots $n) (indices:range $n ())) ($_ $is))))
(= (indices:range $n $rest)
   (if (== $n 0) $rest
       (let $last (- $n 1) (indices:range $last (cons-atom $last $rest)))))

; For a nonempty sorted set of naturals, a last element of n-1
; leaves no room for a missing element.
(= (indices:pack $ordered)
   (if (== $ordered ()) ()
       (let* (($n (size-atom $ordered)) ($last (- $n 1)))
         (if (== (index-atom $ordered $last) $last) (FirstSlots $n) $ordered))))

(= (indices:combine $xs $ys)
   (indices:pack (unique-atom (msort (append (indices:list $xs) (indices:list $ys))))))
(= (indices:add $n $i)
   (if (< $i $n) (FirstSlots $n)
       (if (== $i $n) (FirstSlots (+ $n 1))
           (indices:combine (FirstSlots $n) ($i)))))
(= (indices:union $xs $ys)
   (if (or (== $xs $ys) (== $ys ())) $xs
       (if (== $xs ()) $ys
           (case (Pair $xs $ys)
             (((Pair (FirstSlots $m) (FirstSlots $n)) (if (< $m $n) $ys $xs))
              ((Pair (FirstSlots $m) ($i)) (indices:add $m $i))
              ((Pair ($i) (FirstSlots $n)) (indices:add $n $i))
              ($_ (indices:combine $xs $ys)))))))

; The new binder occupies position zero in the inside environment.
; Leaving a binder drops its position, even when it is the only one.
(= (indices:uses-binder $is)
   (case $is ((() false) ((FirstSlots $_n) true) ($_ (== (car-atom $is) 0)))))
(= (indices:shift $by $is)
   (if (== $is ()) ()
       (let* ((($i $others) (decons-atom $is)) ($j (+ $i $by)) ($rest (indices:shift $by $others)))
         (cons-atom $j $rest))))
(= (indices:outside $is)
   (case $is
     ((() ())
      ((FirstSlots $n) (if (== $n 1) () (FirstSlots (- $n 1))))
      ($_ (let $outer (if (indices:uses-binder $is) (cdr-atom $is) $is)
            (indices:pack (indices:shift -1 $outer)))))))
(= (indices:inside $is)
   (case $is
     ((() (FirstSlots 1))
      ((FirstSlots $n) (FirstSlots (+ $n 1)))
      ($_ (cons-atom 0 (indices:shift 1 $is))))))

(= (indices:rank $is $i)
   (case $is
     (((FirstSlots $n) (if (and (>= $i 0) (< $i $n)) $i (empty)))
      ($_ (proof:index $is $i)))))

; Positions in a larger environment. For an initial interval the
; position of every variable is the variable itself. Expanding it
; would recreate the full list at each node of a nested term.
(= (indices:projection $is $xs $js $ys)
   (if (and (== $is $js) (== $xs $ys)) All
       (case (Pair $is $ys)
         (((Pair (FirstSlots $n) ())
           (case $js
             ((() ())
              ((FirstSlots $k) (if (<= $k $n) $js (empty)))
              ($_ (if (< (index-atom $js (- (size-atom $js) 1)) $n) $js (empty))))))
          ($_ (indices:positions 0 (append (indices:list $is) $xs) (append (indices:list $js) $ys)))))))
(= (indices:positions $at $reads $uses)
   (if (== $uses ()) ()
       (let* ((($read $others) (decons-atom $reads)) ($next (+ $at 1)))
         (if (== $read (car-atom $uses))
             (cons-atom $at (indices:positions $next $others (cdr-atom $uses)))
             (indices:positions $next $others $uses)))))

; The values may repeat. Only the positions are a set.
(= (indices:select $env $slots)
   (case $slots
     ((All $env)
      ((FirstSlots $n)
       (let $length (size-atom $env)
         (if (== $n $length) $env (if (< $n $length) (indices:take $n $env) (empty)))))
      ($_ (indices:gather $env $slots)))))
(= (indices:take $n $env)
   (if (== $n 0) ()
       (let ($x $xs) (decons-atom $env) (cons-atom $x (indices:take (- $n 1) $xs)))))
(= (indices:gather $env $slots)
   (if (== $slots ()) ()
       (let* ((($i $others) (decons-atom $slots)) ($value (index-atom $env $i))
              ($rest (indices:gather $env $others)))
         (cons-atom $value $rest))))
