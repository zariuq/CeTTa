; A value may hold the same part many times.  Here each level holds the one
; below twice: 41 parts, and 2^40 paths from the whole to its leaf.  Each step
; takes the value as its parts; one that followed the paths would not end.
(= (diamond $n) (if (== $n 0) leaf (let $d (diamond (- $n 1)) (d $d $d))))
(= (other $n) (if (== $n 0) twig (let $d (other (- $n 1)) (d $d $d))))

; Calls: without types, at types that take the argument as it is or as a
; value, one call within another, and a function handed over.
(= (plain $x) one)
!(let $d (diamond 40) (plain $d))
(= (outer $x) (plain $x))
!(let $d (diamond 40) (outer $d))
(: held (-> Atom Atom))
(= (held $x) one)
!(let $d (diamond 40) (held $d))
(= (holding $x) (let $r (held $x) $r))
!(let $d (diamond 40) (holding $d))
(: any (-> %Undefined% %Undefined%))
(= (any $x) one)
!(let $d (diamond 40) (any $d))
(: numbered (-> Atom Number))
(= (numbered $x) 1)
!(let $d (diamond 40) (numbered $d))
(= (apply $f $x) ($f $x))
!(let $d (diamond 40) (apply plain $d))
(: apply-typed (-> (-> Atom Number) Atom Number))
(= (apply-typed $f $x) ($f $x))
!(let $d (diamond 40) (apply-typed numbered $d))
(= (two $x) 1)
(= (two $x) 2)
!(let $d (diamond 40) (let $r (collapse (two $d)) (size-atom $r)))
(= (agree $x $x) yes)
!(let $d (diamond 40) (agree $d $d))
(= (unbox (box $x)) $x)
!(let $d (diamond 40) (let $r (unbox (box $d)) (size-atom $r)))

; Loops that carry it, that wrap it, and that go down its left side.
(= (loop $n $x) (if (== $n 0) (size-atom $x) (loop (- $n 1) $x)))
!(let $d (diamond 40) (loop 30 $d))
(: loop-typed (-> Number Atom Number))
(= (loop-typed $n $x) (if (== $n 0) (size-atom $x) (loop-typed (- $n 1) $x)))
!(let $d (diamond 40) (loop-typed 30 $d))
(= (wrap $n $x) (if (== $n 0) (size-atom $x) (wrap (- $n 1) (w $x))))
!(let $d (diamond 40) (wrap 30 $d))
(= (left leaf) 0)
(= (left (d $x $y)) (+ 1 (left $x)))
!(let $d (diamond 40) (left $d))

; Its elements, and a list with one more and one less.
!(let $d (diamond 40) (size-atom $d))
!(let $d (diamond 40) (car-atom $d))
!(let $d (diamond 40) (let $r (cdr-atom $d) (size-atom $r)))
!(let $d (diamond 40) (let $r (index-atom $d 1) (size-atom $r)))
!(let $d (diamond 40) (let $r (cons-atom k $d) (size-atom $r)))
!(let $d (diamond 40) (let $r (decons-atom $d) (size-atom $r)))

; Equality: with itself, with a symbol, with a value built apart, and with one
; that differs in its leaf.
!(let $d (diamond 40) (== $d $d))
!(let $d (diamond 40) (== $d leaf))
!(let $d (diamond 40) (let $e (diamond 40) (== $d $e)))
!(let $d (diamond 40) (let $e (other 40) (== $d $e)))
!(let $d (diamond 40) (let $e (diamond 40) (=alpha $d $e)))
!(let $d (diamond 40) (let $e (other 40) (=alpha $d $e)))
!(let $d (diamond 40) (let $e (diamond 40) (=alpha ($x $d) ($y $e))))
!(let $d (diamond 40) (let $e (diamond 40) (=alpha ($x $d $x) ($y $e $z))))

; Patterns and control.
!(let $d (diamond 40) (let (d $x $y) $d (== $x $y)))
!(let $d (diamond 40) (let ($a $b) ($d 1) $b))
!(let $d (diamond 40) (let* (($a $d) ($b $a)) (size-atom $b)))
!(let $d (diamond 40) (case $d ((leaf a) ((d $x $y) b))))
!(let $d (diamond 40) (case $d ((leaf a) ((e $x $y) b) ($z c))))
!(let $d (diamond 40) (let $r (if (== 1 1) $d no) (size-atom $r)))

; Spaces.
!(bind! &s (new-space))
!(let $d (diamond 40) (let $a (add-atom &s $d) added))
!(collapse (match &s (d $x $y) here))
!(collapse (match &s $x here))
!(let $d (diamond 40) (let $a (remove-atom &s $d) removed))
!(collapse (match &s $x here))

; Answers and lists.
!(let $d (diamond 40) (let $r (collapse (superpose ($d 1))) (size-atom $r)))
!(let $d (diamond 40) (map-atom ($d 1) $x k))
!(let $d (diamond 40) (let $r (map-atom ($d 1) $x (p $x)) (size-atom $r)))
!(let $d (diamond 40) (let $r (filter-atom ($d 1) $x (== 1 1)) (size-atom $r)))
!(let $d (diamond 40) (foldl-atom ($d 1) 0 $a $b 1))
; Bodies of a map, a filter and a fold that hold it.
!(let $d (diamond 40) (let $r (map-atom (1 2) $m (if (== $m 1) $d 0)) (size-atom $r)))
!(let $d (diamond 40) (let $r (filter-atom (1 2) $m (== $d $d)) (size-atom $r)))
!(let $d (diamond 40) (let $r (foldl-atom (1 2) () $a $m (if (== $m 1) $d $a)) (size-atom $r)))
!(let $d (diamond 40) (let $r (unique-atom ($d $d 1)) (size-atom $r)))
!(let $d (diamond 40) (get-metatype $d))

; Calls at types with a variable and at Expression, its type, declared or not,
; and calls at the declared type.
(: same-type (-> $t $t))
(= (same-type $x) $x)
!(let $d (diamond 40) (let $r (same-type $d) (size-atom $r)))
(: listed (-> Expression Number))
(= (listed $x) 1)
!(let $d (diamond 40) (listed $d))
!(let $d (diamond 40) (let $t (get-type $d) typed))
(: T Type)
(: tip T)
(: t (-> T T T))
(: typed (-> Number T))
(= (typed $n) (if (== $n 0) tip (let $d (typed (- $n 1)) (t $d $d))))
!(let $d (typed 40) (get-type $d))
(: levels (-> T Number))
(= (levels $x) 1)
!(let $d (typed 40) (levels $d))
(= (levels-inside $x) (levels $x))
!(let $d (typed 40) (levels-inside $d))
; Types that the argument fills: a function takes it out of a constructor, and
; one takes a part of it.
(: crate (-> $t (Crate $t)))
(: open (-> (Crate $t) $t))
(= (open (crate $x)) $x)
!(let $d (diamond 40) (let $r (open (crate $d)) (size-atom $r)))
!(let $d (diamond 40) (let $c (crate $d) (let $r (open $c) (size-atom $r))))
(: left-of (-> ($a $t $t) $t))
(= (left-of ($a $x $y)) $x)
!(let $d (diamond 40) (let $r (left-of $d) (size-atom $r)))
