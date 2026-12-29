; Structural lists from the grammar are LCons/LNil. Tuple conversions
; belong at boundaries where the host expects an expression.

; HE types both sides of ==. Two guest terms of different shapes, or two
; symbols with different declared types, cannot be compared there. Compare
; them quoted. The list operations below run often. They put each side under
; Key, a constructor without a type, which has the same effect and no call.
(= (gslt:same $left $right) (== (quote $left) (quote $right)))

(= (gslt:append $xs $ys) (ast:list-append $xs $ys))
(= (gslt:member $x LNil) False)
(= (gslt:member $x (LCons $y $ys)) (if (== (Key $x) (Key $y)) True (gslt:member $x $ys)))
(= (gslt:length $xs) (ast:list-length $xs))
(= (gslt:reverse-onto $xs $acc) (ast:list-reverse-acc $xs $acc))
(= (gslt:reverse $xs) (ast:list-reverse $xs))
(= (gslt:index-of $x LNil $i) none)
(= (gslt:index-of $x (LCons $y $ys) $i) (if (== (Key $x) (Key $y)) (some $i) (gslt:index-of $x $ys (+ $i 1))))
; A variable, index, or proof may be a key here. Equality is the
; caller's == relation. String-only name sets use the library fast path.
(= (gslt:dedup-onto LNil $seen) (gslt:reverse $seen))
(= (gslt:dedup-onto (LCons $x $xs) $seen)
   (if (gslt:member $x $seen) (gslt:dedup-onto $xs $seen) (gslt:dedup-onto $xs (LCons $x $seen))))
(= (gslt:dedup $xs) (gslt:dedup-onto $xs LNil))
(= (gslt:nth (LCons $x $xs) $i) (if (== $i 0) (some $x) (gslt:nth $xs (- $i 1))))
(= (gslt:nth LNil $i) none)
(= (gslt:get-or (some $x) $d) $x)
(= (gslt:get-or none $d) $d)
(= (gslt:is-none none) True)
(= (gslt:is-none (some $x)) False)
(= (gslt:all-member LNil $ys) True)
(= (gslt:all-member (LCons $x $xs) $ys) (if (gslt:member $x $ys) (gslt:all-member $xs $ys) False))

(= (gslt:list-to-tuple $xs) (ast:list->tuple $xs))
(= (gslt:tuple-list $t) (ast:tuple->list $t))

; Concatenate observations in field order. Selection of the observation
; belongs to the caller, including how collection tails are represented.
(= (gslt:collect-fields $op LNil) LNil)
(= (gslt:collect-fields $op (LCons $p $ps))
   (gslt:append ($op $p) (gslt:collect-fields $op $ps)))
(= (gslt:all-fields $op LNil) True)
(= (gslt:all-fields $op (LCons $p $ps)) (and ($op $p) (gslt:all-fields $op $ps)))

(= (gslt:any-member LNil $ys) False)
(= (gslt:any-member (LCons $x $xs) $ys)
   (if (gslt:member $x $ys) True (gslt:any-member $xs $ys)))
(= (gslt:at (LCons $x $xs) $i) (if (== $i 0) $x (gslt:at $xs (- $i 1))))
; What stands beside a name in a list of pairs, (some X) or none
(= (gslt:lookup-type LNil $name) none)
(= (gslt:lookup-type (LCons ($n $t) $rest) $name) (if (== (Key $n) (Key $name)) (some $t) (gslt:lookup-type $rest $name)))

(= (gslt:filter-out LNil $drop) LNil)
(= (gslt:filter-out (LCons $x $xs) $drop)
   (if (gslt:member $x $drop) (gslt:filter-out $xs $drop) (LCons $x (gslt:filter-out $xs $drop))))
(= (gslt:remove-name $x LNil) LNil)
(= (gslt:remove-name $x (LCons $y $ys)) (if (== (Key $x) (Key $y)) (gslt:remove-name $x $ys) (LCons $y (gslt:remove-name $x $ys))))
(= (gslt:range-from $i $n) (if (< $i $n) (LCons $i (gslt:range-from (+ $i 1) $n)) LNil))
(= (gslt:replicate $n $x $tail) (if (== $n 0) $tail (LCons $x (gslt:replicate (- $n 1) $x $tail))))
(= (gslt:max $a $b) (if (> $a $b) $a $b))
(= (gslt:last-or LNil $d) $d)
(= (gslt:last-or (LCons $x LNil) $d) $x)
(= (gslt:last-or (LCons $x (LCons $y $ys)) $d) (gslt:last-or (LCons $y $ys) $d))
