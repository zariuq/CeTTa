; Finite domains are rows in question order, with no duplicate value in
; a row. A Hall certificate carries just the selected questions and the
; set reserved by them. Recheck it against today's rows before pruning.
!(import! &self pattern (closed))

(= (fd:has $xs $x)
   (foldl-atom $xs False $found $y (or $found (== $x $y))))
(= (fd:add $xs $x)
   (if (fd:has $xs $x) $xs (union-atom $xs (cons-atom $x ()))))
(= (fd:unique $xs)
   (if (== (get-metatype $xs) Expression)
     (== $xs (foldl-atom $xs () $out $x (fd:add $out $x)))
     False))
(= (fd:valid $ds $mode)
   (and (closed ($ds $mode))
     (and (fd:has (Apart Free) $mode)
       (if (== (get-metatype $ds) Expression)
         (foldl-atom $ds True $ok $row (and $ok (fd:unique $row)))
         False))))
(= (fd:keys $ds) (range-atom 0 (size-atom $ds)))

; Exact finite projection. Check that the selected value extends to
; at least one full assignment. In particular an empty unrelated domain
; precludes any decision, even for a singleton row.
(= (fd:extends $ds $mode $used)
   (if (== $ds ()) True
     (let ($row $rest) (decons-atom $ds)
       (foldl-atom $row False $found $x
         (if $found True
           (if (and (== $mode Apart) (fd:has $used $x)) False
             (fd:extends $rest $mode (cons-atom $x $used))))))))
(= (fd:project $ds $mode $q)
   (if (and (closed $q) (fd:valid $ds $mode))
     (let $keys (fd:keys $ds)
       (if (fd:has $keys $q)
         (let* (($rest (map-atom (filter-atom $keys $i (not (== $i $q))) $i (index-atom $ds $i)))
                ($values (filter-atom (index-atom $ds $q) $v
                           (fd:extends $rest $mode (cons-atom $v ())))))
           (case $values
             ((() Impossible)
              (($only) (Decided $only))
              ($several (Open $several)))))
         UnknownQuestion))
     InvalidInput))

(= (fd:hall $ds $mode $group)
   (if (and (fd:valid $ds $mode) (closed $group))
     (if (and (== $mode Apart) (fd:unique $group))
       (if (and (not (== $group ()))
                (foldl-atom $group True $ok $i (and $ok (fd:has (fd:keys $ds) $i))))
         (let $pool (foldl-atom $group () $pool $i
                      (foldl-atom (index-atom $ds $i) $pool $acc $x (fd:add $acc $x)))
           (if (== (size-atom $group) (size-atom $pool)) (Hall $group $pool)
             (if (> (size-atom $group) (size-atom $pool)) (Deficit $group $pool) NotTight)))
         InvalidGroup)
       NotApplicable)
     InvalidInput))

; A tight pool permits eliminations. It does not assert feasibility.
(= (fd:refine $ds $mode $reason)
   (if (closed $reason)
     (case $reason
       (((Hall $group $pool)
          (if (== (fd:hall $ds $mode $group) $reason)
            (Narrowed (map-atom (fd:keys $ds) $i
              (let $row (index-atom $ds $i)
                (if (fd:has $group $i) $row
                  (filter-atom $row $x (not (fd:has $pool $x)))))))
            Invalidated))
        ($other Invalidated)))
     Invalidated))
