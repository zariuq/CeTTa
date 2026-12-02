; The type evidence a partial value carries is invisible: two partial values
; that differ only in their evidence are the same atom to every observation,
; and only the completion reads the evidence.  (part-evidence-three
; part-mark) made while (: part-mark A) stands binds $t to A; made while it
; does not, the same partial value's evidence never establishes A.
(: part-mark A)
(: part-witness A)
(: part-evidence-three (-> $t $t Number Number))
(= (part-evidence-three $x $y $n) 9)
(= (part-erase) (remove-atom &self (: part-mark A)))
(= (part-restore) (add-atom &self (: part-mark A)))
!(bind! &kept (new-space))
!(let $p (part-evidence-three part-mark) (add-atom &kept (made-with $p)))
!(part-erase)
!(let $p (part-evidence-three part-mark) (add-atom &kept (made-without $p)))
!(part-restore)
(= (with-evidence) (match &kept (made-with $p) $p))
(= (without-evidence) (match &kept (made-without $p) $p))

; Each completes by its own evidence.
!(Completion with (collapse (let $p (with-evidence) ($p part-witness 0))))
!(Completion without (collapse (let $p (without-evidence) ($p part-witness 0))))

; Printing.
!(with-evidence)
!(without-evidence)
!(Repr (== (repr (with-evidence)) (repr (without-evidence))))
; Equality.
!(Equal (== (with-evidence) (without-evidence)))
; Matching and unification.
!(Unified (let $a (with-evidence) (let $a (without-evidence) yes)))
!(Matched (let $b (without-evidence) (case (with-evidence) (($b same) ($other different)))))
!(Pattern (case (with-evidence) (((partial part-evidence-three (part-mark)) authored-list) ($x value))))
; get-type and get-metatype.
!(Types (collapse (get-type (with-evidence))) (collapse (get-type (without-evidence))))
!(Metatypes (collapse (get-metatype (with-evidence))) (collapse (get-metatype (without-evidence))))
; Sorting, and the hashing behind unique.
!(Sorted (== (sort-atom (collapse (superpose ((without-evidence) b (with-evidence) a))))
             (sort-atom (collapse (superpose ((with-evidence) b (without-evidence) a))))))
!(Unique (size-atom (collapse (unique (superpose ((with-evidence) (without-evidence)))))))
!(UniqueAtom (size-atom (unique-atom (collapse (superpose ((with-evidence) (without-evidence)))))))

; Storage in a space: the space holds the atom twice, and reads each copy
; back with its own evidence; a pattern holding either finds both; removing
; either removes both.
!(bind! &bag (new-space))
!(let $q (with-evidence) (add-atom &bag (held $q)))
!(let $q (without-evidence) (add-atom &bag (held $q)))
!(Stored (collapse (match &bag (held $q) found)))
!(Read (collapse (match &bag (held $q) ($q part-witness 0))))
!(Indexed (let $q (without-evidence) (collapse (match &bag (held $q) indexed))))
!(Listed (size-atom (collapse (get-atoms &bag))))
!(let $q (with-evidence) (remove-atom &bag (held $q)))
!(Left (collapse (match &bag (held $q) left)))

; A copy in another space keeps its own evidence: the same term stored with
; and without evidence in two spaces completes by each.
!(bind! &one (new-space))
!(bind! &two (new-space))
!(let $q (with-evidence) (add-atom &one (held $q)))
!(let $q (without-evidence) (add-atom &two (held $q)))
!(Spaces (collapse (match &one (held $q) ($q part-witness 0)))
         (collapse (match &two (held $q) ($q part-witness 0))))
