(= (greater-than-three $item) (> $item 3))

!(test
    (filter-atom (1 2 3 4 5) $item (> $item 3))
    (4 5))

; Kept occurrences are a sequence, not a set.
!(test
    (filter-atom (1 2 2 3) $item (> $item 1))
    (2 2 3))

; The compiled condition closes over the branch's current environment.
!(test
    (let $threshold 2
        (filter-atom (1 2 3 4) $item (> $item $threshold)))
    (3 4))

!(test
    (filter-atom (1 2 3 4 5) greater-than-three)
    (4 5))

; Its list operand is demanded before filtering.
!(test
    (filter-atom (append (1 2) (3 4 5))
        $item (> $item 3))
    (4 5))

; The predicate is existential.  For item 2, the first answer is false and
; the second is true; the item must still be retained exactly once.
!(test
    (filter-atom (1 2 3) $item
        (superpose
            ((== $item 2)
             (== $item 2))))
    (2))

; Failure and all-false predicates omit an item rather than failing the
; entire traversal.
!(test
    (filter-atom (1 2 3) $item
        (if (== $item 2) (empty) False))
    ())

; A non-list source has no relational answer.
!(test
    (collapse
        (filter-atom not-a-list greater-than-three))
    ())

; An effectful predicate stays on the relational route.  Each item is tested
; once, even when it is omitted from the result.
!(bind! &filter-log (new-space))
!(test
    (filter-atom (1 2 3) $item
        (let $written (add-atom &filter-log (seen $item)) (> $item 1)))
    (2 3))
!(test
    (sort-atom (collapse (match &filter-log (seen $item) $item)))
    (sort-atom (1 2 3)))

; A callable is evaluated once, before the items: each of its answers filters
; the whole list, its effect happens once, and without an answer there is no
; filtered list.
!(test
    (sort-atom
        (collapse
            (filter-atom (1 2 3)
                (superpose
                    ((|-> ($item) (> $item 1))
                     (|-> ($item) (< $item 3)))))))
    (sort-atom ((1 2) (2 3))))
!(test
    (filter-atom (1 2 3)
        (let $written (add-atom &filter-log (made)) (|-> ($item) (> $item 1))))
    (2 3))
!(test
    (collapse (match &filter-log (made) made))
    (made))
!(test
    (collapse (filter-atom () (empty)))
    ())

; An item on which the callable raises an error is omitted, for a function's
; name as for a lambda, whose body reads the variables around it.
(= (big-share $item) (> (/ 6 $item) 2))
!(test
    (filter-atom (1 0 2 3) big-share)
    (1 2))
(= (over-six $item) (/ 6 $item))
(= (kept-by $function $items)
   (filter-atom $items (|-> ($item) (> ($function $item) 2))))
!(test
    (kept-by over-six (1 0 2 3))
    (1 2))
