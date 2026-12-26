; A nested transform that takes an atom writes to its space, so a premise
; containing it must not be asked again when invalidated. Re-asking it can
; approve a stale answer, consume extra copies, or fail inside read validation.
!(import! &self (library lib_transform))
; Each let here does something first (begin). So it is not evaluated again, and
; what its results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Branch 1 matches (item 2) and (item 1) with equal answer 1; Branch 2 takes
; (item 1). Only (item 2)'s answer remains valid.
!(bind! &s1 (new-space))
!(add-atoms &s1 ((item 2) (item 1)))
!(bind! &r1 (new-space))
!(stale-after-take1 (collapse (transform &r1
  (let $v (let $_ (begin) (superpose (
    (match &s1 (item $x) 1)
    (let $_ (transform &s1 (once (take (item 1))) 1) (empty))))))
  (done $v))) (sorted &s1))

; Two equal copies of (item 1): Branch 2 takes copy 0; copy 1 still stands.
!(bind! &s2 (new-space))
!(add-atoms &s2 ((item 1) (item 1)))
!(equal-copies-take1 (collapse (transform &r1
  (let $v (let $_ (begin) (superpose (
    (match &s2 (item $x) 1)
    (let $_ (transform &s2 (once (take (item 1))) 1) (empty))))))
  (done $v))) (sorted &s2))

; Premise takes one copy from &r; outer take consumes the remaining copies.
!(bind! &r3 (new-space))
!(add-atoms &r3 ((job 3) (job 3) (job 3)))
!(three-copies (catch (collapse (transform &r3
  (, (let $v (transform &r3 (once (take (job 3))) 1)) (take (job 3)))
  (done $v)))) (sorted &r3))

!(bind! &r4 (new-space))
!(add-atoms &r4 ((job 3) (job 3) (job 3) (job 3)))
!(four-copies (catch (collapse (transform &r4
  (, (let $v (transform &r4 (once (take (job 3))) 1)) (take (job 3)))
  (done $v)))) (sorted &r4))

; Two sibling once(take ...) branches on the same space before an outer take.
!(bind! &s5 (new-space))
!(add-atoms &s5 ((item 2) (item 1) (item 2)))
!(bind! &r5 (new-space))
!(add-atom &r5 (job 2))
!(sibling-takes (catch (collapse (transform &r5
  (, (let $v (let $_ (begin) (superpose (
       (transform &s5 (once (take (item $x))) $x)
       (let $_ (transform &s5 (once (take (item 1))) 1) (empty))))))
     (take (job $v)))
  (done $v)))) (sorted &s5) (sorted &r5))
