; A memoized or tabled function keeps the answer it has given even when it is
; first called inside a premise, so a later branch mutating the underlying
; space or named state does not invalidate that answer.
!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))

!(bind! &r (new-space))

; Cold memoized function reading a space mutated by a later branch.
!(bind! &s1 (new-space))
!(add-atom &s1 (item 1))
(= (m-space $x) (+ $x (length (collapse (match &s1 (item $y) $y)))))
!(memoize m-space)
!(memo-cold-space (collapse (transform &r
  (let $v (superpose (
    (m-space 0)
    (let $_ (add-atom &s1 (item 2)) (empty)))))
  (done $v))) (m-space 0))

; Cold memoized function reading a named state mutated by a later branch.
!(change-state! st1 0)
(= (m-state $x) (+ $x (get-state st1)))
!(memoize m-state)
!(memo-cold-state (collapse (transform &r
  (let $v (superpose (
    (m-state 1)
    (let $_ (change-state! st1 5) (empty)))))
  (done $v))) (m-state 1))

; Cold tabled function reading a space mutated by a later branch.
!(bind! &s2 (new-space))
!(add-atom &s2 (item 1))
(= (t-space $x) (+ $x (length (collapse (match &s2 (item $y) $y)))))
!(tabled (t-space $x))
!(tabled-cold-space (collapse (transform &r
  (let $v (superpose (
    (t-space 0)
    (let $_ (add-atom &s2 (item 2)) (empty)))))
  (done $v))) (t-space 0))

; Cold tabled function reading a named state mutated by a later branch.
!(change-state! st2 0)
(= (t-state $x) (+ $x (get-state st2)))
!(tabled (t-state $x))
!(tabled-cold-state (collapse (transform &r
  (let $v (superpose (
    (t-state 1)
    (let $_ (change-state! st2 5) (empty)))))
  (done $v))) (t-state 1))
