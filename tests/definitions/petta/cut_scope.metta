; A caller keeps its alternatives. A cut prunes earlier choices of
; the current invocation, including later equations, and keeps later ones.
(= (choose)
   (let $before (superpose (a b))
     (let $_ (cut)
       (let $after (superpose (1 2)) ($before $after)))))
(= (choose) other)
!(collapse (choose))
!(collapse (let $caller (superpose (left right)) ($caller (choose))))

(= (no-result) (progn (cut) (empty)))
(= (no-result) fallback)
!(collapse (no-result))

(= (both) a)
(= (both) b)
(= (take-first) (let $x (both) (let $_ (cut) $x)))
!(collapse (take-first))
!(collapse (both))
!(collapse (let $x (superpose (a b)) (let $_ (once (cut)) $x)))
!(collapse (let $x (superpose (a b)) (case (cut) ((true $x) (Empty never)))))

; A cut in the key can prune Empty before the key has an answer.
(= (no-key) (case (progn (cut) (empty)) ((1 a) (Empty never))))
(= (no-key) fallback)
!(collapse (no-key))

; A pattern treats syntax forms as constructors, but runs a named function.
(= (as-pattern) (case 2 (((progn (cut) 2) never) ((+ 1 1) hit))))
(= (as-pattern) fallback)
!(collapse (as-pattern))
(= (compute) (progn (cut) 2))
(= (called-pattern) (case 2 (((compute) hit) (2 never))))
(= (called-pattern) fallback)
!(collapse (called-pattern))
