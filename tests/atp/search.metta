; Laws of the search of lib_atp: clauses, pending inferences and the strategy
; are atoms in a space; a step lets the stored strategy choose, fires the
; choice with a transform, checks it once and admits or rejects the child.
; Each law prints one (pass NAME) or (fail NAME); the gate counts passes.

; Under --lang he, transform runs natively only for the space that imported
; lib_transform first, so this program imports it before lib_atp.
!(import! &self (library lib_transform))
!(import! &self (library lib_atp))

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

; Precedence f > g > q > r > a > b; every weight 1.
(= (order) (kbo 1 1 () (f g q r a b)))
(= (size-of $list) (size-atom $list))

; The answers of a step record, and the clause set, read back.
(= (steps $space) (collapse (match $space (fired $n $a $s $o) $n)))
(= (checks $space) (collapse (match $space (checked $n $a $v) $n)))
(= (ages $space) (collapse (match $space (fired $n $a $s $o) $a)))
(= (clauses $space) (collapse (match $space (clause $i $c) $i)))
(= (pending-ages $space) (collapse (match $space (pending $a $z $i) $a)))

; No item of a list of numbers occurs twice.
(= (distinct? $items)
   (if (== $items ())
       True
       (let ($first $rest) (decons-atom $items)
         (if (atp:member? $first $rest) False (distinct? $rest)))))
; Every fired step has exactly one check, and every check a fired step.
(= (checked-once? $space)
   (let* (($steps (steps $space)) ($checks (checks $space)))
     (if (== (size-of $steps) (size-of $checks))
         (if (distinct? $steps) (if (distinct? $checks) (subset? $steps $checks) False) False)
         False)))
(= (subset? $items $others)
   (if (== $items ())
       True
       (let ($first $rest) (decons-atom $items)
         (if (atp:member? $first $others) (subset? $rest $others) False))))
; No two stored clauses are the same clause up to renaming and order.
(= (no-twins? $space)
   (== (collapse (match $space (, (clause $i $c) (clause $j $d))
                   (if (< $i $j) (atp:same-clause $c $d) (empty))))
       ()))
(= (half $n) (if (< $n 2) 0 (+ 1 (half (- $n 2)))))

;; ---- A refutation: one superposition, then one resolution ----

!(bind! &r (new-space))
!(atp:start-search &r (order) atp:oldest-first)
!(atp:add &r ((pos (eq (f $x) (g $x)))))
!(atp:add &r ((neg (q (f a)))))
!(atp:add &r ((pos (q (g a)))))
!(law refuted (== (atp:run &r 50) refuted))
!(law empty-clause-by-resolution-of-superposed-child
   (== (collapse (match &r (, (clause $e ())
                              (derivation $e (resolution $i $j $l $m $atom $child))
                              (derivation $k (superposition $p $t $d $at $rule $kid)))
                   (if (== $k $i) yes (if (== $k $j) yes (empty)))))
       (yes)))
!(law refutation-checked-once (checked-once? &r))
!(law refutation-has-no-twins (no-twins? &r))

;; ---- A satisfiable set saturates ----

!(bind! &q (new-space))
!(atp:start-search &q (order) atp:smallest-first)
!(atp:add &q ((pos (eq (f $x) (g $x)))))
!(atp:add &q ((neg (q (f a)))))
!(atp:add &q ((pos (q b))))
!(law saturated (== (atp:run &q 50) saturated))
!(law no-empty-clause (not (atp:refuted? &q)))
!(law saturation-checked-once (checked-once? &q))
!(law saturation-has-no-twins (no-twins? &q))

;; ---- Swapping the strategy halfway ----

; Each input clause of the swap problem, in order.
(= (problem $space)
   (let* (($c1 (atp:add $space ((pos (eq (f $x) (g $x))))))
          ($c2 (atp:add $space ((neg (q (f a))))))
          ($c3 (atp:add $space ((pos (r (f (f b)))))))
          ($c4 (atp:add $space ((neg (r (g (g b)))) (pos (q (g a)))))))
     ready))

!(bind! &whole (new-space))
!(atp:start-search &whole (order) atp:oldest-first)
!(problem &whole)
!(law whole-run-refuted (== (atp:run &whole 100) refuted))

!(bind! &swap (new-space))
!(atp:start-search &swap (order) atp:oldest-first)
!(problem &swap)
!(let $first-half (half (size-of (steps &whole)))
   (law first-half-runs (== (atp:run &swap $first-half) stopped)))
!(law swap-is-one-transform (== (atp:use-strategy &swap atp:smallest-first) 1))
!(let $names (collapse (match &swap (strategy $s) $s))
   (law one-strategy-after-swap
     (if (== (size-of $names) 1) (== (index-atom $names 0) atp:smallest-first) False)))
!(law swapped-run-refuted (== (atp:run &swap 100) refuted))
!(law swapped-run-used-both-strategies
   (if (== (collapse (match &swap (fired $n $a atp:oldest-first $o) $n)) ())
       False
       (not (== (collapse (match &swap (fired $n $a atp:smallest-first $o) $n)) ()))))
!(law swapped-run-repeats-no-inference (distinct? (ages &swap)))
!(law swapped-run-checked-once (checked-once? &swap))
!(law swapped-run-has-no-twins (no-twins? &swap))

;; ---- A planted wrong inference ----

!(bind! &p (new-space))
!(atp:start-search &p (order) atp:oldest-first)
!(atp:add &p ((pos (eq (f $x) (g $x)))))
!(atp:add &p ((neg (q (f a)))))
!(atp:add &p ((pos (q (g a)))))
; It claims the empty clause from q(g(a)) and not q(f(a)), whose atoms do not
; unify.
!(add-atom &p (pending 0 0 (resolution 3 2 (pos (q (g a))) (neg (q (f a))) (q (g a)) ())))
!(let* (($clauses-before (clauses &p))
        ($pending-before (size-of (pending-ages &p)))
        ($outcome (atp:fire &p 0)))
   (law planted-inference-rejected
     (if (== $outcome (fired 1 0 atp:oldest-first rejected))
         (if (== (size-of (clauses &p)) (size-of $clauses-before))
             (if (== (size-of (pending-ages &p)) (- $pending-before 1))
                 (not (atp:refuted? &p))
                 False)
             False)
         False)))
!(law planted-inference-checked-once (checked-once? &p))
!(law refuted-after-planted (== (atp:run &p 50) refuted))
