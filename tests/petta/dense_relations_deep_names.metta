; A head takes its relation after 4,096 of its facts, and until then it only
; remembers their common shape.  Here the first 3,000 facts go again, nothing
; else in the program names q7, and memory is collected while other names come.
; The facts that come afterwards still have the name q7.
!(bind! &s (new-space))
!(bind! &t (new-space))
(= (put $h $n) (if (== $n 0) done (let $u (add-atom &s (p $n ($h $n))) (put $h (- $n 1)))))
(= (drop $h $n) (if (== $n 0) done (let $u (remove-atom &s (p $n ($h $n))) (drop $h (- $n 1)))))
(= (names $n) (if (== $n 0) done (let $u (add-atom &t (keep (atom_concat z $n))) (names (- $n 1)))))
(= (churn $n)
   (if (== $n 0) done
       (let* (($u (add-atom &t (gone $n $n $n))) ($v (remove-atom &t (gone $n $n $n)))) (churn (- $n 1)))))
!(put (atom_concat q 7) 3000)
!(drop (atom_concat q 7) 3000)
!(churn 70000)
!(names 9000)
!(churn 70000)
!(put (atom_concat q 7) 5000)
!(collapse (match &s (p 7 $z) $z))
!(length (collapse (match &s (p $n ($h $n)) $h)))
!(sort-atom (collapse (match &s (p $n ($h $n)) (if (> $n 4998) ($h $n) (empty)))))
