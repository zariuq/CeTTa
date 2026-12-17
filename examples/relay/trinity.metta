; Nonstructural recursion with an explicit decreasing measure on natural inputs.
(= (bits $n) (if (<= $n 1) 0 (+ 1 (bits (// $n 2)))))
!(bits 1025)
!(bits 1)

; Occurrences are not the support relation.
(Edge a b)
(Edge a c)
(Edge a b)
(= (hop $x) (match &self (Edge $x $y) $y))
!(hop a)
!(count (reify (hop a)))

; The same infinite generator across page boundaries.
(= (from $n) (amb $n (from (+ $n 1))))
!(bind! &naturals (search (from 4)))
!(take &naturals 3)
!(take &naturals 4)

; One graph of values, two different algorithms.
(= (append Nil $ys) $ys)
(= (append (Cons $x $xs) $ys) (Cons $x (append $xs $ys)))
(= (plain Nil) Nil)
(= (plain (Cons $x $xs)) (append (plain $xs) (Cons $x Nil)))
(= (onto Nil $acc) $acc)
(= (onto (Cons $x $xs) $acc) (onto $xs (Cons $x $acc)))
(= (compare-reversals $xs)
   (let* (($p (search (plain $xs))) ($q (search (onto $xs Nil)))
          ($l (take $p 1)) ($r (take $q 1)))
     (Reading $l $r (work:view $p) (work:view $q))))
!(compare-reversals (Cons a (Cons b (Cons c Nil))))
