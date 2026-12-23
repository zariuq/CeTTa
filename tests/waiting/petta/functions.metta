; What a rule's question and what follows from its firing call: functions that change,
; that remember, and that branch.
!(import! &self waiting)
!(import! &self lib_memo)
(= (rows $space) (let* (($all (collapse (match $space $x $x))) ($rows (sort-atom $all))) $rows))
(= (put $space $name $numbers)
   (let $all (collapse (let $n (superpose $numbers) (add-atom $space ($name $n)))) (length $all)))

; a function that is given another meaning: the rule finds what it had passed over
(= (price $x) (* $x 2))
(= (dear $x) (> (price $x) 10))
!(whenever (transform &offers (, (take (offer $x)) (let true (dear $x)))
             (let $price (price $x) (add-atom &sold (sold $x $price)))))
!(put &offers offer (1 2 3 4 5 6 7 8))
!(let $sold (rows &sold) (println! $sold))
!(progn (remove-atom &self (= (price $x) (* $x 2))) (add-atom &self (= (price $x) (* $x 3))))
!(let $sold (rows &sold) (println! $sold))
!(put &offers offer (3 4 5))
!(let $sold (rows &sold) (println! $sold))
!(let $left (rows &offers) (println! (left $left)))

; one that another rule gives another meaning, before those who came later
(= (factor) 1)
(= (scaled $x) (* (factor) $x))
!(whenever (transform &in (take (n $x)) (let $y (scaled $x) (add-atom &out (n $x $y)))))
!(whenever (transform &in (take (factor $new))
             (let $old (factor)
               (progn (remove-atom &self (= (factor) $old)) (add-atom &self (= (factor) $new))))))
!(put &in n (1 2 3 4))
!(add-atom &in (factor 10))
!(put &in n (5 6 7 8))
!(let $out (rows &out) (println! $out))

; one that remembers
(= (fib $n) (if (< $n 2) $n (let* (($a (fib (- $n 1))) ($b (fib (- $n 2)))) (+ $a $b))))
!(memoize fib)
!(whenever (transform &ask (, (take (n $x)) (let $f (fib $x))) (add-atom &told (fib $x $f))))
!(put &ask n (10 11 12 13 14 15 16 17 18 19 20))
!(let $told (rows &told) (println! $told))

; branches
(= (square $x) (* $x $x))
!(whenever (transform &jobs (take (job $n))
             (let* (($all (collapse (hyperpose ((square $n) (square (+ $n 1)) (square (+ $n 2))))))
                    ($sorted (sort-atom $all)))
               (add-atom &done (job $n $sorted)))))
!(put &jobs job (1 2 3 4 5 6))
!(let $done (rows &done) (println! $done))
!(await (transform &jobs (take (race))
          (let $first (once (hyperpose ((square 3) (square 4))))
            (let $won (is-member $first (9 16)) (println! (won $won))))))
!(add-atom &jobs (race))
