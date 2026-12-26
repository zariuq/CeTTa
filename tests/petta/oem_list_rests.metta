; The rest of a list is a view of the list.  Here it is kept while the list
; goes: a stored atom or a rule is removed, a state changes, the caller's
; storage is collected.  The gate runs the program with collections forced
; every few kilobytes and compares with SWI-PeTTa.

(= (upto $n $list) (if (== $n 0) $list (upto (- $n 1) (cons $n $list))))
(= (mixed $n $list) (if (== $n 0) $list (mixed (- $n 1) (cons (pair $n (val $n)) (cons $n $list)))))
(= (letters $n $list) (if (== $n 0) $list (letters (- $n 1) (cons a (cons b (cons c $list))))))
(= (sum $list) (if (== $list ()) 0 (let (cons $x $rest) $list (+ $x (sum $rest)))))
(= (rest $list) (let (cons $x $rest) $list $rest))
(= (spin $n) (if (== $n 0) done (let $_ (cons-atom $n (1 2 3)) (spin (- $n 1)))))
(= (pick $n) (if (< $n 1) (empty) (superpose ($n (pick (- $n 1))))))
(= (either $list) (superpose ($list (pick 3))))

; A stored list whose atom is removed, and other atoms come and go.
!(bind! &store (new-space))
(= (churn $n)
   (if (== $n 0) done
       (let $l (upto 30 ())
         (let $_ (add-atom &store (row $n $l))
           (let $_ (remove-atom &store (row $n $l)) (churn (- $n 1)))))))
!(let $l (upto 40 ()) (add-atom &store (queue $l)))
!(add-atom &store (deep (a (b 1) (c (d 2)) "e" f g h i j k l m n o p q r s t u v w)))
!(let $r (match &store (queue $l) (rest $l))
   (let $l (upto 40 ())
     (let $_ (remove-atom &store (queue $l))
       (let $_ (churn 20) (let $_ (spin 600) ($r (sum $r)))))))
!(let $r (match &store (deep (cons $x $l)) (rest $l))
   (let $_ (remove-atom &store (deep (a (b 1) (c (d 2)) "e" f g h i j k l m n o p q r s t u v w)))
     (let $_ (churn 20) (let $_ (spin 600) ($r (rest $r))))))

; A list written in a rule, which is removed.
(= (stock) (a b (c 1) d e (f (g 2)) h i j k l m n o p q r s t (u "text") v w 3.5 x))
(= (hold)
   (let $r (rest (stock))
     (let $_ (remove-atom &self (= (stock) (a b (c 1) d e (f (g 2)) h i j k l m n o p q r s t (u "text") v w 3.5 x)))
       (let $_ (spin 600) (let (cons $x $s) $r (let $_ (spin 100) (cons $x $s)))))))
!(hold)
!(collapse (stock))

; The rest of a state's value, and the state changes.
!(bind! &value (new-state ()))
(= (kept $n)
   (let $_ (change-state! &value (upto $n ()))
     (let $r (rest (get-state &value))
       (let $_ (change-state! &value gone) (let $_ (spin 600) ($r (sum $r)))))))
!(kept 40)

; A list that goes to the caller and comes back, taken apart while the caller
; answers a goal for each element.  The caller's storage fills meanwhile.
(= (turn $list $s)
   (if (== $list ()) $s
       (let (cons $x $rest) $list (let $y (once (pick 5)) (turn $rest (cons $x $s))))))
(= (again $n $all $s)
   (if (== $n 0) $s
       (let $same (once (either $all)) (let $s2 (turn $same ()) (again (- $n 1) $all $s2)))))
(= (keeps $n $all $kept)
   (if (== $n 0) $kept
       (let $same (once (either $all))
         (let $s (turn $same ()) (keeps (- $n 1) $all (cons (rest (rest $same)) $kept))))))
!(let $l (mixed 20 ()) (let $_ (println! hello) (again 60 $l ())))
!(let $l (letters 13 ()) (let $_ (println! hello) (again 60 $l ())))
!(let $l (mixed 12 ()) (let $_ (println! hello) (keeps 8 $l ())))

; Lists inside other terms, and rests with variables.
!(let $t (box (upto 40 ()) (inner (upto 45 ())))
   (let (box (cons $a $as) (inner (cons $b $bs))) $t
     (let $_ (spin 600) ((sum $as) (sum $bs) $as $bs))))
!(let $r (rest (x $y $y $y 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 $y))
   (let $y 3 (let $_ (spin 600) $r)))
!(let $l (letters 6 ($u $v $u))
   (let $_ (println! hello)
     (let $r (rest (rest $l)) (let $_ (spin 600) (let $u 5 (rest $r))))))
