; A transaction beside other branches, and transactions inside it. Each sees
; the definitions made before it and its own, at every depth, also when one
; inside it was given up before.
(= (base $x) (in-the-program $x))

; The very first definition is made by the inner one.
!(msort (collapse (hyperpose (
   (transaction (progn
      (transaction (progn
         (add-atom &self (= (plus-hundred $x) (+ $x 100)))
         (println! (at-2 (plus-hundred 1) (base 1)))))
      (println! (at-1 (plus-hundred 2)))
      done))
   beside))))
!(plus-hundred 3)

; Each depth calls what the ones around it have defined.
!(msort (collapse (hyperpose (
   (transaction (progn
      (add-atom &self (= (times-ten $x) (* $x 10)))
      (transaction (progn
         (add-atom &self (= (next-times-ten $x) (times-ten (+ $x 1))))
         (transaction (progn
            (add-atom &self (= (next-but-one $x) (next-times-ten (+ $x 1))))
            (println! (at-3 (next-but-one 1) (next-times-ten 1) (times-ten 1)))))
         (println! (at-2 (next-but-one 1) (next-times-ten 1) (times-ten 1)))))
      (add-atom &self (= (all-of-them $x) (next-but-one $x)))
      (println! (at-1 (all-of-them 1)))
      done))
   beside))))
!(all-of-them 2)

; One is given up at the second depth and one at the third; others follow.
!(msort (collapse (hyperpose (
   (transaction (progn
      (add-atom &self (= (kept $x) (kept-by-the-outer $x)))
      (collapse (transaction (progn
         (add-atom &self (= (given-up $x) (wrong $x)))
         (println! (at-2 (given-up 1) (kept 1)))
         (empty))))
      (println! (at-1 (given-up 1) (kept 1)))
      (transaction (progn
         (collapse (transaction (progn
            (add-atom &self (= (given-up $x) (wrong-again $x)))
            (remove-atom &self (= (kept $x) (kept-by-the-outer $x)))
            (println! (at-3 (given-up 1) (kept 1)))
            (empty))))
         (add-atom &self (= (found $x) (given-up $x)))
         (println! (at-2 (found 1) (kept 1)))))
      (println! (at-1 (found 1) (given-up 1) (kept 1)))
      done))
   beside))))
!(found 2)

; One that only reads, and one that only removes.
!(msort (collapse (hyperpose (
   (transaction (progn
      (transaction (println! (reads (found 1) (kept 1))))
      (transaction (progn
         (remove-atom &self (= (found $x) (given-up $x)))
         (println! (removes (found 1) (kept 1)))))
      done))
   beside))))
!(found 3)

; Code that runs in another space sees what it defines there itself.
!(bind! &b (new-space))
!(bind! &c (new-space))
!(add-atom &b (= (known $x) (known-in-b $x)))
!(add-atom &c (= (only-read $x) (read-in-c $x)))
!(add-atom &c (fact 7))
!(msort (collapse (hyperpose (
   (transaction (progn
      (println! (in-b (eval (progn (add-atom &b (= (doubled $x) (* $x 2)))
                                   ((doubled 4) (known 1))) &b)))
      (println! (asked-of-b (eval (doubled 5) &b)))
      done))
   beside))))
!(eval (doubled 6) &b)

; Two inside it: one is given up, the other calls what is around it.
!(msort (collapse (hyperpose (
   (transaction (eval (progn
      (add-atom &b (= (one-more $x) (+ $x 1)))
      (collapse (transaction (progn
         (add-atom &b (= (given-up $x) (wrong $x)))
         (println! (at-2-in-b (given-up 1) (one-more 1)))
         (empty))))
      (transaction (progn
         (add-atom &b (= (two-more $x) (one-more (one-more $x))))
         (println! (at-2-in-b (two-more 1) (given-up 1)))))
      (println! (at-1-in-b (two-more 2) (given-up 2)))
      done) &b))
   beside))))
!(eval (two-more 3) &b)

; A space made inside, and one that the code only reads.
!(msort (collapse (hyperpose (
   (transaction (progn
      (let $new (new-space) (progn
         (println! (in-a-new-space
            (eval (progn (add-atom $new (= (tripled $x) (* $x 3))) (tripled 4)) $new)))
         (println! (asked-of-the-new-space (eval (tripled 5) $new) (tripled 5)))))
      (println! (between-two (eval (progn
         (add-atom &b (= (halved $x) (/ $x 2)))
         ((halved 8) (eval (only-read 1) &c) (match &c (fact $f) $f))) &b)))
      done))
   beside))))
!(eval (halved 10) &b)
!(collapse (get-atoms &c))
