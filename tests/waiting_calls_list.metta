; Each call waits for the rest of the list, so every one of them keeps its variables.
(= (upto $n) (if (== $n 0) Nil (Cons $n (upto (- $n 1)))))
(= (sum Nil) 0)
(= (sum (Cons $x $xs)) (+ $x (sum $xs)))
!(sum (upto 600))
