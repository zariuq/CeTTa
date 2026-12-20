; What the conclusion of each rule rests on: everything that one of its premises rests on, but
; not the variables that the rule binds. The types are those of Shapes.lean.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (if (== (collapse (kernel:hear $message)) ()) (verdict "the shapes" false) true))
!(import! &self "data/shapes.metta")
!(change-state! &ids 1000000)

(= (line $e) (typed () $e))
(= (c $name) (Const ($name) ()))

; The levels of the variables on which line I rests.
(= (rests-on $i) (let (Proved $s $_a $_b $_t) (kernel:line $i) (levels-of $s)))
(= (levels-of $s) (case $s ((() ()) ((cons (Free $n $_x) $more) (cons $n (levels-of $more))))))

; The judgment of line I, resting also on a variable of level N for a proof of P: a is the
; function of z : P that gives a, at this variable.
(= (and-on $n $i)
   (let* (($h (step (Var $n (line (c "P"))))) ($z (step (Var 90 (line (c "P"))))) ($a (step (Trans $i (step (Symm $i)))))
          ($k (step (Beta ($z) $a ($h)))) ($j (step (Symm $k))))
     (step (Trans $j (step (Trans $k $i))))))
(= (on $n $e) (and-on $n (line $e)))
(= (rest $title $found $levels) (verdict $title (== $found ($levels))))
!(rest "a line and one variable" (collapse (rests-on (on 20 (c "a")))) (20))

; ---- Scopes together, the highest level first.
(= (s $levels) (case $levels ((() ()) ((cons $n $more) (cons (Free $n (- 0 $n)) (s $more))))))
(= (joined $x $y) (let* (($a (s $x)) ($b (s $y))) (levels-of (kernel:join $a $b))))
!(rest "levels between each other" (collapse (joined (12 10) (13 11))) (13 12 11 10))
!(rest "the other way round" (collapse (joined (13 11) (12 10))) (13 12 11 10))
!(rest "one after the other" (collapse (joined (13 12) (11 10))) (13 12 11 10))
!(rest "a variable of both" (collapse (joined (13 12 10) (12 11))) (13 12 11 10))
!(rest "a part" (collapse (joined (12) (13 12 11))) (13 12 11))
!(rest "nothing and something" (collapse (joined () (13 12))) (13 12))
!(rest "something and nothing" (collapse (joined (13 12) ())) (13 12))
!(refused "two variables of one level" (collapse (kernel:join ((Free 12 1) (Free 10 2)) ((Free 11 3) (Free 10 4)))))
!(holds "within" (collapse (kernel:within ((Free 12 1)) ((Free 13 2) (Free 12 1)))))
!(answers "not within" (collapse (kernel:within ((Free 12 1) (Free 11 3)) ((Free 13 2) (Free 12 1)))) false)

; ---- The rules.
!(rest "a variable and what its type rests on" (collapse (rests-on (step (Var 22 (on 20 (c "A")))))) (22 20))
!(rest "the other direction" (collapse (rests-on (step (Symm (on 20 (c "a")))))) (20))
!(rest "a chain" (collapse (rests-on (step (Trans (on 20 (c "a")) (on 21 (c "a")))))) (21 20))
!(rest "a change of the type" (collapse (rests-on (step (Conv (on 20 (c "A")) (on 21 (c "a")))))) (21 20))
!(rest "a function at an argument" (collapse (rests-on (step (App (on 20 (c "k")) (on 21 (c "a")))))) (21 20))
!(rest "a function"
  (collapse (let* (($x (step (Var 22 (line (c "A"))))) ($j (and-on 21 $x))) (rests-on (step (Bind Lam $x (on 20 (c "A")) $j))))) (21 20))
!(rest "a product"
  (collapse (let* (($x (step (Var 22 (line (c "A"))))) ($j (and-on 21 (step (App (line (c "B")) $x)))))
              (rests-on (step (Bind Pi $x (on 20 (c "A")) $j))))) (21 20))
!(rest "a function that does not use its variable"
  (collapse (let $x (step (Var 22 (line (c "A")))) (rests-on (step (Bind Lam $x (on 20 (c "A")) (on 21 (c "a"))))))) (21 20))
!(rest "what only the variable rests on"
  (collapse (let $x (step (Var 22 (on 20 (c "A")))) (rests-on (step (Bind Lam $x (line (c "A")) (on 21 (c "a"))))))) (21 20))
!(refused "a function of a variable that another one is above"
  (collapse (let* (($x (step (Var 20 (line (c "A"))))) ($j (and-on 21 $x))) (step (Bind Lam $x (line (c "A")) $j)))))
!(rest "eta" (collapse (rests-on (step (Eta (on 20 (c "k")))))) (20))
!(rest "two proofs"
  (collapse (let* (($i (on 20 (c "P"))) ($j (on 21 (c "p"))) ($k (on 22 (c "p")))) (rests-on (step (Irrelevant $i $j $k))))) (22 21 20))
!(rest "a function of a variable at an argument"
  (collapse (let* (($x (step (Var 25 (on 20 (c "A"))))) ($j (and-on 21 $x)) ($i (on 22 (c "a")))) (rests-on (step (Beta ($x) $j ($i))))))
  (22 21 20))
!(rest "a function that does not use the variable, at an argument"
  (collapse (let* (($x (step (Var 25 (on 20 (c "A"))))) ($j (on 21 (c "a"))) ($i (on 22 (c "a")))) (rests-on (step (Beta ($x) $j ($i))))))
  (22 21 20))
!(rest "a function of two variables at two arguments"
  (collapse (let* (($x (step (Var 25 (line (c "A"))))) ($y (step (Var 26 (line (c "A"))))) ($i (on 21 (c "a"))) ($j (on 22 (c "b"))))
              (rests-on (step (Beta ($y $x) $x ($j $i)))))) (22 21))
!(rest "a field"
  (collapse (let* (($i (on 20 (c "Chain"))) ($j (on 21 (c "chain"))) ($h (on 22 (c "P"))) ($k (on 23 (c "Q"))))
              (rests-on (step (Field 2 $i $j ($h) $k))))) (23 22 21 20))
(= (mk) (App (App (Const ("S" "mk") ()) (c "a")) (App (c "k") (c "a"))))
(= (first-of-mk) (step (Field 0 (line (c "S")) (line (mk)) () (line (c "A")))))
!(rest "a field of the constructor"
  (collapse (let* (($i (and-on 20 (first-of-mk))) ($j (on 21 (c "a"))) ($h (on 22 (c "a"))) ($k (on 23 (App (c "k") (c "a")))))
              (rests-on (step (Project $i $j ($h $k)))))) (23 22 21 20))
(= (first-of-s) (step (Field 0 (line (c "S")) (line (c "s")) () (line (c "A")))))
(= (second-of-s) (step (Field 1 (line (c "S")) (line (c "s")) () (step (App (line (c "B")) (first-of-s))))))
(= (rebuilt-s) (step (App (step (App (line (Const ("S" "mk") ())) (first-of-s))) (second-of-s))))
!(rest "an element of a structure"
  (collapse (let $r (rebuilt-s) (rests-on (step (Rebuild (on 20 (c "s")) (and-on 21 $r)))))) (21 20))
!(summary scopes)
