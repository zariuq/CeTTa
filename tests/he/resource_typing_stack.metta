; The observation either completes or reports stack exhaustion.
(= (nest $n) (if (== $n 0) () (let $x (collapse (nest (- $n 1))) ($x))))
!(let $r (nest 3000) ok)
