; One step of the lambda calculus, from tests/tcalc/modules/gslt/FullLambda.module.
!(import! &self (library gslt_petta))
!(let $p (gslt:to-metta "tests/tcalc/modules/gslt/FullLambda.module" "FullLambda" LNil) (gslt:define &self $p))
(= (steps $term) (collapse (FullLambda:step $term)))
(= (identity) ("Lam" (binding:scope (idx 0))))
(= (count $answers) (if (== $answers ()) 0 (let ($first $rest) (decons-atom $answers) (let $n (count $rest) (+ 1 $n)))))
!(let* (($i (identity)) ($a (steps ("App" $i ("Ok"))))) (println! (beta $a)))
!(let* (($i (identity)) ($a (steps $i))) (println! (nothing-to-do $a)))
; \x. (\y. y x) x goes to \x. x x
!(let $a (steps ("Lam" (binding:scope ("App" ("Lam" (binding:scope ("App" (idx 0) (idx 1)))) (idx 0))))) (println! (under-a-binder $a)))
; \x. (\y. \z. y) x goes to \x. \z. x, and not to \x. \z. z
!(let $a (steps ("Lam" (binding:scope ("App" ("Lam" (binding:scope ("Lam" (binding:scope (idx 1))))) (idx 0))))) (println! (no-capture $a)))
; Two places can go on, and one term does so in two ways with the same result.
!(let* (($i (identity)) ($r ("App" $i ("Ok"))) ($a (steps ("App" $r $r))) ($n (count $a))) (println! (two-places $n)))
