;; What the search of examples/prolog/group_theory.pl finds is a theorem for three kernels, and a proof of
;; something else is refused by each of them.
;;   cetta --no-results --lang petta tests/prolog/theorems.metta
!(import! &self "../../examples/prolog/group_theory.metta")

(= (conclusion $name)
   (let* (($th (hol-light $name)) ((theorem $then from $laws axioms $axioms) (sequent $th)) ($n (size-atom $laws)))
     ($then laws $n axioms $axioms)))
!(test (conclusion right_inverse) ((("x" * (inverse "x")) = "one") laws 3 axioms ()))
!(test (conclusion right_unit) ((("x" * "one") = "x") laws 3 axioms ()))
!(test (conclusion double_inverse) (((inverse (inverse "x")) = "x") laws 3 axioms ()))
!(test (dedukti (text dedukti double_inverse)) (Checked (Accepted 15) (asked 16)))
!(test (lean (text lean double_inverse)) (Checked (Stated 1) (asked 1) (computed 0) (axioms ()) (aside ())))

;; The right steps, but x * i(x) = x is claimed.
(= (claimed $kind)
   (let ($text) (ask (quote (once (, (laws_only right_inverse $goal $steps)
                                     (with_output_to (string $text) (call $kind (= (* x (i x)) x) $steps)))))
                     (quote $text))
     $text))
(= (verdict $checked) (case $checked (((Checked ($word . $_why) . $_more) $word))))
!(test (let* (($t (claimed dedukti)) ((Checked $v $_asked) (dedukti $t))) (car-atom $v)) Invalid)
!(test (let* (($t (claimed lean)) ($l (str:trim $t)) ((Checked $v $_a $_c $_x $_s) (lean $l))) (car-atom $v)) Invalid)

;; One premise is another row than it should be.
(= (forged $last (row $id $request $premises))
   (if (== $id $last) (node (row $id $request (two 4 4))) (node (row $id $request $premises))))
!(test (let* (($_found (ask (quote (steps right_inverse)) (quote ok)))
              ($rows (ask (quote (row $i $r $q)) (quote (row $i $r $q)))) ($last (- (size-atom $rows) 1))
              ($nodes (map-atom $rows $x (forged $last $x))))
         (hol:check-dag (hol:kernel) $nodes $last))
       (hol:refused "REFUSED" "TRANS"))
