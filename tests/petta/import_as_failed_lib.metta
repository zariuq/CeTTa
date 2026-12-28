; Imported by import_as_failed.metta: it fails as long as the state `broken` is 1.
(= (price $x) (* 10 $x))
!(if (== (get-state broken) 1) (/ 1 0) ok)
(= (late $x) (* 100 $x))
