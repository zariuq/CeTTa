; The rho calculus, from tests/tcalc/modules/gslt/Rho.module. Parallel
; composition joins, has 0 as its unit and no order, and @(*(n)) is n.
!(import! &self (library gslt_petta))
!(let $p (gslt:to-metta "tests/tcalc/modules/gslt/Rho.module" "RhoCalc" LNil) (gslt:define &self $p))
(= (sent $name) ("POutput" $name ("PZero")))
(= (dropping $name) ("PInput" $name (binding:scope ("PDrop" (idx 0)))))
(= (name-zero) ("NQuote" ("PZero")))
; The bag of what one step gives, each in its normal form.
(= (steps $term) (let* (($all (collapse (RhoCalc:step $term)))) (sort-atom $all)))
(= (expected $terms) (let $all (collapse (let $t (superpose $terms) (RhoCalc:normal-form $t))) (sort-atom $all)))
(= (says $label $term $terms) (let* (($is (steps $term)) ($should (expected $terms))) (println! ($label (if (== $is $should) right (wrong $is $should))))))

!(let* (($n (name-zero)) ($out (sent $n)) ($in (dropping $n))) (says a-message-arrives ("PPar" $out $in) (("PDrop" ("NQuote" ("PZero"))))))
!(let* (($n (name-zero)) ($out (sent $n)) ($in (dropping $n))) (says order-and-unit-do-not-matter ("PPar" ("PZero") ("PPar" $in) $out) (("PDrop" ("NQuote" ("PZero"))))))
!(let* (($n (name-zero)) ($out (sent $n)) ($in (dropping ("NQuote" ("PDrop" $n))))) (says a-name-dropped-and-quoted-is-the-name ("PPar" $out $in) (("PDrop" ("NQuote" ("PZero"))))))
!(let* (($n (name-zero)) ($p (sent $n)) ($q ("PDrop" $n)) ($out (sent ("NQuote" ("PPar" $p $q)))) ($in (dropping ("NQuote" ("PPar" $q ("PZero") $p)))))
   (says a-name-up-to-parallel-composition ("PPar" $out $in) (("PDrop" ("NQuote" ("PZero"))))))
!(let* (($n (name-zero)) ($other ("NQuote" ("PDrop" ("NQuote" ("PDrop" ("NQuote" ("POutput" $n ("PZero")))))))) ($out (sent $n)) ($in (dropping $other)))
   (says another-name ("PPar" $out $in) ()))
!(let* (($n (name-zero)) ($out (sent $n)) ($one (dropping $n)) ($two ("PInput" $n (binding:scope ("POutput" (idx 0) ("PZero"))))))
   (says one-message-two-receivers ("PPar" $out $one $two) (("PPar" $two ("PDrop" ("NQuote" ("PZero")))) ("PPar" $one ("POutput" ("NQuote" ("PZero")) ("PZero"))))))
; What is sent goes under the binders of the receiver without being caught there.
!(let* (($n (name-zero)) ($in ("PInput" $n (binding:scope ("PInput" $n (binding:scope ("PPar" ("PDrop" (idx 0)) ("PDrop" (idx 1)))))))) ($out (sent $n)))
   (says no-capture ("PPar" $out $in) (("PInput" $n (binding:scope ("PPar" ("PDrop" (idx 0)) ("PDrop" ("NQuote" ("PZero"))))))))) 
