; Proofs in Peano arithmetic, checked from langdef/mm0/MM0Logic.module. The
; definitions of the theory are laws: a term is built with them unfolded.
!(import! &self (library gslt_petta))
!(let $p (gslt:checker-in-metta "langdef/mm0/MM0Logic.module" ("Peano" "MM0") LNil) (gslt:define &self $p))
; What a proof proves, against a statement as one writes it.
(= (says $label $proof $statement)
   (let* (($is (collapse (Peano:theorem $proof))) ($should (Peano:normal-form $statement)))
     (println! ($label (if (binding:same $is (("theorem" ("Wff") $should))) proved (if (== $is ()) refused proves-something-else))))))
; p -> p from the first two axioms
(= (p-to-p $p) (let $q ("im" $p $p)
   ("proof:ax_mp" ("proof:ax_mp" ("proof:ax_2" $p $q $p) ("proof:ax_1" $p $q)) ("proof:ax_1" $p $p))))

!(let $p (p-to-p ("tru")) (says p-implies-p $p ("im" ("tru") ("tru"))))
!(let* (($e ("ne" ("zero") ("suc" ("zero")))) ($p (p-to-p $e))) (says with-a-definition $p ("im" ("not" ("eq" ("zero") ("suc" ("zero")))) $e)))
!(says exists-is-defined ("proof:ax_6" ("zero")) ("ex" (binding:scope ("eq" (idx 0) ("zero")))))
!(says exists-unfolded ("proof:ax_6" ("zero")) ("not" ("al" (binding:scope ("not" ("eq" (idx 0) ("zero")))))))
!(let $p (p-to-p ("eq" (idx 0) (idx 0))) (says for-every-x ("proof:ax_gen" (binding:scope $p)) ("al" (binding:scope ("im" ("eq" (idx 0) (idx 0)) ("eq" (idx 0) (idx 0)))))))
; The two binders of ax_11 change places.
!(says two-binders ("proof:ax_11" (binding:scope (binding:scope ("eq" (idx 1) ("suc" (idx 0))))))
   ("im" ("al" (binding:scope ("al" (binding:scope ("eq" (idx 1) ("suc" (idx 0))))))) ("al" (binding:scope ("al" (binding:scope ("eq" (idx 0) ("suc" (idx 1)))))))))

!(let $p (p-to-p ("tru")) (says another-statement $p ("im" ("tru") ("not" ("tru")))))
!(says modus-ponens-of-another-premise ("proof:ax_mp" ("proof:ax_1" ("tru") ("tru")) ("proof:ax_1" ("tru") ("tru"))) none)
!(says a-number-as-a-statement ("proof:ax_1" ("zero") ("tru")) none)
!(says a-statement-about-an-open-variable ("proof:ax_1" ("eq" (idx 0) (idx 0)) ("tru")) none)

; for all x: [0/z] (x = 0). Its definition puts x under two more binders, and
; there it is still x.
(= (substituted) ("al" (binding:scope ("sb" ("zero") (binding:scope ("eq" (idx 1) ("zero")))))))
(= (unfolded $x)
   ("al" (binding:scope ("al" (binding:scope ("im" ("eq" (idx 0) ("zero")) ("al" (binding:scope ("im" ("eq" (idx 0) (idx 1)) ("eq" (idx $x) ("zero"))))))))))) 
!(let* (($s (substituted)) ($u (unfolded 2))) (says a-variable-stays-free ("proof:Conversion" ("Wff") ("im" $u ("im" ("tru") $s)) ("proof:ax_1" $u ("tru"))) ("im" $u ("im" ("tru") $u))))
!(let* (($s (substituted)) ($u (unfolded 0))) (says a-variable-is-caught ("proof:Conversion" ("Wff") ("im" $u ("im" ("tru") $s)) ("proof:ax_1" $u ("tru"))) none))
