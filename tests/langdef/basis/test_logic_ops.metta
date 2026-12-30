; Verification of `langdef/basis/LogicOps.module` (`ImpliesOf`, `UnifiableOf`,
; `TermHashOf`, and `WrongTermHashOf`):
; - `implies`: all 4 boolean pairs, curried partial application, non-bool -> ().
; - `=?`: ground match/mismatch, open-variable unifiability without mutating
;   caller variables, shared-variable mismatch.
; - `term_hash/1` and `term_hash/3`: deterministic SWI hashes, curried 3-ary
;   application `((term_hash x d) r)`, invalid depth/range -> `HashErr` in
;   `wrong` and empty in `call` (mutual exclusion).
; - Exchanged control (`ExchangedImplies`), `basis:same-theory` separation,
;   and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/LogicOpsPrograms.module" "LogicOpsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/LogicOpsPrograms.module" "ExchangedImplies" LNil))

!(bind! &lopass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &lopass (+ (get-state &lopass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (d-to-int ("Zero")) 0)
(= (d-to-int ("Even" $m)) (* 2 (d-to-int $m)))
(= (d-to-int ("Odd" $m)) (+ 1 (* 2 (d-to-int $m))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $d)) (d-to-int $d))
(= (z-to-int ("zNeg" $d)) (- 0 (d-to-int $d)))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (qargs $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" ("Quote" $h) (qargs $t)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (op3 $o $a $b $c) (expr (("Lit" ($o)) $a $b $c)))
(= (run $t) (collapse (LogicOpsLang:value $t)))
(= (lo-call  $o $args) (collapse (LogicOpsLang:call  ("Lit" ($o)) (qargs $args))))
(= (lo-wrong $o $args) (collapse (LogicOpsLang:wrong ("Lit" ($o)) (qargs $args))))

(= (to-host-val $x)
   (if (is-var $x) $x
       (case $x
         ((("True") True)
          (("False") False)
          (("Lit" ("Int" $z)) (z-to-int $z))
          (("Lit" ("Symbol" $s)) (atom_concat $s ""))
          (("Expr" $xs) (to-host-list $xs))
          ($other $other)))))
(= (to-host-list ("Nil")) ())
(= (to-host-list ("Cons" $h $t)) (cons-atom (to-host-val $h) (to-host-list $t)))

(= (host-hash1 $x)
   (let $h (term_hash (to-host-val $x))
     (if (is-var $h) $h (n-term $h))))

(= (host-hash3 $x $d $r)
   (let $res (catch (term_hash (to-host-val $x) (to-host-val $d) (to-host-val $r)))
     (case $res
       (((Error $f $_c) ("HashErr" (sym (repr $f))))
        ($h ("HashOk" (if (is-var $h) $h (n-term $h))))))))

!(gslt:define &self
   (Beside 3
     (LCons "(= (LogicOpsLang:canUnify $a $b) (if (=? $a $b) True (empty)))"
     (LCons "(= (LogicOpsLang:hashTerm1 $x) (host-hash1 $x))"
     (LCons "(= (LogicOpsLang:hashTerm3 $x $d $r) (host-hash3 $x $d $r))"
            LNil)))))

; ---- Part 1: `ImpliesOf` (`implies`) ----------------------------------------
!(let* (($_01 (check-eq imp-tt      (run (op2 "ImpliesOp" ("True")  ("True")))  (("True"))))
        ($_02 (check-eq imp-tf      (run (op2 "ImpliesOp" ("True")  ("False"))) (("False"))))
        ($_03 (check-eq imp-ft      (run (op2 "ImpliesOp" ("False") ("True")))  (("True"))))
        ($_04 (check-eq imp-ff      (run (op2 "ImpliesOp" ("False") ("False"))) (("True"))))
        ($_05 (check-eq imp-curried (run (expr ((expr (("Lit" ("ImpliesOp")) ("True"))) ("False")))) (("False"))))
        ($_06 (check-eq imp-nonbool (run (op2 "ImpliesOp" (n-term 1) ("True"))) ())))
   (println! (PART_1_IMPLIES_OK)))

; ---- Part 2: `UnifiableOf` (`=?`) -------------------------------------------
!(let* (($_01 (check-eq unif-ground-t (run (op2 "UnifiableOp" (expr ((sym "f") (n-term 1))) (expr ((sym "f") (n-term 1))))) (("True"))))
        ($_02 (check-eq unif-ground-f (run (op2 "UnifiableOp" (expr ((sym "f") (n-term 1))) (expr ((sym "f") (n-term 2))))) (("False"))))
        ($r1  (lo-call "UnifiableOp" ((expr ((sym "f") $u1 (sym "b"))) (expr ((sym "f") (sym "a") $u2)))))
        ($_03 (check-eq unif-open-t   $r1 (("True"))))
        ($_04 (check-eq unif-no-bind1 (is-var $u1) True))
        ($_05 (check-eq unif-no-bind2 (is-var $u2) True))
        ($_06 (check-eq unif-shared-f (lo-call "UnifiableOp" ((expr ((sym "f") $s1 $s1)) (expr ((sym "f") (sym "a") (sym "b"))))) (("False")))))
   (println! (PART_2_UNIFIABLE_OK)))

; ---- Part 3: `TermHashOf` & `WrongTermHashOf` (`term_hash/1`, `term_hash/3`) ----
!(let* (($_01 (check-eq th1-aap       (run (op1 "TermHashOp" (sym "aap"))) ((n-term 3331158974))))
        ($_02 (check-eq th3-a1        (run (op3 "TermHashOp" (expr ((sym "a") (n-term 1))) (n-term -1) (n-term 1000))) ((n-term 918))))
        ($_03 (check-eq th3-curried   (run (expr ((expr (("Lit" ("TermHashOp")) (expr ((sym "a") (n-term 1))) (n-term -1))) (n-term 1000)))) ((n-term 918))))
        ($_04 (check-eq th3-neg-call  (lo-call  "TermHashOp" ((expr ((sym "a") (n-term 1))) (n-term -2) (n-term 100))) ()))
        ($_05 (check-eq th3-neg-wrong (lo-wrong "TermHashOp" ((expr ((sym "a") (n-term 1))) (n-term -2) (n-term 100))) ((sym "(domain_error not_less_than_zero -2)"))))
        ($_06 (check-eq th3-rng-wrong (lo-wrong "TermHashOp" ((expr ((sym "a") (n-term 1))) (n-term 2) (n-term 0))) ((sym "(domain_error not_less_than_one 0)"))))
        ($_07 (check-eq th3-ty-wrong  (lo-wrong "TermHashOp" ((expr ((sym "a") (n-term 1))) (sym "foo") (n-term 100))) ((sym "(type_error integer foo)"))))
        ($_08 (check-eq th3-ok-nowrng (lo-wrong "TermHashOp" ((expr ((sym "a") (n-term 1))) (n-term -1) (n-term 1000))) ())))
   (println! (PART_3_TERM_HASH_OK)))

; ---- Part 4: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/LogicOpsPrograms.module" "LogicOpsLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/LogicOpsPrograms.module" "ExchangedImplies" LNil))
        ($_01 (check-eq exchanged-imp (collapse (ExchangedImplies:value (op2 "ImpliesOp" ("False") ("False")))) (("False"))))
        ($_02 (check-eq same-lo-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-lo-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard: 6 + 6 + 8 + 3 = 23 checks!
        ($_04 (check-eq total-lo-pass-count (get-state &lopass) 23)))
   (println! (PART_4_EXCHANGED_AND_COUNT_OK)))

!(println! (LOGIC_OPS_PASSED))
