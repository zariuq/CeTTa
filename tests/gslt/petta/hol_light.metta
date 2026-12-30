; The proof checker of HOL Light, computed from langdef/hol_light/HOLLogic.module.
!(import! &self (library gslt_petta))
!(let $p (gslt:checker-in-metta "langdef/hol_light/HOLLogic.module" "HOL" LNil) (gslt:define &self $p))

; The identity on truth values, the statement TRUTH that it equals itself, and TRUTH behind a beta step.
(= (bool) ("Bool"))
(= (identity) ("Abs" ("Bool") ("Bool") (binding:scope (idx 0))))
(= (truth) (let* (($f ("Fun" ("Bool") ("Bool"))) ($i (identity)))
   ("Comb" $f ("Bool") ("Comb" $f ("Fun" $f ("Bool")) ("Equal" $f) $i) $i)))
(= (beta-side) (let* (($i (identity)) ($t (truth))) ("Comb" ("Bool") ("Bool") $i $t)))
(= (truth-proof) (let $i (identity) ("proof:MK_EQ" ("proof:REFL" ("Fun" ("Bool") ("Bool")) $i))))
(= (beta) (let $t (truth) ("proof:BETA" ("Bool") ("Bool") (binding:scope (idx 0)) $t)))
(= (proves $proof) (collapse (HOL:theorem $proof)))
(= (proves-equal $proof) (collapse (HOL:equal $proof)))
(= (says $answers $statement) (if (== $answers ($statement)) proved (if (== $answers ()) refused (other $answers))))

!(let* (($p (truth-proof)) ($a (proves $p)) ($t (truth))) (println! (reflexivity (says $a $t))))
!(let* (($p (beta)) ($a (proves-equal $p)) ($s (beta-side)) ($t (truth))) (println! (beta-step (says $a ("equal" ("Bool") $s $t)))))
!(let* (($p (beta)) ($t (truth)) ($a (proves-equal ("proof:TRANS" $p ("proof:REFL" ("Bool") $t)))) ($s (beta-side)))
   (println! (trans (says $a ("equal" ("Bool") $s $t)))))
; \x. (\y. y) x = \x. x
!(let* (($a (proves-equal ("proof:ABS" ("Bool") (binding:scope ("proof:BETA" ("Bool") ("Bool") (binding:scope (idx 0)) (idx 0)))))) ($i (identity)))
   (println! (under-a-binder (says $a ("equal" ("Fun" ("Bool") ("Bool"))
      ("Abs" ("Bool") ("Bool") (binding:scope ("Comb" ("Bool") ("Bool") ("Abs" ("Bool") ("Bool") (binding:scope (idx 0))) (idx 0)))) $i)))))
; Each side from the other as an assumption, and the result used.
!(let* (($t (truth)) ($a (proves-equal ("proof:DEDUCT_ANTISYM_RULE" $t (binding:scope (idx 0)) (binding:scope (idx 0))))))
   (println! (two-assumptions (says $a ("equal" ("Bool") $t $t)))))
!(let* (($t (truth)) ($p (truth-proof)) ($a (proves ("proof:EQ_MP" ("proof:DEDUCT_ANTISYM_RULE" $t (binding:scope (idx 0)) (binding:scope (idx 0))) $p))))
   (println! (modus-ponens (says $a $t))))

; What must not go through. Each differs from a right proof in one place.
!(let* (($p (beta)) ($s (beta-side)) ($a (proves-equal ("proof:TRANS" $p ("proof:REFL" ("Bool") $s))))) (println! (other-middle-term (says $a none))))
!(let* (($i (identity)) ($a (proves-equal ("proof:REFL" ("Bool") $i)))) (println! (function-as-truth-value (says $a none))))
!(let $a (proves-equal ("proof:BETA" ("Bool") ("Bool") (binding:scope ("Comb" ("Bool") ("Bool") (idx 0) (idx 0))) (binding:scope (idx 0)))) (println! (applied-to-itself (says $a none))))
!(let $a (proves-equal ("proof:REFL" ("Bool") ("Unknown"))) (println! (constant-nobody-declared (says $a none))))
!(let $a (proves-equal ("proof:REFL" ("Fun" (Vec ("Bool")) (Vec ("Bool"))) ("Abs" (Vec ("Bool")) (Vec ("Bool")) (binding:scope (idx 0))))) (println! (no-type-of-this-logic (says $a none))))
!(let $a (proves-equal ("proof:REFL" ("Bool") (idx 0))) (println! (loose-variable (says $a none))))
!(let $a (proves-equal ("proof:REFL" ("Bool") (binding:name 0 ("Bool")))) (println! (open-name (says $a none))))
!(let $a (proves-equal ("proof:ABS" ("Bool") (binding:scope ("proof:REFL" ("Bool") (binding:name 0 ("Bool")))))) (println! (open-name-under-a-binder (says $a none))))
!(let $a (proves (binding:name 0 "Proof")) (println! (assumption-from-nowhere (says $a none))))
!(let* (($t (truth)) ($a (proves $t))) (println! (statement-as-proof (says $a none))))
!(let* (($t (truth)) ($p (truth-proof)) ($a (proves ("proof:EQ_MP" ("proof:REFL" ("Bool") ("Comb" ("Bool") ("Bool") ("Abs" ("Bool") ("Bool") (binding:scope (idx 0))) $t)) $p)))) (println! (modus-ponens-of-another-statement (says $a none))))

; Without proofs HOL Light is no program: TRANS would have to guess the middle term.
!(let $r (gslt:to-metta "langdef/hol_light/HOLLogic.module" "HOL" LNil) (println! (as-a-search $r)))
