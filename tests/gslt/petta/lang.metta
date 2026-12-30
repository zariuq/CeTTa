; A definition under the name that a program gives it, asked with texts in its
; own notation.
!(import! &self (library lang))
!(lang:use small "tests/gslt/petta/SmallPeTTa.module" "Small")
!(lang:use exchanged "tests/gslt/petta/SmallPeTTa.module" "Exchanged")
!(lang:define &self (lang:program small))
!(lang:define &self (lang:program exchanged))

!(let $values (collapse (small:value small#"if true then red else blue"#)) (println! (as-defined $values)))
!(let $values (collapse (exchanged:value exchanged#"if true then red else blue"#)) (println! (with-the-branches-exchanged $values)))

; $c, $a and $b are variables of this program.
(= (negated small#"if $c then $a else $b"#) small#"if $c then $b else $a"#)
!(let* (($term (negated small#"if true then red else blue"#)) ($values (collapse (small:value $term)))) (println! (condition-negated $values)))
!(let* (($value (small:value small#"eval quote either red or red"#)) ($text (lang:repr small $value))) (println! (as-a-text $text)))

!(lang:use missing "tests/gslt/petta/SmallPeTTa.module" "Missing")
!(let $answer (lang:define &self (lang:program missing)) (println! (refused $answer)))

; Bound variables have names in a text. $b[x] is a whole abstraction.
!(lang:use lamb "tests/tcalc/modules/gslt/FullLambda.module" "FullLambda")
!(lang:define &self (lang:program lamb))
!(let* (($term (lamb:step lamb#"(lam x. lam y. x y) ok"#)) ($text (lang:repr lamb $term))) (println! (one-step $text)))
!(let* ((lamb#"lam x. $b[x]"# (lamb:step lamb#"lam z. (lam x. x) z"#)) ($text (lang:repr lamb lamb#"lam x. $b[x]"#))) (println! (below-a-binder $text)))
