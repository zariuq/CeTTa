; not, once and collect, from tests/gslt/petta/Answers.module.
!(import! &self (library gslt_petta))
!(let $p (gslt:to-metta "tests/gslt/petta/Answers.module" "Answers" LNil) (gslt:define &self $p))
(= (values $term) (collapse (Answers:value $term)))
!(let $a (values ("Once" ("Either" ("Red") ("Red")))) (println! (one-of-two $a)))
!(let $a (values ("Once" ("None"))) (println! (one-of-none $a)))
!(let $a (values ("Collapse" ("Either" ("Red") ("Red")))) (println! (all-count $a)))
!(let $a (values ("Collapse" ("None"))) (println! (all-of-none $a)))
; Two bags are the same term whatever the order in which the answers came.
!(let* (($a (values ("Collapse" ("Either" ("Red") ("Blue"))))) ($b (values ("Collapse" ("Either" ("Blue") ("Red")))))) (println! (order-is-free (if (== $a $b) yes no))))
!(let $a (values ("Else" ("Red") ("Blue"))) (println! (first-has-an-answer $a)))
!(let $a (values ("Else" ("None") ("Blue"))) (println! (first-has-none $a)))
; Transforms decide judgments in layers, and value asks itself after not.
!(let $r (gslt:compile-transform "tests/gslt/petta/Answers.module" "Answers" LNil) (case $r (((Compiled $n $frames $text) (println! compiled)) ($other (println! (as-transforms $other))))))
