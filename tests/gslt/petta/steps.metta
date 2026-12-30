; A rewrite is a premise of a judgment, one step or any number of them, and a
; judgment is the condition of a rewrite. A judgment without inferences is
; answered by the program that uses the definition.
!(import! &self (library gslt_petta))
!(gslt:define &self (gslt:to-metta "tests/gslt/petta/Steps.module" "Steps" LNil))
(= (sorted $answers) (let $texts (collapse (let $answer (superpose $answers) (repr $answer))) (sort-strings $texts)))
(= (shown $label $answers) (let $sorted (sorted $answers) (println! ($label $sorted))))
!(let $all (collapse (Steps:leads ("Two" ("C") ("C")))) (shown one-step $all))
!(let $all (collapse (Steps:leads ("Two" ("A") ("C")))) (shown its-condition-holds $all))
!(let $all (collapse (Steps:far ("Two" ("C") ("C")))) (shown any-number-of-steps $all))
!(let $all (collapse (Steps:opens ("Box" ("B")))) (shown a-step-and-then-good $all))
!(let $all (collapse (Steps:opens ("Box" ("C")))) (shown a-step-and-not-good $all))
!(let $all (collapse (Steps:stuck ("A"))) (println! (no-step-from-a (size-atom $all))))
!(let $all (collapse (Steps:stuck ("B"))) (println! (a-step-from-b (size-atom $all))))

!(gslt:define &self (gslt:to-metta "tests/gslt/petta/Steps.module" "Outside" LNil))
!(let $all (collapse (Outside:twice ("A"))) (shown nobody-knows-yet $all))
(= (Outside:asked $term) (case $term ((("A") ("Bag" (HashBag ("B") ("A")))) ($other ("Bag" (HashBag $other ("B")))))))
(= (Outside:known ("Bag" $all)) True)
!(let $all (collapse (Outside:twice ("A"))) (shown the-program-answers $all))
!(let $all (collapse (Outside:body ("Lam" (binding:scope (idx 0))))) (shown below-a-binder $all))
