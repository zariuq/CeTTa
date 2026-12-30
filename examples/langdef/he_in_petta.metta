; One program, two languages. langdef/basis/PeTTa.module and HE.module are put
; together from the same modules. HE exchanges the one that says what happens to a
; call without a meaning: it stays as it is.
;
; lang:compile unfolds the definition into the program, and what comes out is a
; PeTTa program. Run this file with --lang petta --profile extended.
!(import! &self (library lang))
!(lang:use he "langdef/basis/HE.module" "HEWithoutQuote")
!(lang:use petta "langdef/basis/PeTTa.module" "PeTTa")

(= (source) "
(= (append Nil $y) $y)
(= (append (Cons $h $t) $y) (Cons $h (append $t $y)))
")

; As a PeTTa program it is itself.
!(println! (let $program (lang:compile petta (source)) (lang:text $program)))

; As an HE program it has a third equation, for what no other one fits:
;   (= (own:append $arg1 $arg2)
;      (case $arg1 ((Nil (empty)) ((Cons $h $t) (empty)) ($_ (quote (append $arg1 $arg2))))))
; It is own:append because PeTTa has an append of its own.
!(println! (let $program (lang:compile he (source)) (lang:text $program)))

!(lang:define &self (lang:compile he (source)))
!(println! (own:append (Cons 1 Nil) (Cons 2 Nil)))    ; (Cons 1 (Cons 2 Nil))
!(println! (own:append x (Cons 2 Nil)))               ; (append x (Cons 2 Nil))
