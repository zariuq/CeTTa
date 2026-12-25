; A premise can call a function of an imported module. A fact that the
; function notes in its module changes no equation and no declaration, so
; every answer is used.
!(import! &self (library lib_transform))
!(import! &self transform_let_module_noted)
!(bind! &rules (new-space))
!(facts (collapse (transform &rules (let $v (noted (superpose (1 2 3)))) (done $v))))
!(values (collapse (transform &rules (let $v (one-more (superpose (1 2 3)))) (done $v))))
!(in-a-transaction (collapse (transaction (collapse (transform &rules (let $v (noted (superpose (4 5 6)))) (done $v))))))
!(evaluated-there (collapse (transform &rules (let $v (evalc (noted 9) &self)) (done $v))))

; An equation that the function adds does change the program of the rule,
; and the rule is not fired.
!(equation (collapse (transform &rules (let $v (learned 7)) (done $v))))
