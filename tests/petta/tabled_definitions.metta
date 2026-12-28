!(import! &self (library lib_tabling))
!(bind! &visits (new-space))

; A second table and an independent rule leave the first answer valid.
!(tabled (step-one $x))
(= (step-one $x) (let $_ (add-atom &visits (seen $x)) (superpose ($x $x))))
!(collapse (step-one a))
!(tabled (step-two $x))
(= (step-two $x) (superpose ($x $x)))
!(collapse (step-one a))
!(collapse (match &visits (seen $x) $x))

; Adding an alternative to the actual definition invalidates the answer.
(= (step-one $x) extra)
!(collapse (step-one a))
!(collapse (match &visits (seen $x) $x))

; A declaration can change a callee's multiplicity without changing its rules.
(= (twins $x) (superpose ($x $x)))
!(tabled (summary $x))
(= (summary $x) (collapse (twins $x)))
!(summary z)
!(tabled (twins $x))
!(summary z)

; Changing a used equation matters even if its answer was previously empty.
!(tabled (forward $x))
(= (forward $x) (answer $x))
(= (answer x) old)
!(collapse (forward y))
(= (answer y) new)
!(collapse (forward y))
