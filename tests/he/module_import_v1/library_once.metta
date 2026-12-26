; A library that several imported modules import is one module, as every other:
; a function of it has one answer, however often and by whichever name it is
; imported.
(= (answers) (let $answers (collapse (tcalc:profile-budget he)) (size-atom $answers)))
!(import! &self mi_library_a)
!((answers) (answers-a))
!(import! &self mi_library_b)
!((answers) (answers-a) (answers-b))
!(import! &self tcalc)
!(import! &self (library tcalc))
!((answers) (answers-a) (answers-b))
!(collapse (match &self (: tcalc:profile-budget $type) $type))
