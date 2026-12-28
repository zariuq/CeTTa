; A module that imports a library with a part in C.
!(import! &self tcalc)
(= (answers-a) (let $answers (collapse (tcalc:profile-budget he)) (size-atom $answers)))
