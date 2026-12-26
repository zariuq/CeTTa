; Another one, which names the library in the other way.
!(import! &self (library tcalc))
(= (answers-b) (let $answers (collapse (tcalc:profile-budget he)) (size-atom $answers)))
