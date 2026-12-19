; An error inside a call through a value ends the call: the definition gives 1, as the original PeTTa and Lean's
; UnifyingSpec (fault_caught); the engine goes on to the next equation and gives 1 and 3.
(= (f) 1)
(= (f) (+ 1 foo))
(= (f) 3)
!(let $g f ($g))
