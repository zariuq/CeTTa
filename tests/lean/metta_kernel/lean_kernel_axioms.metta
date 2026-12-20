; The axioms of the library as the library itself declares them, the quotient and its rule.
; Everything is accepted, and nothing is an assumption.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (accepted-again $message))
!(import! &self "data/axioms.metta")
!(holds "every declaration and the end" (collapse (ended 12 ())))
!(summary axioms)
