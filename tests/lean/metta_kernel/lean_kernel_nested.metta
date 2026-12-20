; Blocks with nested occurrences, and indices that need earlier fields, as Lean has them.
; Everything is accepted.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (accepted-again $message))
!(import! &self "data/nested.metta")
!(holds "every declaration and the end" (collapse (ended 19 ("A" "a" "g"))))
!(summary nested)
