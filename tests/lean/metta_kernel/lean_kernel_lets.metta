; Lets in inductive blocks and in definitions, as Lean has them. Everything is accepted.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (accepted-again $message))
!(import! &self "data/lets.metta")
!(holds "every declaration and the end" (collapse (ended 23 ("A" "a" "pair"))))
!(summary lets)
