; The smallest complete file: an enumeration, an equality, the natural numbers, definitions
; by their recursors and theorems by induction. Everything is proved, nothing is assumed.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (again $message) (accepted-again $message))
!(import! &self "data/small.metta")
!(holds "every declaration and the end" (collapse (ended 8 ())))
!(summary small)
