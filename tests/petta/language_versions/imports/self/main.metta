!(import! &self ./main.metta)
(atom here)
!(collapse (match &self (atom $x) $x))
