; Imported by import_error_value.metta.
!(println! begins)
!(Error a b)
!(superpose (1 (Error a b) 2))
!(let $error (Error a b) $error)
(= (behind-the-error $n) (defined $n))
!(println! ends)
