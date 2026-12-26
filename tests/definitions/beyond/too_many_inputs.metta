; Too many inputs are an error of the application, also of a value.
(= (one $x) $x)
!(println! before)
!(let $f one ($f 1 2))
!(println! unreached)
