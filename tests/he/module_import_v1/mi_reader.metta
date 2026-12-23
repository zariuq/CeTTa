; A module that uses tcalc.
!(import! &self tcalc)
(= (within $token $other) (tcalc:token-inclusion $token $other))
