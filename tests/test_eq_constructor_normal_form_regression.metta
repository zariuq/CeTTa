; HE oracle fixture: typed `==` reports BadArgType when inferred constructor
; argument types mismatch. Prime falls back to total structural equality.

!(== (42 (1 2 3)) (42 1 2 3))
