; An earlier effect and the decimal text both survive the call.
!(println! before)
!(repr 1)
!(repr 0)
!(repr -4096)
!(repr 123456789)
!(repr (+ 97 3))
!(== (repr 102) "102")
!(== (repr -1) "1")
