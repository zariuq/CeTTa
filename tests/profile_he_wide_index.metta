; An integer wider than 64 bits indexes past every expression.
!(collapse (index-atom (a b c) 9223372036854775808))
!(collapse (index-atom (a b c) -100000000000000000000))
!(collapse (index-atom (a b c) (+ 9223372036854775807 1)))
