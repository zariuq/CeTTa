; Prime indexes by integers: a fraction is refused, and an integer past the
; expression's end is out of bounds however wide it is.
!(collapse (index-atom (a b c) 1.5))
!(collapse (index-atom (a b c) 1/2))
!(collapse (index-atom (a b c) 9223372036854775808))
!(collapse (index-atom (a b c) 4/2))
