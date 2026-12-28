; Both sides have the same results, as often, in any order.
!(assertEqual (+ 1 2) 3)
!(assertEqual (superpose (1 2)) (superpose (2 1)))
!(assertEqualToResult (superpose (1 2 2)) (2 1 2))
