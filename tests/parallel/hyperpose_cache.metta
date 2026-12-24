; Branches that end at the same time. The session's prepared programs belong to
; the session: a worker that ends does not clear them, so nothing is freed twice.
!(pragma! num-threads 2)
!(assertEqualToResult (hyperpose ((+ 1 2) (+ 3 4) (+ 5 6) (+ 7 8))) (3 7 11 15))
!(assertEqualToResult (hyperpose ((+ 8 7) (+ 6 5) (+ 4 3) (+ 2 1))) (15 11 7 3))
