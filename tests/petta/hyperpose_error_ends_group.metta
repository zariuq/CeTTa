; On several threads an error ends the group even where an earlier branch
; would never end.  What was answered before an error goes on; an error that
; nobody catches ends the program.
(= (two-then-raise) (superpose (one two (get-state no-such-state))))
(= (loop $n) (loop (+ $n 1)))

!(println! (caught (catch (collapse (hyperpose ((loop 0) (get-state no-such-state)))))))
!(println! (caught (catch (once (hyperpose ((loop 0) (get-state no-such-state)))))))
!(let $x (hyperpose ((two-then-raise))) (println! (got $x)))
!(println! never)
