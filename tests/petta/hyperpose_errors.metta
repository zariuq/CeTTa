; An error in a branch of a hyperpose, and a hyperpose of which one answer is
; enough.  The answers are those of PeTTa on SWI-Prolog, on any number of
; threads.
(= (one-then-raise) (superpose (one (get-state no-such-state))))
(= (two-then-raise) (superpose (one two (get-state no-such-state))))
(= (loop $n) (loop (+ $n 1)))
(= (one-then-loop) (superpose (one (loop 0))))
(= (bad) (Error bad-thing reason))

; What was answered before the error stays given.
!(collapse (catch (hyperpose ((two-then-raise)))))
; A list that the error interrupted is no list.
!(catch (collapse (hyperpose ((two-then-raise) three))))
!(catch (length (collapse (hyperpose (three (two-then-raise))))))
; The error ends the group, a branch that would never end with it.
!(catch (collapse (hyperpose ((two-then-raise) (loop 0)))))
; An error that a branch caught, or gives as a value, is an answer.
!(collapse (hyperpose ((catch (one-then-raise)))))
!(msort (collapse (hyperpose (1 (Error x y) 3))))
!(length (collapse (hyperpose (1 (bad) 3))))
!(collapse (hyperpose ((bad) (bad))))

; Where one answer is enough, no branch is asked for more.
!(catch (once (hyperpose ((one-then-raise)))))
!(catch (once (hyperpose ((one-then-raise) (one-then-raise)))))
!(once (hyperpose ((one-then-loop))))
!(once (hyperpose ((one-then-loop) (loop 0))))
