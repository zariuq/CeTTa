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

; A form that runs as another is written is a branch like any other: its
; error ends the group too, after the answers given before it.
!(collapse (catch (hyperpose ((progn zero (two-then-raise))))))
!(catch (collapse (hyperpose ((progn one (get-state no-such-state)) three))))
!(catch (collapse (hyperpose ((prog1 (get-state no-such-state) one) three))))
!(catch (collapse (hyperpose ((progn one (progn two (get-state no-such-state))) three))))
!(catch (collapse (hyperpose ((append (1) (get-state no-such-state)) three))))
!(catch (collapse (hyperpose ((cons 1 (get-state no-such-state)) three))))
!(catch (collapse (hyperpose ((call (get-state no-such-state)) three))))
!(catch (collapse (hyperpose ((unique (get-state no-such-state)) three))))
!(catch (collapse (hyperpose ((alpha-unique (get-state no-such-state)) three))))
