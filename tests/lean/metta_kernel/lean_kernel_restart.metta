; Seed every cell before any query so a missing initialization can be observed.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (restarted)
   (let* (($_n (change-state! &kernel:next 42)) ($_i (change-state! &kernel:line 3))
          ($_cs (change-state! &kernel:claims (Old))) ($_l (change-state! &kernel:numbers true))
          ($_q (change-state! &kernel:asked Pending))
          ($_d (kernel:do Add (Equation 11 0 () 1 2 3))) ($_s (kernel:start)))
     (cells)))
!(answers "a new file begins with fresh cells" (collapse (restarted)) (1 0 () false Nothing))
!(refused "the previous file's equations are gone" (collapse (kernel:equation 11 0)))
!(answers "appending to a work list retains its tail"
  (collapse (kernel:append (A B) (C))) (A B C))
!(summary restart)
