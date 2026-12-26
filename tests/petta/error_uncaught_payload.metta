; An error that a rho payload raises and nobody catches ends the program.
!(import! &self rhometta)
!(println! before)
!(println! (answer (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 0)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))
!(println! after)
