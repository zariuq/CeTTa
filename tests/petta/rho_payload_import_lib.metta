(fact-of-imported-file 1)
!(println! (rho-in-import (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &self (fact-of-imported-file $x) (fact $x))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
