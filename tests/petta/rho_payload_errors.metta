; A payload that raises an error gives no answer: the run that evaluates it
; raises the error.  Caught in the payload, the error is the payload's answer.
!(import! &self rhometta)

!(println! (no-error (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 2)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (caught-in-the-payload (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (catch (/ 6 0))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

!(println! (caught-around-the-run (catch (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 0)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (caught-around-one-sequence (catch (rhometta:run-canonical
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 0)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (caught-around-a-step (catch (rhometta:transitions
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 0)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (outside-a-payload (catch (/ 6 0))))

; One of several answers, one of several payloads.
!(println! (after-an-answer (catch (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 (superpose (2 0 3)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (beside-another-payload (catch (rhometta:run
   (rho:par (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (/ 6 2)))
                     (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))
            (rho:par (rho:send (rho:quote (rho:drop (rho:quote rho:nil))) (rhometta:eval (/ 6 0)))
                     (rho:recv (rho:quote (rho:drop (rho:quote rho:nil))) $z (rho:drop $z))))))))
