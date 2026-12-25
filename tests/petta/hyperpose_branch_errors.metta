; Errors raised in hyperpose branches propagate out to catch across
; collapse, once, let, foldall, and nested hyperpose, while caught errors
; and literal Error values survive as ordinary branch answers.
(= (bad $x) (+ $x a))
(= (err-tag $e) (case $e (((Error $kind $_) $kind) ($other $other))))
(= (nested) (collapse (hyperpose ((collapse (hyperpose (1 (bad 2) 3))) 7))))
!(println! (caught (err-tag (catch (collapse (hyperpose (1 (bad 2) 3)))))))
!(println! (body-raise (err-tag (catch (collapse (let $x (hyperpose (1 (bad 2) 3)) (got $x)))))))
!(println! (once-raise (err-tag (catch (once (hyperpose ((bad 2) (bad 3))))))))
!(println! (nested-raise (err-tag (catch (nested)))))
!(println! (length-raise (err-tag (catch (length (collapse (hyperpose (1 (bad 2) 3))))))))
!(println! (foldall-raise (err-tag (catch (foldall + (hyperpose (1 (bad 2) 3)) 0)))))
!(println! (builtin-raise (err-tag (catch (collapse (hyperpose (1 (+ 2 a) 3)))))))
!(println! (inner-caught (msort (collapse (hyperpose (1 (err-tag (catch (bad 2))) 3))))))
!(println! (hyper-value (msort (collapse (hyperpose (1 (Error made-up here) 3))))))
!(println! (super-value (msort (collapse (superpose (1 (Error made-up here) 3))))))
!(println! (once-value (once (hyperpose ((Error made-up here) (Error made-up here))))))
!(println! (hyper-count (length (collapse (hyperpose ((catch (bad 2)) 1 (catch (bad 3))))))))
!(println! after-ok)
