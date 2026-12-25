; Transactions side by side begin many requests of their own and cancel them.  What one has begun nobody
; else knows until it is committed: they have nothing to do with each other, and none begins again.
!(import! &self io)
(= (begins-and-cancels $n)
   (if (== $n 0) done
     (let* (((io:pending $id) (io:submit (timer:after 600000))) ($_1 (io:status $id)) ($_2 (io:cancel $id)))
       (begins-and-cancels (- $n 1)))))
!(println! (side-by-side (collapse (hyperpose ((transaction (begins-and-cancels 1000))
                                               (transaction (begins-and-cancels 1000))
                                               (transaction (begins-and-cancels 1000))
                                               (transaction (begins-and-cancels 1000)))))))
