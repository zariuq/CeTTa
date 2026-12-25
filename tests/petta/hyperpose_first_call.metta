; Functions whose first call is made by a hyperpose branch.  Each is compiled
; where it is first called, on a worker thread as on the calling one, and the
; calls after the join run the program the worker compiled.
!(import! &self (library str))
(= (bytes $i $n $sum)
   (if (== $i $n) $sum
       (bytes (+ $i 1) $n (+ $sum (str:byte-length (str:concat "note " (repr $i)))))))
(= (label $k $n) (str:concat (repr $k) (repr (bytes 0 $n 0))))
(= (later $n) (bytes 0 $n 0))
!(msort (collapse (hyperpose ((label a 10) (label b 100) (label c 1000) (label d 100)))))
!(later 1000)
