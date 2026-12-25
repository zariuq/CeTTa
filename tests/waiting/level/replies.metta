; rounds 1500 in petta on 1 4 workers, in he on 1 worker
; Every question brings the space to which its answer goes.  Once the answer has been
; read nothing is left of it: not the space, nor the rule that waited there, nor what the
; turns that made and served it have read.
!(import! &self waiting)
!(bind! &desk (new-space))
!(whenever (transform &desk (take (question $n $back)) (add-atom $back (answer $n))))
(= (ask $n)
   (if (== $n 0) (println! done)
       (let* (($back (new-space)) ($_ (add-atom &desk (question $n $back))))
         (await (transform $back (take (answer $m)) (ask (- $m 1)))))))
!(ask ROUNDS)
