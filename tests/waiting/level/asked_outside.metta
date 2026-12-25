; rounds 1500 in petta on 1 4 workers, in he on 1 worker
; Every round asks for something outside and brings the space for the answer; until that
; comes nobody has anything to do.
!(import! &self waiting)
!(import! &self io)
!(bind! &rounds (new-space))
!(whenever (transform &rounds (take (round $n))
   (if (== $n 0) (println! done)
       (let* (($reply (new-space)) ($m (- $n 1))
              ((io:pending $id) (io:submit (timer:after 0) $reply)))
         (await (transform $reply (take (io:event $id $_)) (add-atom &rounds (round $m))))))))
!(add-atom &rounds (round ROUNDS))
