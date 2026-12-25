; rounds 4000 in petta on 1 worker
; A chain of awaits whose atoms are there: what one has read is let go of in those after it.
!(import! &self waiting)
!(bind! &letters (new-space))
(= (load $n) ((* $n 1009) (* $n 1013) (* $n 1019) (* $n 1021) (* $n 1031) (* $n 1033) (* $n 1039) (* $n 1049) (* $n 1051) (* $n 1061) (* $n 1063) (* $n 1069)))
(= (read-all $n $before)
   (if (== $n 0) (println! done)
       (let* (($load (load $n)) ($_ (add-atom &letters (letter $n $load))) ($m (- $n 1)))
         (await (transform &letters (take (letter $n $read)) (read-all $m $read))))))
!(read-all ROUNDS ())
