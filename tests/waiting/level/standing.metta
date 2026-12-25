; rounds 5000 in petta on 1 4 workers, in he on 1 worker
; One rule that stays, and one message for it in each of its turns: what a turn has read
; goes with the turn.
!(import! &self waiting)
!(bind! &beats (new-space))
!(whenever (transform &beats (take (left $n $load))
   (if (== $n 0) (println! done)
       (let* (($m (- $n 1))
              ($l ((* $n 1009) (* $n 1013) (* $n 1019) (* $n 1021) (* $n 1031) (* $n 1033) (* $n 1039) (* $n 1049) (* $n 1051) (* $n 1061) (* $n 1063) (* $n 1069))))
         (add-atom &beats (left $m $l))))))
!(add-atom &beats (left ROUNDS ()))
