; Thousands who each wait for the answer to a request of their own: whoever comes when many
; wait already is heard like the first, whether he fires or is cancelled.
!(import! &self waiting)
!(bind! &replies (new-space))
!(bind! &out (new-space))

(= (among $n) (if (== $n 0) (empty) (superpose ($n (among (- $n 1))))))
(= (waits $id) (await (transform &replies (take (reply $id)) (add-atom &out (answered $id)))))
(= (how-many $space) (let $all (collapse (get-atoms $space)) (length $all)))

!(length (collapse (let $id (among 4200) (waits $id))))
!(transform (waiting &replies) (take (await (transform &replies (take (reply 7)) (add-atom &out (answered 7))))) (println! (cancelled 7)))
!(let $n (how-many (waiting &replies)) (println! (wait $n)))
!(length (collapse (let $id (among 4200) (add-atom &replies (reply $id)))))
!(let* (($out (how-many &out)) ($left (collapse (get-atoms &replies))) ($n (how-many (waiting &replies))))
   (println! (answered $out left $left wait $n)))
