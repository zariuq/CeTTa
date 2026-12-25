; rounds 1500 in petta on 1 4 workers, in he on 1 worker
; A rule goes with the space it waits at once nobody can reach that space any more: one
; whose reply never comes, and one with two ways of which the other was taken.
!(import! &self waiting)
!(bind! &rounds (new-space))
!(bind! &replies (new-space))
(= (go-on $n) (if (== $n 0) (println! done) (let $m (- $n 1) (add-atom &rounds (round $m)))))
!(whenever (transform &rounds (take (round $n))
   (let* (($never (new-space)) ($late (new-space))
          ($a (await (transform $never (take (reply $x)) (println! (replied $x)))))
          ($b (await (choose (transform &replies (take (reply $n)) (go-on $n))
                             (transform $late (take (rung $n)) (println! (late $n)))))))
     (add-atom &replies (reply $n)))))
!(add-atom &rounds (round ROUNDS))
