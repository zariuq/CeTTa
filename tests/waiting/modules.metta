; Rules and imports: a module's functions leave rules at its own spaces, and what
; an import brings wakes the rules that wait where it goes.
!(import! &self waiting)
!(import! &self parts/server)
!(bind! &out (new-space))
(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made)))
     (println! ($label $out))))

!(serve-once)
!(let $n (servers) (println! (there $n)))
!(offer 1)
!(let* (($d (done)) ($n (servers))) (println! ($d there $n)))
!(offer 2)
!(serve-once)
!(let* (($d (done)) ($n (servers))) (println! ($d there $n)))

!(whenever (transform &self (read (fact $x)) (add-atom &out (heard $x))))
(fact zero)
!(show zero)
!(import! &self parts/facts)
!(show both)
!(add-atom &self (fact two))
!(show a-second-two)
