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

; What a firing lets the module add itself does not stop it.
!(import! &self parts/keeper)
!(bind! &q (new-space))
(= (keep-here $who $x) (let $a (add-atom &self (kept $who $x)) yes))
(= (kept-for $who) (let $all (collapse (match &self (kept $who $x) $x)) (sort-atom $all)))
!(await (transform &q (, (take (caller $x)) (let $all (kept-for ann)) (let yes (keep ann $x)) (let yes (keep-here bob $x)))
                      (add-atom &out (had $all))))
!(add-atom &q (caller 1))
!(show more-of-it)
!(println! (kept-by-now (kept-for ann)))

; What another alternative has added there is somebody else's: the module has got more than
; the question had read, whatever this one writes besides.
!(let $all (collapse (transform &q (, (let $all (kept-for ann)) (let $x (superpose (2 3))) (let yes (keep ann $x)) (let yes (keep-here bob $x)))
                                (had $all $x)))
   (println! (another-added $all (kept-for ann))))
!(let $all (collapse (transform &q (, (let $all (kept-for ann)) (let $x (superpose (4 5))) (let yes (keep bob $x)) (let yes (keep-here bob $x)))
                                (had $all $x)))
   (println! (another-added-something-else $all (kept-for ann))))
