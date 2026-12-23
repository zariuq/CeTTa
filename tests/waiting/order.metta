; Who has waited longest is asked first.  A rule that looks in vain keeps its
; place, one that comes again stands at the end.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (wait $who) (await (transform &q (take (a $x)) (add-atom &out ($who $x)))))

!(wait first)
!(wait second)
!(wait third)
!(add-atom &q (a 1))
!(show one)
!(wait again)
!(add-atom &q (a 2))
!(show two)
!(add-atom &q (a 3))
!(show three)
!(add-atom &q (a 4))
!(show four)

; the first in line cannot use every message
!(await (transform &q (take (b 7)) (add-atom &out (only-seven 7))))
!(await (transform &q (take (b $x)) (add-atom &out (any $x))))
!(await (transform &q (take (b $x)) (add-atom &out (any-too $x))))
!(add-atom &q (b 1))
!(show passed-on)
!(add-atom &q (b 7))
!(show for-the-first)

; a rule that a message has woken in vain has waited all the while
!(await (transform &q (, (take (d $x)) (let True (> $x 5))) (add-atom &out (elder $x))))
!(await (transform &q (take (d 7)) (add-atom &out (younger 7))))
!(add-atom &q (d 1))
!(show in-vain)
!(add-atom &q (d 7))
!(show the-elder)

; a reader before the taker sees the message, one after it does not
!(whenever (transform &q (read (c $x)) (add-atom &out (saw $x))))
!(whenever (transform &q (take (c $x)) (add-atom &out (took $x))))
!(whenever (transform &q (read (c $x)) (add-atom &out (saw-too $x))))
!(add-atom &q (c 1))
!(show both)

; many at once: who came first sees them all before anybody takes one, and those who
; have waited longest are served
!(bind! &many (new-space))
!(bind! &seen (new-space))
!(bind! &served (new-space))
!(whenever (transform &many (read (e $x)) (add-atom &seen (seen $x))))
(= (serve $who) (await (transform &many (take (e $x)) (add-atom &served (served $who)))))
!(let $all (collapse (let $who (superpose (1 2 3 4 5 6 7 8 9 10 11 12)) (serve $who))) (size-atom $all))
(= (offer $n) (add-atom &many (e $n)))
!(let $all (collapse (let $n (superpose (1 2 3 4 5 6 7 8 9)) (offer $n))) (size-atom $all))
!(let* (($all (collapse (get-atoms &seen))) ($seen (sort-atom $all))) (println! $seen))
!(let* (($all (collapse (get-atoms &served))) ($served (sort-atom $all))) (println! $served))
!(let* (($all (collapse (get-atoms &many))) ($rules (collapse (get-atoms (waiting &many)))))
   (println! (left $all rules (size-atom $rules))))
