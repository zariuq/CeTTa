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

; a reader before the taker sees the message, one after it does not
!(whenever (transform &q (read (c $x)) (add-atom &out (saw $x))))
!(whenever (transform &q (take (c $x)) (add-atom &out (took $x))))
!(whenever (transform &q (read (c $x)) (add-atom &out (saw-too $x))))
!(add-atom &q (c 1))
!(show both)
