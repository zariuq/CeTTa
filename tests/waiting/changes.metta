; A rule looks again when what it read changes, also where that is no message:
; here the definitions its guard uses.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (transform &out (take $x) $x))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest)))
     (println! ($label made $out left $left))))

; a definition, its own and one that it uses
(= (open? $n) no)
!(add-atom &q (door 1))
!(await (transform &q (, (take (door $n)) (let yes (open? $n))) (add-atom &out (opened $n))))
!(show closed)
!(let $a (remove-atom &self (= (open? $n) no)) (add-atom &self (= (open? $n) yes)))
!(show open)
(= (least) 10)
(= (enough? $n) (>= $n (least)))
!(add-atom &q (coins 5))
!(whenever (transform &q (, (take (coins $n)) (let True (enough? $n))) (add-atom &out (paid $n))))
!(show too-few)
!(let $a (remove-atom &self (= (least) 10)) (add-atom &self (= (least) 3)))
!(show cheaper)
; a definition that comes for a name that had none
!(add-atom &q (word 1))
!(await (transform &q (, (take (word $n)) (let known (meaning $n))) (add-atom &out (understood $n))))
!(show unknown)
!(add-atom &self (= (meaning $n) known))
!(show known)
