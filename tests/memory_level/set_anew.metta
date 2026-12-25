; rounds 20000 in petta on 1 worker
; What a program knows by name is set anew each round.  It holds a space and a letter, and
; nothing is left of the letter that was there before.
!(bind! &known (new-space))
(= (letter $n)
   (repr ($n Dear friend it has been a while since I wrote and much has happened here since then
          the garden is full of plums and the river has gone back to its bed after the rain so
          that the children can cross again on the stones and nobody has to carry them)))
(= (know $name $value)
   (let $_ (collapse (match &known (known $name $before) (remove-atom &known (known $name $before))))
     (add-atom &known (known $name $value))))
(= (rounds $n $desk)
   (if (== $n 0) done
       (let* (($_ (know friend (at $desk (letter $n)))) ($m (- $n 1))) (rounds $m $desk))))
!(println! (rounds ROUNDS (new-space)))
!(println! (collapse (match &known (known friend (at $desk $letter)) $letter)))
