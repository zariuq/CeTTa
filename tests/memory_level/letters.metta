; rounds 20000 in petta on 1 worker
; A letter is written, filed under an open name and taken out again: nothing is left of
; its words, nor of the numbers it is filed with.
!(bind! &letters (new-space))
(= (letter $n)
   (repr ($n Dear friend it has been a while since I wrote and much has happened here since then
          the garden is full of plums and the river has gone back to its bed after the rain so
          that the children can cross again on the stones and nobody has to carry them the old
          bridge will be mended before winter comes they say though they have said so every year
          and I have stopped asking come and see us when you can there is a bed for you under
          the roof and bread enough and we shall sit outside in the evening and talk until it
          is dark and hear the owl that lives in the barn now with her three young ones yours)))
(= (file $n)
   (let* (($text (letter $n)) ($a (* $n 1009)) ($b (* $n 1013)) ($c (* $n 1019)) ($d (* $n 1021))
          ($_ (add-atom &letters (letter $to $a $b $c $d $text))))
     (remove-atom &letters (letter $to $a $b $c $d $text))))
(= (rounds $n) (if (== $n 0) done (let* (($_ (file $n)) ($m (- $n 1))) (rounds $m))))
!(println! (rounds ROUNDS))
!(println! (collapse (get-atoms &letters)))
