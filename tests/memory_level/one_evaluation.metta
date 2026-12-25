; rounds 16000 in he on 1 worker
; One evaluation goes on and on.  What it notes, reads and takes out again is gone while
; it goes on, and so are the texts that it writes and the spaces that it makes on the way.
!(bind! &notes (new-space))
(= (noted $n)
   (let* (($k (* $n 1009)) ($text (repr (round $n $k)))
          ($in (add-atom &notes (note $n $k $text)))
          ($read (collapse (match &notes (note $n $a $b) (read $a $b))))
          ($out (remove-atom &notes (note $n $k $text))))
     $read))
(= (laid $n)
   (let* (($k (* $n 1013)) ($desk (new-space)) ($in (add-atom $desk (paper $n $k))))
     (collapse (get-atoms $desk))))
(= (rounds $n)
   (if (== $n 0) done
       (let* (($a (noted $n)) ($b (laid $n)) ($m (- $n 1))) (rounds $m))))
!(println! (noted 7))
!(println! (laid 7))
!(println! (rounds ROUNDS))
!(println! (collapse (get-atoms &notes)))
