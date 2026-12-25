; rounds 12000 in petta on 1 worker
; One evaluation that writes and takes on and on: what a collection of firings has read in
; the rounds before is let go of.
!(import! &self waiting)
!(bind! &box (new-space))
(= (rounds $n)
   (if (== $n 0) done
       (let* (($_ (add-atom &box (left $n (letter $n a b c d e f g h i j k l m n o p q r s t u v w x y z
                                                     a b c d e f g h i j k l m n o p q r s t u v w x y z))))
              ($taken (collapse (transform &box (take (left $k $x)) $k)))
              ($m (- $n 1)))
         (rounds $m))))
!(println! (rounds ROUNDS))
