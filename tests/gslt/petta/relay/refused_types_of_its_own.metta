; This program says itself what a type is, and no question names get-type: the declared
; types ask it. So its equation cannot be left out.
; refused: an equation for a word of the host
(= (get-type $x) (if (== (% $x 2) 0) Even (empty)))
(: half (-> Even Number))
(= (half $x) (/ $x 2))
!(half 4)
