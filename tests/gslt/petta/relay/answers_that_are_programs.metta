; The answer of a translator rule takes the place of the call.
(: for (-> Atom Atom Atom %Undefined%))
(= (for $var $all $body) (quote (let $var (superpose $all) $body)))
!(add-translator-rule! for)
(= (parts $l) (for $x $l (if (== (% $x 2) 0) (even $x) (odd $x))))
!(collapse (parts (3 4)))
!(collapse (for $y (1 2) (for $z (a b) ($y $z))))
; An operand that is not of the type Atom goes in as its value.
(: twice-of (-> %Undefined% %Undefined%))
(= (twice-of $n) (quote (+ $n $n)))
!(add-translator-rule! twice-of)
(= (count) (superpose (1 2)))
!(collapse (twice-of (count)))
; Without quote the answer is a value.
(= (ten-times $n) (* 10 $n))
!(add-translator-rule! ten-times)
!(ten-times 4)
