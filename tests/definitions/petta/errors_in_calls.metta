; an error inside a call through a value gives no answer; the program goes on
(= (plus $x) (+ $x 1))
!(let $f plus ($f 1))
!(let $f plus ($f "s"))
!(let $f (+ 1) ($f foo))
!(collapse (let $f (superpose (plus +)) ($f a)))
!(plus 2)
