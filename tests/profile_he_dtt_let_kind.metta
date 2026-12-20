; A let pattern fits a value of a meta-type by its kind, and the pattern's
; parts are unknown: a function declared to return an Expression can be
; destructured, and a Symbol cannot be destructured as a pair.
!(pragma! type-check auto)
(: divmod (-> Number Number Expression))
(= (divmod $x $y) (let $m (% $x $y) ((/ (- $x $m) $y) $m)))
(: f (-> Number Number))
(= (f $y) (let ($yh $yl) (divmod $y 3) (+ $yh $yl)))
!(f 7)
!(get-type (let ($u $v) (divmod 7 3) $u))
(: name (-> Symbol))
(= (name) a)
!(get-type (let ($u $v) (name) $u))
