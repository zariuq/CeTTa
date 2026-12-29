(item k a)
(item k b)
(peer a)
(open $v $v)

; A collapse can answer these with one bit. A shared key must agree.
!(== () (collapse (match &self (, (item $u $v) (item $u $w)) hit)))
!(== (collapse (match &self (, (item $u $v) (item $v $u)) hit)) ())
!(== () (collapse (match &self (, (item $u $v) (peer $v)) hit)))
!(== () (collapse (match &self (, (item $u $v) (peer $v) (peer $u)) hit)))
!(let $u no (== () (collapse (match &self (, (item $u $v) (item $u $w)) hit))))
!(let $u k (== () (collapse (match &self (, (item $u $v) (item $u $w)) hit))))
; Stored variables can force two columns to agree.
!(== () (collapse (match &self (, (item $u $v) (open $v $v)) hit)))
!(== () (collapse (match &self (, (item $u $v) (open $u $v)) hit)))
; A computed template may contribute nothing or have a visible effect.
; A live template can depend on the result.
!(== () (collapse (match &self (, (item $u $v) (item $u $w)) (empty))))
!(== () (collapse (match &self (, (item $u $v) (item $u $w)) $v)))
!(== () (collapse (match &self (, (item $u $v) (item $u $w)) (let $a (add-atom &self (seen $v $w)) hit))))
!(collapse (match &self (seen $v $w) (pair $v $w)))
; A case can still read the entire list, even after selecting an arm.
!(case (collapse (match &self (, (item $u $v) (item $u $w)) hit)) ((() missing) ($r (found $r))))
!(let $r (case (collapse (match &self (, (item $u $v) (item $u $w)) hit)) ((() missing) ($a yes))) (body $a $r))
