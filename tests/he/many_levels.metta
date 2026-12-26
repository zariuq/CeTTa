; The type of a value is found whatever its depth and the number of its parts,
; and what is wrong with it is said.

(: Z Nat)
(: a A)
(: S (-> Nat Nat))
; `$n` times `($c ..)` around `$x`.
(= (above $n $c $x) (if (== $n 0) $x (above (- $n 1) $c ($c $x))))
(: ground (-> Nat Number))
(= (ground $x) 1)

; 100,000 levels above an atom that the constructor takes.
!(let $x (above 100000 S Z) (get-type $x))
!(let $x (above 100000 S Z) (ground $x))
; Above an atom that it does not take: the constructor has no type before the
; value stands.
!(let $x (above 100000 W a)
   (let () (add-atom &self (: W (-> Nat Nat)))
     (collapse (get-type $x))))
!(let $x (above 100000 V a)
   (let () (add-atom &self (: V (-> Nat Nat)))
     (collapse (ground $x))))
; Above a variable, which has any type.
!(let $x (above 200 S $below) (get-type $x))
!(let $x (above 200 S $below) (ground $x))

; Many arguments, each of two types: 2^14 and one more for `line`, 2^17 and one
; more for `row`.
(: w W1)
(: w W2)
(: other Other)
(= (double $k $parts)
   (if (== $k 0) $parts (double (- $k 1) (union-atom $parts $parts))))
!(let $types (double 14 (W2))
   (let $all (union-atom $types (W2 Row))
     (let $type (cons-atom -> $all) (add-atom &self (: line $type)))))
!(let $types (double 17 (W2))
   (let $all (union-atom $types (W2 Row))
     (let $type (cons-atom -> $all) (add-atom &self (: row $type)))))
(: held (-> Row Number))
(= (held $x) 2)
!(let $all (double 14 (w))
   (let $row (cons-atom line $all) (let $w (union-atom $row (w)) (get-type $w))))
!(let $all (double 14 (w))
   (let $row (cons-atom line $all) (let $w (union-atom $row (w)) (held $w))))
; The last of them has another type.
!(let $all (double 17 (w))
   (let $row (cons-atom row $all)
     (let $w (union-atom $row (other)) (collapse (get-type $w)))))
!(let $all (double 17 (w))
   (let $row (cons-atom row $all)
     (let $w (union-atom $row (other))
       (case (held $w) (((Error $call $reason) $reason) ($value $value))))))
; The call itself says what is wrong with each of its arguments: one type of
; the others, and the last.
!(let $all (double 17 (w))
   (let $row (cons-atom row $all)
     (let $w (union-atom $row (other))
       (let $errors (collapse $w) (let $n (size-atom $errors) $n)))))
!(+ 1 1)
