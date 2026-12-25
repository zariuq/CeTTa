; Values that hold a part many times (tests/shared_values.metta), in steps of
; HE's own.
(= (diamond $n) (if (== $n 0) leaf (let $d (diamond (- $n 1)) (d $d $d))))
(= (plain $x) one)

; Minimal MeTTa, also with types.
!(let $d (diamond 40) (chain $d $x done))
!(let $d (diamond 40) (switch $d ((leaf a) ((d $x $y) b))))
!(let $d (diamond 40) (unify $d (d $x $y) b c))
(= (given $x) (function (return $x)))
!(let $d (diamond 40) (let $r (given $d) (size-atom $r)))
(= (step $x) (function (chain (eval (plain $x)) $r (return $r))))
!(let $d (diamond 40) (step $d))
(: held (-> Atom Atom))
(= (held $x) one)
(: step-typed (-> Atom Atom))
(= (step-typed $x) (function (chain (eval (held $x)) $r (return $r))))
!(let $d (diamond 40) (step-typed $d))
(= (renamed $x) (function (chain $x $y (chain (eval (size-atom $y)) $r (return $r)))))
!(let $d (diamond 40) (renamed $d))
!(let $d (diamond 40) (evalc (plain $d) &self))
!(let $d (diamond 40) (let $r (metta $d %Undefined% &self) (size-atom $r)))
!(let $d (diamond 40) (let $r (collapse-bind $d) (size-atom $r)))

; Its elements and a list that begins with one more.
!(let $d (diamond 40) (let $r (cdr-atom $d) (size-atom $r)))
!(let $d (diamond 40) (let $r (index-atom $d 1) (size-atom $r)))
!(let $d (diamond 40) (let $r (cons-atom k $d) (size-atom $r)))
!(let $d (diamond 40) (let $r (decons-atom $d) (size-atom $r)))

; Values that are equal, or not, by the numbers in them.
(= (numbers $n $number) (if (== $n 0) $number (let $d (numbers (- $n 1) $number) (d $d $d))))
!(let $d (numbers 40 1) (let $e (numbers 40 1.0) (let $r (unique-atom ($d $e)) (size-atom $r))))
!(let $d (numbers 40 1) (let $e (numbers 40 2) (let $r (unique-atom ($d $e)) (size-atom $r))))
!(let $d (numbers 40 1) (let $e (numbers 40 1.0) (== $d $e)))

; An equation whose right side it is, and a state that holds it.
!(let $d (diamond 40) (add-atom &self (= (kept) $d)))
!(let $r (kept) (size-atom $r))
!(let $d (diamond 40) (let $s (new-state $d) (let $r (get-state $s) (size-atom $r))))

; Calls at types with a variable and at Expression, its type, declared or not,
; and calls at the declared type.
(: same-type (-> $t $t))
(= (same-type $x) $x)
!(let $d (diamond 40) (let $r (same-type $d) (size-atom $r)))
(: listed (-> Expression Number))
(= (listed $x) 1)
!(let $d (diamond 40) (listed $d))
!(let $d (diamond 40) (get-type $d))
(: T Type)
(: tip T)
(: t (-> T T T))
(: typed (-> Number T))
(= (typed $n) (if (== $n 0) tip (let $d (typed (- $n 1)) (t $d $d))))
!(let $d (typed 40) (get-type $d))
(: levels (-> T Number))
(= (levels $x) 1)
!(let $d (typed 40) (levels $d))
(: levels-step (-> T Number))
(= (levels-step $x) (function (chain (eval (levels $x)) $r (return $r))))
!(let $d (typed 40) (levels-step $d))
