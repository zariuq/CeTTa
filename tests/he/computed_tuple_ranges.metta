; The range Expression says of an answer that it is an expression, and nothing
; more.  A call of that range meets the type of a tuple: its answer is checked
; against that type, as the answer of a function without a type is.  Rust HE
; checks no computed tuple, and refuses such a call where the tuple type is
; declared.
(= (written $x) (("b" $x) ("a" $x)))
(= (mapped $x) (map-atom ("b" "a") $k ($k $x)))
(= (numbers $x) (map-atom (1 2) $k (+ $k $x)))
(= (rest $x) (cdr-atom (0 $x 3)))
(= (rest-mixed $x) (cdr-atom (0 "b" $x)))
(= (sorted $x) (sort-strings ("b" $x)))
(: declared (-> Number Expression))
(= (declared $x) ($x 3))
(= (behind $x) (declared $x))
(: takes (-> (Number Number) Yes))
(= (takes $x) taken)
; The first operand fixes the type of the other one.
!(collapse (== (written 1) (mapped 1)))
!(collapse (== (2 3) (numbers 1)))
!(collapse (== (2 3) (mapped 1)))
!(collapse (== (2 3) (written 1)))
; Where it is the first one, the type is Expression, which each tuple has.
!(collapse (== (mapped 1) (written 1)))
!(collapse (== (mapped 1) (mapped 1)))
!(collapse (== (mapped 1) (numbers 1)))
; A declared tuple type is checked against the answer.
!(collapse (takes (numbers 1)))
!(collapse (takes (rest 2)))
!(collapse (takes (behind 2)))
!(collapse (takes (mapped 1)))
!(collapse (takes (rest-mixed 2)))
!(collapse (takes (sorted "a")))
!(collapse (takes (written 1)))
!(collapse (metta (numbers 1) (Number Number) &self))
!(collapse (metta (mapped 1) (Number Number) &self))
!(collapse (metta (declared 2) (Number Number) &self))
!(collapse (metta (declared 2) (Number String) &self))
; Each alternative is checked for itself.
(= (either) (map-atom (1 2) $k (+ $k 1)))
(= (either) (map-atom ("b" "a") $k $k))
!(collapse (takes (either)))
; A variable in the type is what the answer makes of it.
(: twice (-> (Number $t) $t Yes))
(= (twice $x $y) taken)
!(collapse (twice (numbers 1) 5))
!(collapse (twice (numbers 1) "s"))
; The range may be a variable that an argument makes Expression.
(: same (-> $t $t))
(= (same $x) $x)
(= (through $x) (same (declared $x)))
!(collapse (takes (through 2)))
!(collapse (takes (through "s")))
!(collapse (takes (same (behind 2))))
; The type of a constructor's application is written as a tuple's is.
(: List (-> Type Type))
(: Nil (List $t))
(: Cons (-> $t (List $t) (List $t)))
(: takes-list (-> (List Number) Yes))
(= (takes-list $x) taken)
(= (rest-list $x) (cdr-atom (0 Cons $x Nil)))
!(collapse (takes-list (rest-list 1)))
!(collapse (takes-list (rest-list "s")))
!(collapse (takes-list (numbers 1)))
; A type that no tuple has is refused as before, and so is an argument that
; is itself written as a call of the range Expression.
!(collapse (metta (declared 2) Number &self))
!(collapse (metta (declared 2) (-> Number Number) &self))
!(collapse (metta (declared 2) Expression &self))
!(collapse (takes (declared 2)))
!(collapse (takes (map-atom (1 2) $k (+ $k 1))))
