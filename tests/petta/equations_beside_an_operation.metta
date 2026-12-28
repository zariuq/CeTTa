; tensor:layout is an operation of the library and has equations here as well.
; Where the operation does not apply, the equations answer, and their bodies are
; evaluated like any body. Each call stands beside its twin: the same body under
; a name that has equations only.
!(import! &self (library tensor))
!(import! &self (library list))

(= (one $n) (got $n))

; The forms that bind a variable for each element.
(= (tensor:layout (mapped $s)) (map-atom (1 2) $x (+ $x $s)))
(= (twin (mapped $s)) (map-atom (1 2) $x (+ $x $s)))
!(tensor:layout (mapped 2))
!(twin (mapped 2))

(= (tensor:layout (filtered $s)) (filter-atom (1 2 3) $x (> $x $s)))
(= (twin (filtered $s)) (filter-atom (1 2 3) $x (> $x $s)))
!(tensor:layout (filtered 2))
!(twin (filtered 2))

(= (tensor:layout (folded $s)) (foldl-atom (1 2 3) $s $sum $x (+ $sum $x)))
(= (twin (folded $s)) (foldl-atom (1 2 3) $s $sum $x (+ $sum $x)))
!(tensor:layout (folded 2))
!(twin (folded 2))

(= (tensor:layout (swapped $s)) (map-atom ((0 1) (1 0)) $x (let ($a $b) $x ($b $s))))
(= (twin (swapped $s)) (map-atom ((0 1) (1 0)) $x (let ($a $b) $x ($b $s))))
!(tensor:layout (swapped 2))
!(twin (swapped 2))

(= (tensor:layout (applied $f $s)) (map-atom (1 2) $x ($f $x $s)))
(= (twin (applied $f $s)) (map-atom (1 2) $x ($f $x $s)))
!(tensor:layout (applied + 2))
!(twin (applied + 2))
!(tensor:layout (applied (|-> ($a $b) (* $a $b)) 2))
!(twin (applied (|-> ($a $b) (* $a $b)) 2))

; A value stays a value in the body, a call beside it is evaluated.
(= (tensor:layout (kept $s)) (let $v (quote (one 1)) (map-atom ($v 2) $x (pair $x (one $s)))))
(= (twin (kept $s)) (let $v (quote (one 1)) (map-atom ($v 2) $x (pair $x (one $s)))))
!(tensor:layout (kept 2))
!(twin (kept 2))

; An Error value in the body is a value, an error that is raised can be caught.
(= (tensor:layout (passed $s)) (progn (Error a b) $s))
(= (twin (passed $s)) (progn (Error a b) $s))
!(tensor:layout (passed 2))
!(twin (passed 2))
(= (tensor:layout (raised $s)) (+ $s x))
(= (twin (raised $s)) (+ $s x))
!(let (Error $what $where) (catch (tensor:layout (raised 2))) (caught $what))
!(let (Error $what $where) (catch (twin (raised 2))) (caught $what))

; Several equations give several answers, an equation may give none, and a cut
; leaves the equations behind it out.
(= (tensor:layout (several $s)) (map-atom (1 2) $x (+ $x 1)))
(= (tensor:layout (several $s)) (map-atom (1 2) $x (+ $x $s)))
(= (twin (several $s)) (map-atom (1 2) $x (+ $x 1)))
(= (twin (several $s)) (map-atom (1 2) $x (+ $x $s)))
!(msort (collapse (tensor:layout (several 2))))
!(msort (collapse (twin (several 2))))
(= (tensor:layout (none $s)) (superpose ()))
(= (twin (none $s)) (superpose ()))
!(collapse (tensor:layout (none 2)))
!(collapse (twin (none 2)))
(= (tensor:layout (leading $s)) (progn (cut) $s))
(= (tensor:layout (leading $s)) other)
(= (twin (leading $s)) (progn (cut) $s))
(= (twin (leading $s)) other)
!(collapse (tensor:layout (leading 2)))
!(collapse (twin (leading 2)))

; An effect in the body happens once for each equation that is used, whether
; its answer fits, does not fit or is missing.
(= (note $what) (add-atom &self (did $what)))
(= (times $what) (size-atom (collapse (match &self (did $what) yes))))

(= (tensor:layout (storing $s)) (note storing))
(= (twin (storing $s)) (note storing-twin))
!(collapse (let 7 (tensor:layout (storing 2)) fits))
!(collapse (let 7 (twin (storing 2)) fits))
!(pair (times storing) (times storing-twin))

(= (tensor:layout (silent $s)) (progn (note silent) (empty)))
(= (twin (silent $s)) (progn (note silent-twin) (empty)))
!(collapse (tensor:layout (silent 2)))
!(collapse (twin (silent 2)))
!(pair (times silent) (times silent-twin))

(= (tensor:layout (counted $s)) (progn (note counted) (+ $s 1)))
(= (twin (counted $s)) (progn (note counted-twin) (+ $s 1)))
!(collapse (let 9 (tensor:layout (counted 2)) fits))
!(collapse (let 9 (twin (counted 2)) fits))
!(pair (times counted) (times counted-twin))

(= (tensor:layout (chosen $s)) (progn (note chosen) (+ $s 1)))
(= (tensor:layout (chosen $s)) (progn (note chosen) (+ $s 2)))
(= (twin (chosen $s)) (progn (note chosen-twin) (+ $s 1)))
(= (twin (chosen $s)) (progn (note chosen-twin) (+ $s 2)))
!(collapse (let 4 (tensor:layout (chosen 2)) fits))
!(collapse (let 4 (twin (chosen 2)) fits))
!(pair (times chosen) (times chosen-twin))

; The equations call one another, bind the caller's variables and go round.
(= (tensor:layout (joined $s)) (pair (tensor:layout (mapped $s)) (tensor:layout (folded $s))))
(= (twin (joined $s)) (pair (twin (mapped $s)) (twin (folded $s))))
!(tensor:layout (joined 2))
!(twin (joined 2))
(= (tensor:layout (named 2)) two)
(= (twin (named 2)) two)
!(let $name (tensor:layout (named $n)) ($name $n))
!(let $name (twin (named $n)) ($name $n))
(= (tensor:layout (down $s))
   (if (== $s 0) (map-atom (1 2) $x (one $x)) (tensor:layout (down (- $s 1)))))
(= (twin (down $s))
   (if (== $s 0) (map-atom (1 2) $x (one $x)) (twin (down (- $s 1)))))
!(tensor:layout (down 4000))
!(twin (down 4000))

; So it is where another operation evaluates the call.
(= (operation $s) (tensor:layout (folded $s)))
(= (equation $s) (twin (folded $s)))
!(foldl-atom (1 2 3) 0 $sum $x (+ $sum (operation $x)))
!(foldl-atom (1 2 3) 0 $sum $x (+ $sum (equation $x)))
!(foldall + (let $n (superpose (1 2 3)) (operation $n)) 0)
!(foldall + (let $n (superpose (1 2 3)) (equation $n)) 0)
!(msort (collapse (hyperpose ((operation 1) (operation 2)))))
!(msort (collapse (hyperpose ((equation 1) (equation 2)))))
!(once (superpose ((operation 1) (operation 2))))
!(once (superpose ((equation 1) (equation 2))))
!(list:sum-by operation (1 2 3))
!(list:sum-by equation (1 2 3))

; So it is inside a transaction: the operation is asked first, then the
; equations; what fits nowhere leaves no effect behind.
!(transaction (tensor:layout (mapped 2)))
!(transaction (twin (mapped 2)))
!(transaction (collapse (tensor:layout (leading 2))))
!(transaction (collapse (twin (leading 2))))
!(transaction (let 4 (tensor:layout (chosen 2)) fits))
!(transaction (let 4 (twin (chosen 2)) fits))
!(collapse (transaction (let 9 (tensor:layout (chosen 2)) fits)))
!(collapse (transaction (let 9 (twin (chosen 2)) fits)))
!(pair (times chosen) (times chosen-twin))
!(transaction (tensor:layout (down 4000)))
!(transaction (twin (down 4000)))
!(transaction (tensor:layout (tensor:from-values i64 (2) (7 8))))
!(transaction (tensor:layout (unknown 2)))

; The operation has one operand. An equation may have two; where none applies
; at that number, there is no answer.
(= (tensor:layout (mapped $s) $t) (map-atom (1 2) $x (+ $x (* $s $t))))
(= (twin (mapped $s) $t) (map-atom (1 2) $x (+ $x (* $s $t))))
!(tensor:layout (mapped 2) 3)
!(twin (mapped 2) 3)
!(collapse (tensor:layout (unknown 2) 3))
!(collapse (twin (unknown 2) 3))

; Where the operation applies, it answers. The library has equations beside
; its own operations as well: the operation adds with sum, an equation adds with
; a function of this program.
!(tensor:layout (tensor:from-values i64 (2) (7 8)))
(= (minus $x $y) (- $x $y))
!(tensor:inspect (tensor:from-coordinates (2) (tensor:from-values index (3) (1 0 1))
                                              (tensor:from-values i64 (3) (7 2 3)) sum))
!(tensor:inspect (tensor:from-coordinates (2) (tensor:from-values index (3) (1 0 1))
                                              (tensor:from-values i64 (3) (7 2 3)) (combine minus)))

; What neither the operation nor an equation takes stays as it is.
!(tensor:layout (unknown 2))
