; PeTTa's integer constraints in every build.  With all inputs known an
; operation computes; a linear equation in one unknown is solved, or has no
; answer when the unknown's coefficient does not divide; with more unknowns,
; or across a non-linear operation, the constraint waits until its
; variables are bound.  A reified comparison answers true and posts its
; constraint, or false when the constraint cannot hold.
(= (outcome $x) (case $x (((Error $formal $context) (error $formal)) ($value $value))))
!(#+ 2 3)
!(#- 2 3)
!(#* 2 3)
!(#div -7 2)
!(#// -7 2)
!(#mod -7 2)
!(#min 2 3)
!(#max 2 3)
!(#+ (+ 1 2) 3)
!(#< 2 3)
!(#> 2 3)
!(#= 2 2)
!(#\= 2 2)
!(let 5 (#+ $x 3) $x)
!(let 5 (#+ 3 $x) $x)
!(let 5 (#- $x 3) $x)
!(let 5 (#- 3 $x) $x)
!(let 6 (#* $x 3) $x)
!(let 6 (#* 3 $x) $x)
!(let 6 (#+ $x $x) $x)
!(let 0 (#* $x 0) done)
!(collapse (let 7 (#* $x 3) $x))
!(collapse (let 7 (#+ $x $x) $x))
!(collapse (#div 7 0))
!(let $r (#+ $x $y) (let $x 2 (let $y 3 $r)))
!(let $r (#+ $x $y) (let $r 5 (let $x 2 $y)))
!(collapse (let $r (#+ $x $y) (let $x 2 (let $y 3 (let $r 6 bad)))))
!(let $r (#* $x $y) (let $x 2 (let $y 3 $r)))
!(let 3 (#div $x 2) (let $x 7 ok))
!(collapse (let 3 (#div $x 2) (let $x 8 ok)))
!(let $t (#< $x 3) (let $x 1 $t))
!(collapse (let $t (#< $x 3) (let $x 5 $t)))
!(let $t (#= $x 3) ($t $x))
!(let false (#< 1 2) no-constraint)
(= (g $X $Y $Z) (append ((#+ $X $Z)) $Y))
!(let (g $X $Y 35) (42 2 3) ($X $Y))
!(let* (($r (#+ $x 35)) ($r 42)) $x)
!(let* (($r (#+ $x 1)) ($_ (translatePredicate (#< $r 3))) ($x 1)) yes)
!(collapse (let* (($r (#+ $x 1)) ($_ (translatePredicate (#< $r 3))) ($x 5)) no))
!(outcome (catch (#+ 1.5 2)))
!(outcome (catch (#< a 2)))
; A failed bound must be restored before the next value is tried.
(= (check-bounds $n $v)
   (if (== $n 0)
       (let $v (superpose (4 0 1 4)) $v)
       (let $_ (#< $v (+ $n 2))
         (check-bounds (- $n 1) $v))))
!(collapse (check-bounds 512 $x))
; The same bad operand at posting and at a later binding has different
; diagnostics. An arithmetic expression cannot replace an integer either.
!(outcome (catch (#> true 0)))
!(outcome (catch (let* (($_ (#> $r 0)) ($r true)) ok)))
!(outcome (catch (let* (($_ (#> $r 0)) ($r (quote (+ 1 2)))) ok)))
!(outcome (catch (let* (($_ (#> $r 0)) ($r 1.5)) ok)))
!(outcome (catch (let* (($_ (#> $r 0)) ($r $z) ($z val)) ok)))
!(outcome (catch (let* (($_ (#< $x $y)) ($x 2) ($y oops)) ok)))
!(outcome (catch (let* (($z (#+ 2 $x)) ($z bad)) ok)))
!(outcome (catch (let* (($z (#+ 2 $x)) ($x bad)) ok)))
!(outcome (catch (let* (($z (#+ 2 $x)) ($x 4)) $z)))
!(outcome (catch (let* (($_ (#> $r 0)) ($r (bind! &cell (new-state 1)))) ok)))
!(outcome (catch (get-state &cell)))

; A plain Space cannot carry a pending check. Refuse the whole batch
; before its first item. The error belongs to the branch doing the write.
!(outcome (catch (let True (#> $x 3) (add-atom &self (large $x)))))
!(outcome (catch (let True (#> $x 3) (let $alias $x (add-atom &self (large $alias))))))
!(outcome (catch (let True (#> $x 3) (add-atoms &self ((written first) (large $x))))))
!(outcome (catch (let True (#> $x 3)
    (transaction (let $_ (add-atom &self (written prior)) (add-atom &self (large $x)))))))
!(collapse (match &self (written $which) $which))
!(collapse (match &self (large 1) forbidden))
!(collapse (let True (#> $x 3) (let $f add-atom ($f &self (large $x)))))
!(collapse (match &self (large 1) forbidden))

; A fresh variable is unconstrained, and a checked ground result is safe.
!(let True (#> $x 3) (add-atom &self (pair $other $other)))
!(collapse (match &self (pair a b) forbidden))
!(collapse (match &self (pair a a) equal))
!(let True (#> $x 3) (let $x 5 (add-atom &self (large $x))))
!(collapse (match &self (large $y) $y))

; A posted comparison tests each later candidate independently.
; A malformed comparison written directly still raises.
(owner 5 no)
(owner ann yes)
(owner 7 maybe)
(owner 1 small)
(owner 5.0 float)
!(collapse (let true (#> $x 3) (match &self (owner $x $y) $y)))
!(collapse (let True (#> $x 3) (let $x (superpose (ann 4 5.0 6)) $x)))
!(outcome (catch (#> ann 3)))
!(outcome (catch (let $x ann (#> $x 3))))
!(collapse (let* (($answer (#+ $x 1)) ($x (superpose (4 ann 7)))) $answer))

; The last row and the sole alternative can be refused, even after
; aliasing. A value that looks like arithmetic is still a value.
!(collapse (let true (#> $x 3) (let $x (superpose (4 ann)) $x)))
!(collapse (let true (#> $x 3) (let $x (superpose (ann)) $x)))
!(collapse (let* (($_ (#> $x 3)) ($x $y) ($y (superpose (bad 4 6)))) $x))
!(collapse (let true (#> $x 3) (let $x (superpose ((quote (+ 1 4)) (+ 1 4))) $x)))
!(collapse (let* (($_ (#> $x 3)) ($ys (quote (bad 7 ann))) ($x (superpose $ys))) $x))

; An enclosing choice does not make an explicit bad binding a failed
; alternative. Nor may selection hide a malformed comparison in its code.
!(outcome (catch (collapse (let true (#> $x 3)
    (let $other (superpose (p q)) (let $x ann $other))))))
!(outcome (catch (collapse (let true (#> $x 3)
    (match &self (owner $k $y) (let $x ann $y))))))
!(outcome (catch (collapse (let true (#> $x 3)
    (let $x (superpose (4 (#> ann 3))) $x)))))
