; A PeTTa expression runs where the body of an equation runs, wherever it is
; written: as a directive, as a body, as what an operation evaluates. Many
; forms below stand first as a directive and then as a body: the answers are
; the same.
(= (value) (cons + (1 2)))
(= (one $n) (got $n))
(= (both $x $y) (pair $x $y))
(= (related 1) one)
(= (related 2) two)

; An Error is a value like any other.
(= (after-error) (progn (Error a b) 7))
!(progn (Error a b) 7)
!(after-error)
(= (matched-error) (switch (Error a b) (((Error $x $y) (caught $x $y)) ($other $other))))
!(switch (Error a b) (((Error $x $y) (caught $x $y)) ($other $other)))
!(matched-error)
(= (written-error) (Error (+ 1 1) (+ 2 2)))
!(Error (+ 1 1) (+ 2 2))
!(written-error)
(= (dropped-error) (nop (Error a b)))
!(nop (Error a b))
!(dropped-error)
(= (branch-error) (msort (collapse (hyperpose ((Error a b) 3)))))
!(msort (collapse (hyperpose ((Error a b) 3))))
!(branch-error)
!(collapse (Error a b))
!(collapse (superpose ((Error a b) 3)))
!(map-atom (1 2) $n (Error $n b))
; What is raised is no value: the answer is what catches it.
!(case (catch (+ 1 x)) (((Error $what $where) caught) ($other (missed $other))))
!(case (catch (switch (+ 1 x) (($any $any)))) (((Error $what $where) caught) ($other (missed $other))))

; A computed value is not evaluated again, though it looks like a call.
(= (chosen) (let $v (value) (switch 1 ((1 $v)))))
!(let $v (value) (switch 1 ((1 $v))))
!(chosen)
(= (taken-apart) (let $v (value) (switch $v ((($f $x $y) (parts $x $y))))))
!(let $v (value) (switch $v ((($f $x $y) (parts $x $y)))))
!(taken-apart)
(= (returned) (let $v (value) (function (chain $v $x (return $x)))))
!(let $v (value) (function (chain $v $x (return $x))))
!(returned)
(= (in-an-arm) (let $v (value) (catch (collapse (hyperpose ((case 1 ((1 $v) ($w no)))))))))
!(let $v (value) (catch (collapse (hyperpose ((case 1 ((1 $v) ($w no))))))))
!(in-an-arm)
(= (in-a-lambda) ((|-> ($v) (function (chain (pair $v (+ 1 2)) $x (return $x)))) (value)))
!((|-> ($v) (function (chain (pair $v (+ 1 2)) $x (return $x)))) (value))
!(in-a-lambda)
; So it is in an operation inside another of the same name.
(= (inside) (let $v (value) (nop (nop (println! (both $v (one 1)))))))
!(let $v (value) (nop (nop (println! (both $v (one 1))))))
!(inside)
(= (branch-inside) (let $v (value) (hyperpose ((hyperpose ((both $v (one 1))))))))
!(let $v (value) (hyperpose ((hyperpose ((both $v (one 1)))))))
!(branch-inside)

; A value and what is written beside it are told apart also where the two are
; spelled alike: the value stays, the call is evaluated, the pattern matches.
!(let $v (quote (one 1)) (collapse (superpose ($v (one 1)))))
!(let $v (quote (one 1)) (collapse (superpose ((one 1) $v))))
!(let $v (quote (one 1)) (msort (collapse (hyperpose ($v (one 1))))))
!(let $v (quote (one 1)) (switch 1 ((1 ($v (one 1))))))
!(let $v (quote (one 1)) (switch $v (((one 1) (matched $v (one 1))) ($other no))))
!(let $v (quote (one 1)) (case $v (((one 1) (matched $v (one 1))) ($other no))))
!(let $v (quote (one 1)) (case (one 1) ((($f 1) (head $f $v)) ($other no))))
!(let $v (quote (one 1)) (assertEqual $v (one 1)))
!(let $v (quote (one 1)) (assertEqual (one 1) $v))
!(let $v (quote (one 1)) (assertEqual $v $v))
!(let $v (quote (one 1)) (assertEqual (one 1) (one 1)))
!(let $v (quote (one 1)) (map-atom ($v 2) $x (both $x (one 1))))
!(let $v (quote (one 1)) (foldl-atom (1 2) $v $state $x (both $state (one 1))))
; A name that is no operation with this many operands is data: its elements are
; evaluated, the value is not.
!(let $v (quote (one 1)) (assertEqual $v))
!(let $v (quote (one 1)) (collapse (one 1) $v))

; evalc, metta and collapse-bind run an operand that is a value; what is
; written there runs once.
!(let $v (quote (one 1)) (evalc $v &self))
!(evalc (let $v (quote (one 1)) $v) &self)
!(let $v (quote (one 1)) (metta $v %Undefined% &self))
!(metta (let $v (quote (one 1)) $v) %Undefined% &self)
!(let $v (quote (one 1)) (let $answers (collapse-bind $v) (superpose-bind $answers)))
!(let $answers (collapse-bind (let $v (quote (one 1)) $v)) (superpose-bind $answers))

; A cut in the code that they run commits the choices of that code, as in what
; eval runs, and none of whoever runs it; a cut after it commits the equation.
(= (cut-in-evalc) (let $x (superpose (1 2)) (let $y (evalc (let $z (superpose (a b)) (let $_ (cut) $z)) &self) ($x $y))))
(= (cut-in-evalc) more)
!(collapse (cut-in-evalc))
(= (cut-in-metta) (let $x (superpose (1 2)) (let $y (metta (let $z (superpose (a b)) (let $_ (cut) $z)) %Undefined% &self) ($x $y))))
(= (cut-in-metta) more)
!(collapse (cut-in-metta))
(= (cut-in-eval) (let $x (superpose (1 2)) (let $y (eval (let $z (superpose (a b)) (let $_ (cut) $z))) ($x $y))))
(= (cut-in-eval) more)
!(collapse (cut-in-eval))
(= (cut-after-evalc) (let $x (superpose (1 2)) (let $y (evalc (superpose (a b)) &self) (let $_ (cut) ($x $y)))))
(= (cut-after-evalc) more)
!(collapse (cut-after-evalc))
(= (cut-after-metta) (let $x (superpose (1 2)) (let $y (metta (superpose (a b)) %Undefined% &self) (let $_ (cut) ($x $y)))))
(= (cut-after-metta) more)
!(collapse (cut-after-metta))
; What the code does is done once.
!(evalc (progn (add-atom &self (seen evalc)) (cut) done) &self)
!(metta (progn (add-atom &self (seen metta)) (cut) done) %Undefined% &self)
!(msort (collapse (match &self (seen $by) $by)))

; Evaluating a call binds its variables for what follows.
(= (bound-by-evalc) (let $y (evalc (related $x) &self) ($x $y)))
!(let $y (evalc (related $x) &self) ($x $y))
!(bound-by-evalc)
(= (bound-by-metta) (let $y (metta (related $x) %Undefined% &self) ($x $y)))
!(let $y (metta (related $x) %Undefined% &self) ($x $y))
!(bound-by-metta)
(= (bound-in-a-branch) (let $y (once (hyperpose ((let $x 1 ok)))) ($x $y)))
!(let $y (once (hyperpose ((let $x 1 ok)))) ($x $y))
!(bound-in-a-branch)
!(let $x 5 (let $y (once (hyperpose ((let $x 1 ok)))) ($x $y)))

; A function's body, as a directive and for each element of a list.
!(function (chain (+ 1 1) $y (return $y)))
!(map-atom (1 2) $x (function (chain (+ $x 1) $y (return $y))))

; An operation gives one answer after the other: the first is there though
; there is no last.
(= (numbers) 0)
(= (numbers) (+ 1 (numbers)))
!(once (switch (numbers) (($n (got $n)))))
!(once (switch 1 ((1 (numbers)))))
!(once (metta (numbers) %Undefined% &self))
!(once (evalc (numbers) &self))
!(once (function (chain (numbers) $n (return $n))))
!(once (nop (numbers)))
!(once (collapse (numbers) (numbers)))
; All of them are there where all are asked for.
!(collapse (switch (superpose (1 2)) ((1 one) (2 two))))
!(collapse (collapse (superpose (1 2)) (superpose (a b))))

; A loop that goes round through an operation is as long as any other: a
; round needs no stack of its own.
(= (down-evalc $n) (if (== $n 0) done (evalc (down-evalc (- $n 1)) &self)))
(= (down-metta $n) (if (== $n 0) done (metta (down-metta (- $n 1)) %Undefined% &self)))
(= (down-cut $n) (if (== $n 0) done (evalc (progn (cut) (down-cut (- $n 1))) &self)))
(= (down-function $n) (if (== $n 0) done (function (chain (down-function (- $n 1)) $x (return $x)))))
(= (down-switch $n) (switch $n ((0 done) ($m (down-switch (- $m 1))))))
(= (down-nop $n) (if (== $n 0) () (nop (down-nop (- $n 1)))))
(= (down-data $n) (if (== $n 0) done (let ($f $x) (assertEqual (down-data (- $n 1))) $x)))
!(down-evalc 2000)
!(down-evalc 4000)
!(down-evalc 8000)
!(down-metta 4000)
!(down-cut 4000)
!(down-function 4000)
!(down-switch 4000)
!(down-nop 4000)
!(down-data 4000)
!(transaction (down-evalc 4000))
