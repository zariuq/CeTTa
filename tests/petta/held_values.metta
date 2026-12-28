; What a variable holds is a value wherever its code runs.  (boom) stands for a letter that
; somebody else has written: naming it must never run it.
(= (boom) (let $_ (println! BOOM) bang))
(= (show $x) (println! (shown $x)))

; A function that is handed a function and a letter, and uses the letter in a function
; that is written in its body, as the ledger does with the letters it keeps.
(= (inc $x) (+ $x 1))
(= (each $f $letter) (let $u ($f 1) ((|-> ($z) (kept $z $u $letter)) 1)))
(= (all-of $f $letter) (map-atom (1 2) $m ((|-> ($z) (kept $z ($f $m) $letter)) $m)))
!(show (each inc (quote (boom))))
!(show (each (|-> ($a) (* $a 10)) (quote (boom))))
!(let $letter (quote (from (boom))) (show (each inc $letter)))
!(show (all-of inc (quote (boom))))

; A function that is written where it is applied is called directly, whatever it takes from
; around it: an error in it reaches the catch around the call.  A call through a variable or
; through another call's answer keeps its error to itself.
(= (closed) (println! (caught closed (catch ((|-> ($z) (/ 1 $z)) 0)))))
(= (captures $v) (println! (caught captures (catch ((|-> ($z) (/ $v $z)) 0)))))
(= (two $v) (println! (caught two (catch ((|-> ($x $z) (/ $v $z)) 0 0)))))
(= (staged $v) (println! (caught staged (catch (((|-> ($x $z) (/ $v $z)) 0) 0)))))
(= (by-let $v) (println! (caught by-let (catch ((let $u 1 (|-> ($z) (/ $u $z))) 0)))))
(= (nullary $v) (println! (caught nullary (catch ((|-> () (/ $v 0)))))))
(= (operand $v) (println! (caught operand (catch (+ 1 ((|-> ($z) (/ $v $z)) 0))))))
(= (in-progn $v) (progn (println! (caught in-progn (catch ((|-> ($z) (/ $v $z)) 0)))) done))
(= (through-variable $v) (let $f (|-> ($z) (/ $v $z)) (println! (caught through-variable (catch ($f 0))))))
(= (through-call $v) (println! (caught through-call (catch (((|-> ($x) (|-> ($z) (/ $v $z))) 5) 0)))))
(= (through-if $v) (println! (caught through-if (catch ((if (== 1 1) (|-> ($z) (/ $v $z)) no) 0)))))
!(collapse (closed))
!(collapse (captures 1))
!(collapse (two 1))
!(collapse (staged 1))
!(collapse (by-let 1))
!(collapse (nullary 1))
!(collapse (operand 1))
!(collapse (in-progn 1))
!(progn (println! (caught top (catch ((|-> ($z) (/ 1 $z)) 0)))) done)
!(let $v 1 (progn (println! (caught top-let (catch ((|-> ($z) (/ $v $z)) 0)))) done))
!(println! (kept-to-themselves (collapse (through-variable 1)) (collapse (through-call 1)) (collapse (through-if 1))))

; In a text that eval runs a function closes over what is around it as in the program's own
; text: what it takes is a value in it.  A text that is put into a text is code.
(= (ev $text) (eval $text))
!(show (ev (quote (let $v (quote (boom)) ((|-> ($z) (pair $z $v)) 1)))))
!(show (ev (quote (let $v (quote (boom)) (let $f (|-> ($z) (pair $z $v)) ($f 1))))))
!(show (ev (quote (let $v (quote (boom)) (map-atom (1 2) $z (pair $z $v))))))
!(show (ev (quote (let $v (quote (boom)) ((|-> ($z) ((|-> ($w) (triple $w $z $v)) 2)) 1)))))
!(show (ev (quote (catch ((|-> ($z) (/ 1 $z)) 0)))))
!(let $text (quote ((|-> ($z) (pair $z (boom))) 1)) (show (ev $text)))
; The variables of a text are the text's, and the calls of a function in it share them; in
; the program's own text a variable that only the function names is the function's.
!(show (collapse (ev (quote (let $f (|-> ($x) (let $t $x $t)) (both ($f 1) ($f 2)))))))
!(show (collapse (let $f (|-> ($x) (let $t $x $t)) (both ($f 1) ($f 2)))))

; In a branch of its own each form reads its variables as elsewhere.
(= (branch-progn $v) (hyperpose ((progn 1 (println! (w $v))))))
(= (branch-prog1 $v) (hyperpose ((prog1 (println! (w $v)) 1))))
(= (branch-append $v) (hyperpose ((append ((l $v)) ((r $v))))))
(= (branch-map $v) (hyperpose ((progn 1 (map-atom (1 2) $m (pr $m $v))))))
(= (branch-quote $v) (hyperpose ((progn 1 (quote (q $v (+ 1 2)))))))
!(show (collapse (branch-progn (quote (boom)))))
!(show (collapse (branch-prog1 (quote (boom)))))
!(show (collapse (branch-append (quote (boom)))))
!(show (collapse (branch-map (quote (boom)))))
!(show (collapse (branch-quote (quote (boom)))))
