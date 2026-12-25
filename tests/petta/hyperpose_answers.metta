; An answer of a hyperpose branch binds the caller's variables the branch
; binds, as SWI-PeTTa's concurrent_and copies each answer back and unifies
; it; a collection of the answers binds nothing outside it. The answers are
; SWI-PeTTa's, on one thread and on several.
!(let $v (hyperpose ((let $x 1 ok))) ($v $x))
!(sort-atom (collapse (let $v (hyperpose ((let $x 1 ok) (let $x 2 ok))) $x)))
!(msort (collapse (let $v (hyperpose ((let $x 1 a) (let $y 2 b))) ($v $x $y))))
!(let $v (once (hyperpose ((let $x 1 ok)))) ($v $x))
!(sort-atom (collapse (hyperpose ((let $x 1 $x) (let $x 2 $x)))))
!(let* (($v (collapse (hyperpose ((let $x 1 ok))))) ($x 7)) ($v $x))
!(msort (collapse (let $v (hyperpose ((let ($p $q) (a b) ok) (let ($p $q) (c d) ok))) ($p $q))))

; An error that is raised in a branch is the hyperpose's error, however deep in
; the branch; an Error that a branch answers is an answer. What another branch
; answers may come before the error or not at all, so there is none here.
(= (boom $n) (seen (/ $n 0)))
(= (outcome $o) (case $o (((Error $what $where) raised) ($answer (gave $answer)))))
(= (branches $n) (hyperpose ((boom $n) (empty))))
(= (branches-of-forms $n) (hyperpose ((case $n ((1 (boom $n)) (2 fine))) (let $x (boom $n) $x))))
!(collapse (outcome (catch (let $x (hyperpose ((boom 1) (empty))) (after $x)))))
!(collapse (outcome (catch (let $x (branches 1) (after $x)))))
!(collapse (outcome (catch (let $x (branches-of-forms 1) (after $x)))))
!(outcome (catch (collapse (branches 1))))
!(outcome (catch (collapse (hyperpose ((boom 1))))))
!(outcome (catch (transaction (branches 1))))
!(msort (collapse (outcome (catch (let $x (hyperpose ((Error a b) 2)) (after $x))))))
!(msort (collapse (hyperpose ((case 1 ((1 (Error a b)))) 2))))
!(collapse (hyperpose ((outcome (catch (boom 1))) (outcome (catch (seen 1))))))
