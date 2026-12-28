; What a parameter holds is a value in the code of a transform, as in a function's body and
; in the template of match: the code that is written there runs, the value does not.
; The authored libraries can not say so: as functions they are handed a template with the
; values already written into it.  So this program is for the native step alone.
!(import! &self (library lib_transform))
(= (boom) (let $_ (println! BOOM) bang))
(= (saw $x) (seen $x))
!(bind! &s (new-space))
!(add-atom &s (n 1))
!(add-atom &s (n 2))

; the template
(: written (-> Atom %Undefined%))
(= (written $atom) (transform &s () (made $atom (+ 1 1))))
(= (called $x) (transform &s (read (n 1)) (saw $x)))
(= (by-match $x) (match &s (n 1) (saw $x)))
!(template (collapse (written (+ 1 2))) (collapse (written (boom))))
!(template-call (collapse (called (quote (boom)))) (collapse (by-match (quote (boom)))))
; run on demand, and bound by a let in the template
(= (on-demand $x) (transform &s (read (n 1)) (ran (eval $x))))
(= (by-let $x) (transform &s (read (n 1)) (let $y $x (saw $y))))
!(template-eval (collapse (on-demand (quote (+ 1 2)))))
!(template-let (collapse (by-let (quote (boom)))))
; the template that is the parameter, and parts of a comma body
(= (alone $x) (transform &s (read (n 1)) $x))
(= (parts $x) (transform &s (read (n 1)) (, (saw $x) (+ 1 1))))
!(template-alone (collapse (alone (quote (boom)))))
!(template-parts (collapse (parts (quote (boom)))))

; a question
(= (asked $x) (transform &s (, (read (n 1)) (let $r (saw $x))) (answer $r)))
(= (compared $x) (transform &s (, (read (n $n)) (let True (== $x (quote (boom))))) (equal $n)))
!(question (collapse (asked (quote (boom)))))
!(question-compares (collapse (compared (quote (boom)))) (collapse (compared other)))

; A function that is written in the template or in a question closes over what is around it,
; and what only it names is its own, as in the template of match.
(= (by-functions $x) (transform &s (, (read (n $n)) (let $r ((|-> ($z) (triple $z $n $x)) 5))) ((|-> ($w) (made $w $r $n)) 6)))
!(functions (sort-atom (collapse (by-functions (quote (boom))))))
!(own-in-match (collapse (match &s (n 1) (let $f (|-> ($x) (let $t $x $t)) (both ($f 1) ($f 2))))))
!(own-in-template (collapse (transform &s (read (n 1)) (let $f (|-> ($x) (let $t $x $t)) (both ($f 1) ($f 2))))))
!(own-in-question (collapse (transform &s (, (read (n 1)) (let $r (let $f (|-> ($x) (let $t $x $t)) (both ($f 1) ($f 2))))) (got $r))))

; the first answer alone
(= (first-alone $x) (once (transform &s (read (n $n)) (saw $x))))
!(once-template (first-alone (quote (boom))))

; in a parallel branch
(= (branches $x) (hyperpose ((transform &s (read (n 1)) (saw $x)) (saw (other $x)))))
!(branch-template (sort-atom (collapse (branches (quote (boom))))))

; what goes to a space is stored as it stands
!(bind! &out (new-space))
(= (stored $x) (transform &s (take (n 2)) (kept $x (+ 1 1)) &out))
!(to-a-space (collapse (stored (quote (boom)))))
!(stored-atoms (collapse (get-atoms &out)))
