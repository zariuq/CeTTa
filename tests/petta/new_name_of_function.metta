; A function can get its name at run time, from a text that brings a name
; nobody has named before.  It is a function like any other then: called at
; once or later, defined twice, removed again, typed, in a space of its own.
;
; The new names of this file stand inside strings only: the reader numbers
; every other name of a file before the first form runs.
(= (run $text) (let $code (sread $text) (eval $code)))
(= (learn $text) (let $rule (sread $text) (add-atom &self $rule)))
(= (forget $text) (let $rule (sread $text) (remove-atom &self $rule)))
(= (ask $text) (let $call (sread $text) (collapse (eval $call))))

; Called at once by the text that defines it, and later by another.
!(run "(progn (add-atom &self (= (at-once $x) (+ $x 1))) (at-once 1))")
!(ask "(at-once 2)")
!(learn "(= (later $x) (+ $x 1))")
!(ask "(later 1)")
!(ask "(maplist later (1 2 3))")

; Without an argument, for one argument only, for part of its arguments.
!(learn "(= (nothing-asked) answer)")
!(ask "(nothing-asked)")
!(learn "(= (at-seven 7) seven)")
!(ask "((at-seven 7) (collapse (at-seven 8)))")
!(learn "(= (partly $x $y) (- $x $y))")
!(ask "(let $rest (partly 5) ($rest 3))")

; Defined twice, taken back one after the other, and defined anew.
!(learn "(= (twice $x) (one $x))")
!(learn "(= (twice $x) (two $x))")
!(ask "(twice 1)")
!(forget "(= (twice $x) (one $x))")
!(ask "(twice 1)")
!(forget "(= (twice $x) (two $x))")
!(ask "(twice 1)")
!(learn "(= (twice $x) (three $x))")
!(ask "(twice 1)")

; It calls itself, and it calls one that gets its rule only later: inside
; another term, as the last thing it does, and to give its result a name.
!(learn "(= (down $n) (if (== $n 0) landed (down (- $n 1))))")
!(ask "(down 100)")
!(learn "(= (outer-in $x) (got (inner $x)))")
!(learn "(= (outer-last $x) (inner $x))")
!(learn "(= (outer-let $x) (let $y (inner $x) (got $y)))")
!(ask "((outer-in 1) (outer-last 1) (outer-let 1))")
!(ask "((outer-in 2) (outer-last 2) (outer-let 2))")
!(ask "((outer-in 3) (outer-last 3) (outer-let 3))")
!(learn "(= (inner $x) (+ $x 1))")
!(ask "((outer-in 1) (outer-last 1) (outer-let 1))")

; Its type comes first, or after it: an Atom is handed over as it stands.
!(learn "(: typed-first (-> Atom Atom))")
!(learn "(= (typed-first $x) (given $x))")
!(ask "(typed-first (+ 1 2))")
!(learn "(= (typed-after $x) (given $x))")
!(ask "(typed-after (+ 1 2))")
!(learn "(: typed-after (-> Atom Atom))")
!(ask "(typed-after (+ 1 2))")

; The name was a word in a fact before it was a function's.
!(learn "(likes seen-first tea)")
!(learn "(= (seen-first $x) (+ $x 1))")
!(ask "((seen-first 1) (collapse (match &self (likes seen-first $what) $what)))")

; Learnt in a transaction: there at once and afterwards, or not at all.
!(transaction (run "(progn (add-atom &self (= (in-step $x) (+ $x 1))) (in-step 1))"))
!(ask "(in-step 2)")
!(transaction (let $ok (learn "(= (undone $x) (+ $x 1))") (let $in (ask "(undone 1)") (progn (println! (inside $in)) (empty)))))
!(ask "(undone 1)")

; In a space of its own: this one's callers do not know it.
!(let $there (new-space)
   (let $rule (sread "(= (elsewhere $x) (+ $x 1))")
     (let $ok (add-atom $there $rule)
       (let $call (sread "(elsewhere 1)")
         ((collapse (evalc $call $there)) (collapse (eval $call)))))))

; Learnt by branches that run beside each other.
!(msort (collapse (hyperpose
    ((let $ok (learn "(= (branch-a $x) (a $x))") (ask "(branch-a 1)"))
     (let $ok (learn "(= (branch-b $x) (b $x))") (ask "(branch-b 1)"))
     (let $ok (learn "(= (branch-c $x) (c $x))") (ask "(branch-c 1)"))
     (let $ok (learn "(= (branch-d $x) (d $x))") (ask "(branch-d 1)"))))))
!(ask "((branch-a 2) (branch-b 2) (branch-c 2) (branch-d 2))")
