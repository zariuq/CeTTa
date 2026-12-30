; What lib/gslt/petta/outside_he.metta answers for the judgments that langdef/basis/HE.module
; leaves open: spaces, states, names, the library of the program, and how atoms are written.
; What is expected is what CeTTa's HE answers, and the reference interpreter of HE except where
; a comment says so.
!(import! &self "he_programs.metta")

; ---- the space of the program ----
!(program (quote ((fact alpha 10)
                  (fact beta 20)
                  (fact beta 20)
                  (= (double $x) (+ $x $x)))))
!(asks (quote (match &self (fact beta $v) $v)) ("20" "20"))
!(asks (quote (match &self (fact gamma $v) $v)) ())
!(asks (quote (match &self (, (fact $a 10) (fact $b 20)) ($a $b))) ("(alpha beta)" "(alpha beta)"))
!(asks (quote (match &self (fact $a 10) (double 4))) ("8"))
!(asks (quote (remove-atom &self (fact beta 20))) ("()"))
!(asks (quote (match &self (fact beta $v) $v)) ("20"))
!(asks (quote (add-atom &self (fact gamma (+ 1 2)))) ("()"))
!(asks (quote (match &self (fact gamma $v) (quote $v))) ("(quote (+ 1 2))"))
!(asks (quote (match &self (fact gamma $v) $v)) ("3"))
!(asks (quote (match foo (fact gamma $v) $v)) ("(Error (match foo (fact gamma $v1) $v1) match expects a space as the first argument)"))

; ---- another space ----
!(program (quote ((= (double $x) (+ $x $x)))))
!(asks (quote (bind! &s (new-space))) ("()"))
!(asks (quote (add-atom &s (p 1))) ("()"))
!(asks (quote (add-atom &s (= (double $x) (twice $x)))) ("()"))
!(asks (quote (add-reduct &s (p (+ 1 2)))) ("()"))
!(asks (quote (let $all (collapse (get-atoms &s)) (size-atom $all))) ("3"))
!(asks (quote (match &s (p $x) $x)) ("1" "3"))
!(asks (quote (match &s (= (double 2) $r) $r)) ("(twice 2)"))
!(asks (quote (double 2)) ("4"))
!(asks (quote (evalc (double 2) &s)) ("(twice 2)"))
!(asks (quote (unify &s (p 1) yes no)) ("yes"))
!(asks (quote (unify &s (p 5) yes no)) ("no"))
!(asks (quote (unify (a $x) (a b) $x no)) ("b"))
!(asks (quote (unify (a b) (a c) yes no)) ("no"))

; ---- states ----
!(asks (quote (bind! &c (new-state 1))) ("()"))
!(asks (quote (get-state &c)) ("1"))
!(asks (quote (change-state! &c (+ 1 1))) ("(State 2)"))
!(asks (quote (get-state &c)) ("2"))
!(asks (quote (change-state! &c "two")) ("(Error (change-state! (State 2) \"two\") (BadArgType 2 Number String))"))
!(asks (quote (get-type &c)) ("(StateMonad Number)"))
!(asks (quote (let $s (new-state 10) (let $_ (change-state! $s 11) (get-state $s)))) ("11"))
!(asks (quote (== (new-state 1) (new-state 1))) ("True"))
!(asks (quote (== (new-state 1) (new-state 2))) ("False"))

; ---- the library belongs to the program and is not in another space ----
!(program (quote ()))
!(asks (quote (bind! &s (new-space))) ("()"))
; The reference interpreter leaves `(evalc (id 5) &s)` as it is, and has no `let` there.
!(asks (quote (evalc (id 5) &s)) ("(id 5)"))
!(asks (quote (evalc (id 5) &self)) ("5"))
!(asks (quote (metta (+ 1 2) %Undefined% &s)) ("3"))
!(asks (quote (metta (let $x 1 $x) %Undefined% &s)) ("1"))

; ---- how atoms are written ----
!(program (quote ()))
!(asks (quote 2.0) ("2.0"))
!(asks (quote -7) ("-7"))
!(asks (quote 1267650600228229401496703205376) ("1267650600228229401496703205376"))
!(asks (quote "a\"b") ("\"a\\\"b\""))
!(asks (quote (f $x $y $x)) ("(f $v1 $v2 $v1)"))

; ---- a program ends at the first error that is an answer ----
!(program (quote ()))
!(outside:ask (quote (superpose ((/ 1 0) (+ 1 1)))))
!(says (get-state &outside-halted) False)
!(outside:ask (quote (/ 1 0)))
!(says (get-state &outside-halted) True)
!(outside:atom (quote (fact late)))
!(asks (quote (match &self (fact $x) $x)) ())
!(program (quote ((fact early))))
!(asks (quote (match &self (fact $x) $x)) ("early"))

!(asked 44)
