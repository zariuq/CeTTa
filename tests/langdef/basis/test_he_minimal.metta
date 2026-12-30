; Minimal MeTTa by langdef/basis/HEMinimal.module: an instruction does one step and evaluates none
; of its operands. What is expected is what CeTTa's HE answers. The reference interpreter of HE
; has the same answers except where a comment says so.
!(import! &self "he_programs.metta")

; ---- function and return ----
!(asks (quote (function (return 7))) ("7"))
!(asks (quote (function (return (+ 1 2)))) ("(+ 1 2)"))
!(asks (quote (return (+ 1 2))) ("(return 3)"))
; The reference interpreter names the last instruction and not the call: (Error (+ 1 2) NoReturn).
!(asks (quote (function (+ 1 2))) ("(Error (function (+ 1 2)) NoReturn)"))
!(asks (quote (function (empty))) ("(Error (function (empty)) NoReturn)"))
!(asks (quote (function (return Empty))) ())
!(asks (quote (function (return NotReducible))) ("(function (return NotReducible))"))
!(asks (quote (let $r (return (+ 1 2)) (function $r))) ("3"))

; ---- eval and chain ----
!(program (quote ((= (pick) A)
                  (= (pick) B)
                  (= (loops $n) (function (chain (eval (< $n 1)) $end (unify $end True (return done) (chain (eval (- $n 1)) $m (chain (eval (loops $m)) $r (return $r))))))))))
!(asks (quote (eval (+ 1 2))) ("3"))
!(asks (quote (function (chain (eval (+ 1 2)) $x (return (got $x))))) ("(got 3)"))
!(asks (quote (function (chain (eval (+ (+ 1 2) 3)) $x (return (got $x))))) ("(got NotReducible)"))
!(asks (quote (function (chain (eval (unknown 7)) $x (return (got $x))))) ("(got NotReducible)"))
!(asks (quote (function (chain (eval 5) $x (return (got $x))))) ("(got NotReducible)"))
!(asks (quote (function (chain (eval (empty)) $x (return (got $x))))) ("(got Empty)"))
!(asks (quote (function (chain (eval (superpose (1 2))) $x (return (got $x))))) ("(got 1)" "(got 2)"))
!(asks (quote (function (chain (function (return Empty)) $x (return (got $x))))) ("(got Empty)"))
!(asks (quote (chain (function (return Empty)) $x (quote $x))) ("(quote Empty)"))
!(asks (quote (let $x (function (return Empty)) (quote $x))) ())
!(asks (quote (function (chain (metta (empty) %Undefined% &self) $x (return (got $x))))) ())
!(asks (quote (function (chain (+ 1 2) $x (return (got $x))))) ("(got (+ 1 2))"))
!(asks (quote (chain (eval (+ 1 2)) $x (chain (eval (+ $x 10)) $y (pair $x $y)))) ("(pair 3 13)"))
!(asks (quote (function (chain (function (chain (eval (+ 1 2)) $x (return $x))) $x (return (got $x))))) ("(got 3)"))
!(asks (quote (function (chain (eval (pick)) $x (return (got $x))))) ("(got A)" "(got B)"))
!(asks (quote (loops 3)) ("done"))

; ---- a chain writes its value where its variable stands, and no other value comes there ----
!(program (quote ((= (over $y $x) (function (chain (eval (+ $x 1)) $y (return $y)))))))
!(asks (quote (function (chain (unify $x A B refused) $x (return $x)))) ("B"))
!(asks (quote (function (chain (unify $x A B refused) $r (return (pair $r $x))))) ("(pair B A)"))
!(asks (quote (function (chain (unify $x A B refused) $y (chain (unify C C D refused) $x (return (pair $x $y)))))) ("(pair D B)"))
; The reference interpreter has other words for this error.
!(asks (quote (chain 5 $y (chain 5 $y (P $y)))) ("(Error (chain 5 5 (P 5)) IncorrectNumberOfArguments)"))
!(asks (quote (over $z 5)) ("6"))
!(asks (quote (over 1 5)) ("(Error (over 1 5) NoReturn)"))

; ---- unify gives its branch as it is written, and a function goes on with it ----
!(asks (quote (function (chain (unify A A (eval (+ 1 2)) none) $x (return $x)))) ("(eval (+ 1 2))"))
!(asks (quote (function (unify A A (chain (eval (+ 1 2)) $x (return $x)) none))) ("3"))
!(asks (quote (metta (function (return (+ 5 10))) Atom &self)) ("(function (return (+ 5 10)))"))
!(asks (quote (metta (function (return (+ 5 10))) %Undefined% &self)) ("(+ 5 10)"))
!(asks (quote (let $x 7 (function (return (got $x (+ 1 2)))))) ("(got 7 (+ 1 2))"))

; ---- the other instructions leave their operands ----
!(program (quote ((= (pick) A)
                  (= (pick) B))))
!(asks (quote (function (chain (unify (a b) (a $x) (+ 1 $x) none) $y (return (got $y))))) ("(got (+ 1 b))"))
!(asks (quote (function (chain (unify (a b) (c $x) (+ 1 $x) none) $y (return (got $y))))) ("(got none)"))
!(asks (quote (function (chain (cons-atom (+ 1 2) (b)) $y (return (got $y))))) ("(got ((+ 1 2) b))"))
!(asks (quote (function (chain (decons-atom ((+ 1 2) b)) $y (return (got $y))))) ("(got ((+ 1 2) (b)))"))
!(asks (quote (function (chain (decons-atom ()) $y (return (got $y))))) ("(got (Error (decons-atom ()) expected: (decons-atom (: <expr> Expression)), found: (decons-atom ())))"))
!(asks (quote (function (chain (metta (+ 1 2) %Undefined% &self) $y (return (got $y))))) ("(got 3)"))
!(asks (quote (function (chain (context-space) $y (return (got $y))))) ("(got ModuleSpace(GroundingSpace-top))"))
!(asks (quote (function (chain (evalc (pick) &self) $y (return (got $y))))) ("(got A)" "(got B)"))

; ---- all answers of an instruction ----
!(program (quote ((= (pick) A)
                  (= (pick) B))))
!(asks (quote (function (chain (collapse-bind (eval (pick))) $all (chain (superpose-bind $all) $one (return (got $one)))))) ("(got A)" "(got B)"))
!(asks (quote (function (chain (collapse-bind (eval (empty))) $all (return (got $all))))) ("(got ())"))

!(asked 45)
