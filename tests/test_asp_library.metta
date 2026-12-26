; The asp library: ground answer-set programs as MeTTa data.
!(import! &self asp)
; Partial decisions. The rules left open can still have zero, one or
; several stable completions. A constraint alone cannot prove its premise.
!(asp:well-founded ((rule (win a) () ((win b))) (rule (win b) () ((win a)))
                    (rule (win b) () ((win c))) (rule (win c) () ((win d)))))
!(asp:well-founded ((rule f (x) (f)) (rule x () (y)) (rule y () (x))))
!(asp:well-founded ((rule p (q) ()) (rule q (p) ()) (rule r () (p))))
!(asp:well-founded ((rule p () ()) (choice a (p) ()) (constraint (p) (a))))
!(asp:well-founded ((rule p () ()) (constraint (p) ())))
!(asp:well-founded ((rule p () ()) (weight-rule q 9223372036854775807 ((p 9223372036854775807)) ())))
!(asp:well-founded ((rule p () ()) (disjunction (x y) (p) ()) (minimize 2 ((x 1) (p 4)) ((z 6)))))
; an even loop has two stable models
!(asp:solve ((rule p () (q)) (rule q () (p))))
!(asp:models ((rule p () (q)) (rule q () (p))))
; p :- not p has none: a certificate refutes it
!(asp:solve ((rule p () (p))))
; atoms are any ground atoms
!(asp:solve ((rule (on a) () ()) (rule (lit b) ((on a)) ())))
; a positive loop without outside support stays false
!(asp:models ((rule p (q) ()) (rule q (p) ()) (rule r () ())))
; choice rules and integrity constraints: a or b, not both, and not b
!(asp:models ((choice a () ()) (choice b () ()) (constraint () (a b)) (constraint (a b) ()) (constraint (b) ())))
; a constraint that no model escapes
!(asp:solve ((rule p () ()) (constraint (p) ())))
; the solver's steps: an even loop decided, a positive loop unfounded
!(asp:trace ((rule a () (b)) (rule b () (a)) (rule c (b) ())))
!(asp:trace ((rule p (q) ()) (rule q (p) ()) (rule r () (p))))
; a trace ends as the solver answers
!(let $solved (asp:solve ((rule a () (b)) (rule b () (a)) (constraint (a) ()))) (let (trace $atoms $steps $result) (asp:trace ((rule a () (b)) (rule b () (a)) (constraint (a) ()))) (== $result $solved)))
; weight rules: at least two of three, and a weighted body with a negated literal
!(asp:models ((choice a () ()) (choice b () ()) (choice c () ()) (weight-constraint 3 ((a 1) (b 1) (c 1)) ()) (weight-rule two 2 ((a 1) (b 1) (c 1)) ()) (constraint () (two))))
!(asp:models ((choice a () ()) (weight-rule p 3 ((a 2)) ((b 2)))))
; programs are ground
!(asp:solve ((rule p ($x) ())))
