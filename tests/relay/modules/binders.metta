; A binder that a library declares binds in the library's terms. The words
; of the program that are spelled like it are only words.
!(import-as! &self scopes s)
(fact (Abs ?x (g ?x)))
!(== (quote (Abs ?x (g ?x))) (quote (Abs ?y (g ?y))))
!(match &self (fact (Abs ?y (g ?y))) found)
!(Use (Abs ?x (pair ?x ?x)) 7)
!(s:twice 7)
!(s:same)
!(s:Use (s:identity) 7)
!(s:Use (s:Abs ?z (k ?z)) 7)
!(== (s:identity) (quote (s:Abs ?z ?z)))
; An order of evaluation comes along with the library's function.
!(s:either (+ 1 2) (empty))
; Both can declare one.
(: mine (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body))))
!(== (quote (Abs ?x (g ?x))) (quote (Abs ?y (g ?y))))
!(match &self (fact (Abs ?y (g ?y))) found)
!(Use (Abs ?x (pair ?x ?x)) 7)
!(s:twice 7)
!(== (s:identity) (quote (Abs ?z ?z)))
