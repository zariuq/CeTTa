!(import! &self cnf)
!(import-as! &self finite-model fm)
!(import-as! &self saturation gc)
!(import-as! &self lib_tptp tptp)
!(bind! &reader (tptp:open-reader strict))

; Every diagonal pair is in p, and applying f at the left preserves p.
; Is a diagonal reached after two steps if the other argument is g(X)?
!(bind! &text "cnf(base,axiom,p(X,X)). cnf(lift,axiom,~p(X,Y)|p(f(X),Y)). cnf(goal,negated_conjecture,~p(f(f(X)),g(X))).")
!(cnf:prove &reader gc:balanced 3 decreasing &text)
!(let (Problem $sig $clauses) (cnf:problem &reader &text)
    (let $w (search (fm:search $sig $clauses 2))
       (let $_ (work:schedule $w dfs)
         (take $w 1 5000000))))

; A proposed model can be replayed independently of the search.
!(let (Problem $sig $clauses) (cnf:problem &reader &text)
   (Verify
     (fm:check $sig $clauses (quote (Model 2 ((cnf.f (0 1)) (cnf.g (1 0))) ((cnf.p (True False False True))))))
     (fm:check $sig $clauses (quote (Model 2 ((cnf.f (0 1)) (cnf.g (0 1))) ((cnf.p (True False False True))))))
     (fm:check $sig $clauses (quote (Model 2 ((cnf.f (0 1)) (cnf.g (0))) ((cnf.p (True False False True))))))))
