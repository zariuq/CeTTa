!(import! &self duel)
!(import! &self clauses (eq))
!(import-as! &self saturation gc)
!(bind! &sig (Signature ((a 0) (b 0)) ((p 1))))
!(bind! &clauses (quote (((Pos (eq a b))) ((Pos (p a))) ((Neg (p b))))))
!(bind! &start (duel:start resolution &sig &clauses))
!(duel:review &sig &clauses &start)
; Resolution alone stalls; the pending table search is untouched.
!(bind! &pause (duel:advance (duel:proofs gc:oldest) 8 &start))
!(duel:review &sig &clauses &pause)
; Continue from here and check against both current and changed clauses.
!(bind! &end (duel:advance (duel:fair gc:lightest) 19 &pause))
!(duel:review &sig &clauses &end)
!(duel:review &sig (quote (((Neg (eq a b))))) &end)

; Starting the same problem with equality reasoning takes another route.
!(duel:review &sig &clauses (duel:advance (duel:fair gc:balanced) 12 (duel:start decreasing &sig &clauses)))
!(duel:review &sig &clauses (duel:advance (duel:fair gc:oldest) 4 &start))
!(duel:review &sig &clauses (duel:advance (duel:protect 0 (duel:proofs gc:balanced)) 4 &start))

; With a proper function symbol, the table strategy may exhibit a model
; but no number of failed finite tables establishes a contradiction.
!(bind! &symbols (Signature ((flip 1)) ((rel 2))))
!(bind! &program (quote (((Pos (rel $x $x))) ((Neg (rel $x (flip $x)))))))
!(bind! &probe (duel:start decreasing &symbols &program))
!(duel:review &symbols &program (duel:advance duel:models 39 &probe))
!(bind! &found (duel:advance (duel:fair gc:oldest) 64 &probe))
!(duel:review &symbols &program &found)
!(duel:review &symbols (quote (((Neg (rel $x $x))))) &found)
!(duel:review &symbols &program (duel:advance (fn view Skip) 1 &probe))

!(duel:remaining 2 &start)
!(duel:remaining 2 &pause)
!(duel:remaining 2 &end)
!(duel:remaining 1 &probe)
!(bind! &trial (duel:advance (duel:fair gc:oldest) 4 &start))
!(bind! &second (duel:advance (duel:protect 2 (duel:proofs gc:balanced)) 4 &trial))
!(duel:review &sig &clauses &second)
!(duel:remaining 2 &second)
