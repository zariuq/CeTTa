!(import-as! &self finite-model fm)
!(import! &self clauses (eq))
; Different constants cannot denote different objects if every pair
; of objects is equal. Check all domain sizes that could suffice.
!(bind! &s (quote (Signature ((a 0) (b 0)) ())))
!(bind! &cs (quote (((Neg (eq a b))) ((Pos (eq $x $y))))))
!(bind! &first (fm:advance 3 (fm:frontier &s &cs)))
!(fm:verify &s &cs &first)
!(bind! &all (fm:advance 2 &first))
!(fm:verify &s &cs &all)
!(fm:verify &s (quote (((Neg (eq a b))))) &all)
!(fm:decide &s (quote (((Neg (eq a b))))) 5)
!(fm:decide (Signature () ()) (quote ()) 0)
!(fm:decide (Signature () ()) (quote (())) 1)
!(fm:decide (Signature ((f 1)) ()) (quote (())) 100)
!(fm:verify &s &cs (Cover ((Against 1 0 0 ()))))

; Replacing the second observation by another copy of the first loses
; a table, even though the number of submitted rows has not changed.
!(let (Cover $rows) &all
   (let ($row $rest) (decons-atom $rows)
     (let ($next $later) (decons-atom $rest)
       (fm:verify &s &cs (Cover (cons-atom $row (cons-atom $row $later)))))))
