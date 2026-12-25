; A saturated model as an ordinary data type. The world is STAMP problem
; 1279_203: one constant, one operation, and the three laws that the prover
; ended with. The model is infinite; its image modulo 11 is the table.
!(import! &self observed-types (apart? example is? lawful? same?))
!(import! &self clauses (eq))
(= (residue a) 1)
(= (residue (m $x $y)) (% (+ $x (* 7 $y)) 11))
(= (Nine $r) (== $r 9))
(= (stamp)
   (World (quote (Signature ((m 2) (a 0)) ((Nine 1)))) residue (quote (
     ((Pos (eq (m $y (m (m (m $x $x) $y) $y)) $x)))
     ((Pos (eq (m (m (m (m $x $x) (m $y $y)) (m $y $y))
                  (m $x (m (m (m $x $x) (m $y $y)) (m $y $y)))) $y)))
     ((Pos (eq (m (m (m (m (m $x $x) (m $x $x)) (m $x $x)) (m $x $x)) (m $x $x)) $x)))))))
(= (s) (quote (m (m a a) (m a a))))
(= (t) (quote (m (m a (m a a)) a)))
; All eleven rows are reached and respect the three laws.
!(lawful? (stamp))
; => (Always 11)
; The prover's goal, a different from t: the table already tells.
!(apart? (stamp) a (t))
; => Apart
; Equal residues; the separate proof of convergence certifies distinctness.
; Local reductions alone do not include that proof.
!(is? (stamp) (s) Nine)
; => True
!(is? (stamp) (t) Nine)
; => True
!(apart? (stamp) (s) (t))
; => Alike
!(same? (stamp) (s) (t))
; => (Undetermined (DistinctReducts (m (m a a) (m a a)) (m (m a (m a a)) a)))
; Two spellings of one element.
!(same? (stamp) (m (s) (m (m (m a a) (s)) (s))) a)
; => (Same a)
; A smallest element of the type, and one outside of it.
!(example (stamp) Nine)
; => (Example (m (m a a) (m a a)))
!(example (stamp) (Not Nine))
; => (Example a)
