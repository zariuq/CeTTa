; Prove the order in which to undo two actions. The checker receives
; the equations from the source snapshot, not from the search strategy.
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &laws-read (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &G (algebra:theory &laws-read "StdGroup"))
!(bind! &rules (rewrite:complete &G 700))
!(bind! &inverse (rewrite:prove-with &rules undo (quote (x y))
     (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 40))

; A symmetry acts on a triangle by i -> s*i + d modulo three.
(= (circle $d) (% (+ 3 $d) 3))
(= (compose-move (Move $s $d) (Move $r $e))
   (Move (* $s $r) (circle (+ $d (* $s $e)))))
(= (undo-move (Move $s $d)) (Move $s (circle (- 0 (* $s $d)))))
!(bind! &moves (quote ((Move 1 0) (Move 1 1) (Move 1 2)
                       (Move -1 0) (Move -1 1) (Move -1 2))))
!(bind! &triangle (Carrier "Triangle" &self
     (quote (("One" (Move 1 0)) ("Mult" compose-move) ("Inv" undo-move)))))

; Not finding a proof would not refute the other order.
; Instead evaluate both orders at a rotation and a reflection.
!(let* (((RewriteProved (Theorem $name $source $ctx $lhs $rhs $proof $n) $stats) &inverse)
        ((CheckedProof $t $c $l $r $tree $size) (algebra:check-proof &G $ctx $lhs $rhs $proof))
        ((CheckedFiniteModel $theory $table $counts)
           (algebra:check-finite-model &G &triangle &moves))
        ($env (quote (("x" (Move 1 1)) ("y" (Move -1 0)))))
        ($wrong (rewrite:term &G $ctx (quote (Mult (Inv x) (Inv y))))))
    (Triangle $size $counts (Undo (algebra:eval $table $env $lhs))
       (Reverse (algebra:eval $table $env $rhs)) (Forward (algebra:eval $table $env $wrong))))
