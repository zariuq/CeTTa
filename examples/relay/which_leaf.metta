; Two proofs of the same claim select different copies of x.
!(import! &self derive)
!(import! &self routes)
!(import! &self empty (Void))
!(import! &self mathematics)
!(bind! &m (mathematics:freeze))
!(bind! &cut (quote (("Seal" 0))))
!(bind! &twice (quote (Abs (fn x (Call x x)))))
!(bind! &ways (routes:directions Sealed &cut "Term"))

(= (choose-leaf $side $term)
   (let* (((Directions $paths $left $right) &ways)
          ($method (if (== $side First) $left $right))
          ($i (derive:prove &m Sealed &cut "Term" $paths $method $term 60000))
          ((Instance $v $P $proof) $i)
          ($ok (derive:replay &m Sealed &cut "Term" $paths $term $i 60000))
          ((Answers ((Normal $T $p))) (module:query &m (quote (type:normal (Ann $P $proof))))))
     (Choice $T $p $ok)))

!(let* (((Choice $T $p $ok1) (choose-leaf First &twice))
        ((Choice $U $q $ok2) (choose-leaf Last &twice)))
   (Twin $T $p $q $ok1 $ok2
      (module:query &m (quote (type:check (Ref routes:disjoint Unit Unit () ()) (Pi p (Id $T $p $q) Void))))))

!(choose-leaf Last (quote (Abs (fn x (Call x (Call x x))))))
