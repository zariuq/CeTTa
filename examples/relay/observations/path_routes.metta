; A path p on small types becomes a path on large types. The second
; field of the pair depends on the first. Its type has to move as well.
!(import! &self theory)
!(import! &self article)
!(bind! &question
  (let* (($A (quote (Id (Sort 0) Nat Nat)))
         ($B (quote (Id (Sort 1) Nat Nat))))
    (quote (translate (fn p $A (Pair p (Refl p)))
          (Pi p $A (Sigma q $B (Id $B q p)))))))

(= (carry $q)
   (let* (((Derived ExplicitPaths $claim $article) (theory:propose ExplicitPaths $q 500000))
          ((Certified ExplicitPathsProofs $statement) (article:export ExplicitPaths $claim $article 500000))
          ((translate $proof $term $type $value $target) $statement))
      (quote (Route $proof $term $type $value $target))))

; All four translations compute the same pair on reflexivity.
!(bind! &routes (collapse (carry &question)))
!(let* (($values (map-atom &routes (Route $p $x $a $u $b)
                   (type:normal (App (Ann $b $u) (Refl Nat)))))
        ($distinct (unique-atom $values)))
    (Results (size-atom &routes) (size-atom $distinct) (car-atom $distinct)))

; Recover the complete statement from each proof alone.
!(map-atom &routes (Route $p $x $a $u $b)
   (== (theory:infer ExplicitPathsProofs (quote (translate $p)) 500000)
       (quote (Inferred ExplicitPathsProofs (translate $p $x $a $u $b)))))

; Every proof checks against its own translation, even when the
; other three have the same normal form at the test input.
!(map-atom &routes (Route $p $x $a $u $b)
   (map-atom &routes (Route $other $y $d $v $c)
      (car-atom (theory:check ExplicitPathsProofs (quote (translate $p $x $a $v $c)) 500000))))
