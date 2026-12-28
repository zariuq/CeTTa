; These builders return a term and its requested type for inspection.
; A Has pair is a question, not a way to introduce an axiom.
(= (path:checked $term $T)
   (case (type:check $term $T)
     (((Checked $actual) (Has $term $T))
      ($other $other))))

(= (path:type $A $B) (quote (Pi x $A (Pi y $A (Pi p (Id $A x y) (Id $B x y))))))

(= (path:lift $A $B)
   (path:checked
     (quote (fn x $A (fn y $A (fn p (Id $A x y)
       (J $A x (fn z $A (fn q (Id $A x z) (Id $B x z))) (Refl x) y p)))))
     (path:type $A $B)))

; Apply a new step only to the path, never to the endpoints.
(= (path:route $A $targets)
   (let (At $B $f)
     (foldl-atom $targets (At $A (quote (fn x $A (fn y $A (fn p (Id $A x y) p)))))
        (At $U $previous) $V
        (At $V (quote (fn x $A (fn y $A (fn p (Id $A x y)
           (J $U x (fn z $U (fn q (Id $U x z) (Id $V x z)))
              (Refl x) y (App (App (App $previous x) y) p))))))))
     (path:checked $f (path:type $A $B))))

; Agreement is a path between the results on the same input path.
(= (path:cohere $A $B $f $g)
   (let* (($T (quote (Pi x $A (Pi y $A (Pi p (Id $A x y)
             (Id (Id $B x y) (App (App (App $f x) y) p) (App (App (App $g x) y) p)))))))
          ($v (quote (fn x $A (fn y $A (fn p (Id $A x y)
             (J $A x
                (fn z $A (fn q (Id $A x z)
                  (Id (Id $B x z) (App (App (App $f x) z) q) (App (App (App $g x) z) q))))
                (Refl (Refl x)) y p)))))))
      (path:checked $v $T)))

; For two consumers of the same endpoint and proof, try reflexivity
; at the base. Failure of this particular witness is not a refutation.
(= (path:agree $base $f $g)
   (case (path:agree-by $base $f $g (quote (Refl (App (App $f $base) (Refl $base)))))
     (((Rejected $why $q) (Unresolved $why))
      ($other $other))))

; Use the first consumer's result family. Replacing the Pi heads by
; Lam retains the dependency of the second domain on the endpoint.
(= (path:abstract $site $domain $body)
   (let $lam (scope:make $site (Leaf Lam))
     (scope:make $site (Children ($lam $domain $body)))))

(= (path:agree-by $base $f $g $witness)
   (case (type:infer $f)
     (((Typed $type)
       (let $outer (Contextual 0 $type)
         (case (scope:view $outer)
           (((Children ($pi (Contextual 0 $A) $inner))
             (case (scope:view $inner)
               (((Children ($pi2 $dom $body))
                 (if (and (== (scope:view $pi) (Leaf Pi)) (== (scope:view $pi2) (Leaf Pi)))
                   (let* (($fn (path:abstract $inner $dom $body))
                          ((Contextual 0 $P) (path:abstract $outer (Contextual 0 $A) $fn)))
                     (path:agreement $A $base $P $f $g $witness))
                   ExpectedFamily))
                ($bad ExpectedFamily))))
            ($bad ExpectedFamily)))))
      ($other $other))))

(= (path:agreement $A $base $P $f $g $witness)
   (let* (($goal (quote (Pi y $A (Pi p (Id $A $base y)
               (Id (App (App $P y) p) (App (App $f y) p) (App (App $g y) p))))))
          ($term (quote (fn y $A (fn p (Id $A $base y)
             (J $A $base (fn z (fn q
               (Id (App (App $P z) q) (App (App $f z) q) (App (App $g z) q))))
               $witness y p))))))
     (path:checked $term $goal)))
