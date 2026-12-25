; Write a finite inference language and proof articles in Relay.
; The snapshot keeps the ordered premises and the depths of the formals.
; An object variable is a native binding occurrence, not a string.
(= (il:list $xs)
   (if (== $xs ()) LNil
     (let ($x $tail) (decons-atom $xs) (LCons $x (il:list $tail)))))

(= (il:scope (Contextual $n $body)) $n)
(= (il:wrap $n $p)
   (if (== $n 0) $p
     (if (> $n 0) (PLam BNone (il:wrap (- $n 1) $p)) invalid-depth)))

(= (il:field $parent $child)
   (il:wrap (- (il:scope $child) (il:scope $parent)) (il:cut $child)))

(= (il:cut $cut)
   (case (scope:view $cut)
     (((Bound $i) (Var $i))
      ((Leaf $name) (PApp (str:symbol->string $name) LNil))
      ((Children $fields)
        (let ($first $tail) (decons-atom $fields)
          (case (scope:view $first)
            (((Leaf Meta)
               (case $tail
                 ((($slot) (let (Leaf $name) (scope:view $slot)
                             (FVar (str:symbol->string $name))))
                  ($bad invalid-slot))))
             ((Leaf $name)
               (if (== $tail ()) invalid-nullary
                 (PApp (str:symbol->string $name)
                   (il:list (map-atom $tail $child (il:field $cut $child))))))
             ($bad invalid-head)))))
      ($other invalid-cut))))

(= (il:term $expr) (il:cut (Contextual 0 $expr)))
(= (il:argument $expr)
   (case $expr (((Contextual $n $body) (il:cut $expr)) ($other (il:term $other)))))

(= (il:name $name)
   (if (== (get-metatype $name) Symbol) (str:symbol->string $name) $name))

(= (il:declarations $tag $pairs)
   (il:list (map-atom $pairs $pair
      (case $pair
        ((($name $arity) (let $id (il:name $name) (quote ($tag $id $arity))))
         ($other invalid-declaration))))))

(= (il:rule (Rule $name $formals $premises $conclusion $side))
   (GRuleV1 (str:symbol->string $name) (il:declarations Formal $formals)
            (il:list (map-atom $premises $p (il:term $p))) (il:term $conclusion)
            (il:list $side)))

(= (il:encode (Theory $operators $judgments $rules))
   (GInferenceLanguageV1 1 (il:declarations CDecl $operators) (il:declarations JDecl $judgments)
      (il:list (map-atom $rules $r (il:rule $r))) GNoConversion))
(= (il:admit $definition)
   (let $p (il:encode $definition) (inference:admit $p)))

(= (il:subproofs $children)
   (if (== $children ()) PrNil
     (let ($p $rest) (decons-atom $children)
       (PrCons (il:proof $p) (il:subproofs $rest)))))
(= (il:proof (By $name $args $children))
    (GProof (GRuleInst (str:symbol->string $name)
              (il:list (map-atom $args $x (il:argument $x))))
            (il:subproofs $children)))
(= (il:check $theory $goal $proof)
   (let* (($g (il:term $goal)) ($p (il:proof $proof)))
      (inference:check $theory $g $p)))
(= (il:prove $theory $goal $proof)
   (let* (($g (il:term $goal)) ($p (il:proof $proof)))
      (inference:prove $theory $g $p)))
