; Two readings of one term. The presentation supplies derivation data.
; The frozen mathematics module checks uses in its own signature.
; Native conversion compares both endpoints; it does not claim that a
; particular one-step reduction or derivation is unique.
!(import! &self theory)
!(import-as! &self mathematics math)

(= (judgment:use $m $t $a)
   (math:review $m (quote (type:check $t $a))))
(= (judgment:read $m $claim)
   (case $claim
     (((has $t $a) (judgment:use $m $t $a))
      ((checks $t $a) (judgment:use $m $t $a))
      ((computes $t $v $a)
        (Conversion (judgment:use $m $t $a) (judgment:use $m $v $a)
                    (math:review $m (quote (type:equal $a $t $v)))))
      ($other (Outside judgment)))))
(= (judgment:compare $m $claim $budget)
   (if (theory:closed $claim)
     (let* (($native (judgment:read $m $claim))
            ($proof (theory:explain Dependent $claim $budget)))
        (quote (Readings $claim $proof $native)))
     (Outside open)))
(= (judgment:replay $m $claim $article $budget)
   (if (and (theory:closed $claim) (theory:closed $article))
      (let* (($native (judgment:read $m $claim))
             ($proof (theory:evidence Dependent $claim $article $budget)))
         (quote (Readings $claim $proof $native)))
      (Outside open)))
