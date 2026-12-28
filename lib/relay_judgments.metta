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

; A written inclusion is a request to elaborate, not a conversion
; between the source proof and its image. Replay the insertion at its
; own conclusion. The smaller display term has to pass both readers.
(= (judgment:expand $m $source $budget) (judgment:paths $m $source $budget Routes))
(= (judgment:explicit $m $source $budget) (judgment:paths $m $source $budget Terms))

(= (judgment:paths $m (Has $t $a) $budget $mode)
   (case (judgment:use $m $t $a)
     (((Judged $key $query (Checked $type))
       (case (theory:candidates ExplicitPaths (quote (elaborate $t $a)) $budget)
         (((Candidates $proofs)
           (if (== $mode Routes)
             (let $article (reflect $proofs)
                (judgment:display $m $key $t $a $budget $article))
             (let $terms (map-atom $proofs $article
                (case (judgment:display $m $key $t $a $budget $article)
                  (((Expansion $id $request $inserted $evidence $short) $short)
                   ($other $other))))
               (reflect (unique-atom $terms)))))
          ($other $other))))
      ($other (SourceRefused $other)))))

(= (judgment:display $m $key $t $a $budget $article)
   (case (theory:checked-output ExplicitPaths (quote (elaborate $t $a)) $article $budget)
     (((Derived ExplicitPaths (elaborate $src $target $u) $proof)
       (case (math:review $m (quote (type:normal (Ann $a $u))))
         (((Judged $id $ask (Normal $ty $v))
           (case (judgment:use $m $v $a)
             (((Judged $final $q (Checked $result))
               (case (theory:check ExplicitPaths (quote (checks $v $a)) $budget)
                 (((Checked ExplicitPaths)
                   (if (and (== $id $key) (== $final $key))
                     (quote (Expansion $key (Has $t $a) (Has $u $a) $proof (Has $v $a)))
                     ChangedSignature))
                  ($other (DisplayRefused $other)))))
              ($other (DisplayRefused $other)))))
          ($other (NormalizationRefused $other)))))
      ($other $other))))
