!(import! &self level)
!(import-as! &self conversion conv)

; The fixed argument of the running method is an integer. The replacement
; takes a unary natural in its own dependent language. Keep the opaque
; proof with its actual declarations, not just its name or a prior verdict.
(= (aff:contract-article $old $x $plan $fresh $arg $family)
   (aff:packet $old $x $plan (module:scoped $fresh) $arg $family))

(= (aff:packet $old $x $plan $rows $arg $family)
   (let $a (aff:records $old)
     (quote (EquationContract $a $x $plan $rows $arg $family))))

; Return a separate result for each candidate, in order, even when
; two entries denote the same computation. A strategy may select from
; this list without changing what the other proposals established.
(= (aff:offer $choice $rows $arg $family)
   (case $choice
     (((Candidate $old $x (EquationMethod $local $handle))
        (aff:packet $old $x (method:plan $handle) $rows $arg $family))
      ($bad Outside))))

(= (aff:verdict $choice $who $receipt)
   (case ($choice $receipt)
     ((((Candidate $old $x (EquationMethod $local $handle))
        (Receipt $hash ContractTranslated))
       (if (in $local (method:valid $handle))
           (Reviewed $who $hash (EquationMethod $local $handle))
           (NotReviewed Changed)))
      ($other (NotReviewed $receipt)))))

(= (aff:contracts $service $authority $choices $fresh $arg $family)
   (let* (($rows (module:scoped $fresh))
          ($group (map-atom $choices $candidate (aff:offer $candidate $rows $arg $family))))
      (case (conv:audit $service $authority $group)
        (((Audited $who $replies)
           (map-atom (range-atom 0 (size-atom $choices)) $i
             (aff:verdict (index-atom $choices $i) $who (index-atom $replies $i))))
         ($fail (NotReviewed $fail))))))

; A single candidate can also decline before contacting the service.
(= (aff:contract $service $authority $old $x $fresh $arg $family
                 (EquationMethod $local $handle))
   (if (in $local (method:valid $handle))
     (let $one (Candidate $old $x (EquationMethod $local $handle))
       (case (aff:contracts $service $authority (cons-atom $one ()) $fresh $arg $family)
         ((($reply) $reply) ($other $other))))
     (NotReviewed Changed)))

; Ask for an inspectable witness at unary input n and proposed output y.
; Check the output equality as well as the postcondition: a family may
; ignore its result argument. Both components use the same fixed module.
(= (aff:witness $module $arg $family $n $y)
   (case (module:scoped $module)
     (((ScopedRecords $sig $r $s
           (Contextual 0 (: $name (Definition $type $definition)))
           (Contextual 0 (: $label (Opaque $claim $proof))))
       (let* (($term (quote (Pair (Refl $y) (Ref $label $n))))
              ($T (quote (Sigma path (Id Nat (Ref $name $n $arg) $y)
                             (App (App $family $n) $y))))
              ($answer (module:query $module (quote (type:check $term $T)))))
         (case $answer
           (((Answers ((Checked $checked))) (quote (Witness $term $T)))
            ($other (NotWitnessed $other))))))
      ($bad MissingProof))))

; Retaining the numerical answer and its question does not retain
; the working Space, the executing method or an active service handle.
(= (aff:answer $service $authority $old $x $fresh $arg $family $method $n)
   (case (aff:contract $service $authority $old $x $fresh $arg $family $method)
      (((Reviewed $who $key $ready)
         (let $y (aff:apply $ready $n)
           (if (level:natural $y)
              (Conclusion $y (By $who $key) (Question $fresh $arg $family $n))
              (NotAnswered $y))))
       ($other $other))))

(= (aff:unary $n) (foldl-atom (range-atom 0 $n) zero $v $i (succ $v)))

; The budget counts only successors to materialize, not type-checker
; steps. The receipt is deliberately NOT a premise of this local proof.
(= (aff:explain (Conclusion $y $history (Question $module $arg $family $n)) $budget)
   (if (and (level:natural $budget) (and (level:natural $n) (level:natural $y)))
      (let $needed (+ $n $y)
        (if (<= $needed $budget)
            (aff:witness $module $arg $family (aff:unary $n) (aff:unary $y))
            (NeedSuccessors $needed)))
      BadArgument))
