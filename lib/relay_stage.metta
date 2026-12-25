!(import-as! &self conversion conv)

; Elaborate closed applications without evaluating the quoted source.
; Try the original operand first. A dependent pair or lambda may check
; at the domain without synthesizing it. If needed, put that domain
; inside the literal so that the assembled program is self-contained.
(= (stage:apply-at $f $A $term)
   (let $plain (quote (CodeApp $f (quote $term)))
     (case (type:infer $plain)
       (((Typed (Code $result)) (Staged $plain $result))
        ($miss
          (case (type:check $term $A)
             (((Checked $seen)
                (stage:read (quote (CodeApp $f (quote (Ann $A $term))))))
              ($other (NotStaged $other)))))))))
(= (stage:step (Staged $f $T) $term)
   (case $T
      (((Pi x $A (ctx $B x)) (stage:apply-at $f $A $term))
       ($bad (NotStaged (NotFunction $bad))))))
(= (stage:step (NotStaged $why) $term) (NotStaged $why))

(= (stage:read $code)
   (case (type:infer $code)
     (((Typed (Code $T)) (Staged $code $T))
      ($other (NotStaged $other)))))

(= (stage:build $function $args)
   (foldl-atom $args (stage:read (quote (quote $function))) $p $x (stage:step $p $x)))

; A sender's report is not a typing premise. Replay at the declared
; type, then check the materialized code too.
(= (stage:materialize (Staged $code $T))
    (case (type:check $code (Code $T))
      (((Checked $seen)
         (case (type:normal $code)
           (((Normal (Code $result) $q)
              (case (type:check $q (Code $T))
                 (((Checked $again) (Staged $q $T))
                  ($bad (NotStaged $bad)))))
            ($bad (NotStaged $bad)))))
       ($bad (NotStaged $bad)))))
(= (stage:materialize (NotStaged $why)) (NotStaged $why))

(= (stage:run $plan)
   (case (stage:materialize $plan)
      (((Staged $code $T) (type:normal (Unquote $code)))
       ($bad $bad))))

; Ask the host to compare the submitted tree to the actual normal
; quotation. The receiver reconstructs the type from the leaves.
(= (stage:article $level $fuel (Staged $code $T))
    (case (stage:materialize (Staged $code $T))
      (((Staged $q $result)
        (case (type:infer $result)
          (((Typed (Sort $u)) (quote (Stage $level $fuel $u $code $q $result)))
           ($bad (NotStaged $bad)))))
       ($bad $bad))))
(= (stage:article $level $fuel (NotStaged $why)) (NotStaged $why))

(= (stage:review $service $authority $level $fuel $plan)
    (case (stage:article $level $fuel $plan)
       (((NotStaged $why) (NotStaged $why))
        ($q (conv:audit $service $authority (cons-atom $q ()))))))
