; A read-only mathematical module has its own basis. Only mathematical
; declarations cross this boundary, never equations, grants or registries.
(= (math:document $tail)
   (let $defs (filter-atom (cdr-atom (type:declarations)) (: $label $body) (not (== $label Nat)))
     (cons-atom Source
       (if (== $tail ())
          (map-atom $defs $e (quote (Record $e)))
          (let $rev (foldl-atom $defs () $acc $e (cons-atom (quote (Record $e)) $acc))
             (foldl-atom $rev $tail $a $r (cons-atom $r $a)))))))

(= (math:freeze) (module:install (math:document ())))

; Save a judgment against an immutable mathematical module. The key
; names the scoped signature including the basis and the rules version.
; This is a replay request, not a certificate validated by another kernel.
(= (math:stamp $module)
   (case (module:query $module (quote (type:declarations)))
     (((Answers ($declarations))
       (case (source:write atoms (Source (Record
               (RelayMath 1 $declarations (module:inspect $module)))))
         (((Unreadable $why) (NotRecorded $why))
          ($canonical (Signature (sha256 $canonical))))))
      ($bad (NotRecorded $bad)))))

(= (math:question $q)
   (case $q
     (((type:infer $x) True) ((type:normal $x) True)
      ((type:check $x $t) True) ((type:equal $a $x $y) True)
      ((type:induction $family) True) ((type:elaborate $x) True)
      ((type:specialize $x) True)
      ($other False))))

(= (math:review $module $question)
   (case (scope:generalize $question)
     (((Contextual 0 $q)
       (if (math:question $q)
         (case (math:stamp $module)
           (((Signature $key)
             (case (module:query $module $q)
               (((Answers ($answer)) (Judged $key $q $answer))
                ($other (NotRecorded $other)))))
            ($bad $bad)))
         NotAJudgment))
      ($open OpenQuery))))

(= (math:recheck $module $record)
   (case $record
     (((Judged $key $q $old)
        (case (math:review $module $q)
          (((Judged $next $request $new)
            (if (== $key $next)
                (if (== $old $new) Replayed ChangedAnswer)
                ChangedSignature))
           ($bad $bad))))
      ($bad InvalidRecord))))
