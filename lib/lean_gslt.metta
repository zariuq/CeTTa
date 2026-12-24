; Prepare Lean's two presentations once. Keep the judgment's binding
; telescope and choose the type as the output port for proof search.
!(import! &self lib_lean)
!(import! &self "tcalc_gslt_transform.metta")

; The environment supplies the two external families of LeanLogic.
; Both read the checked prefix of this declaration, never the input tail.
(= (lean:prefix-rules $logic)
   (str:concat $logic
     "\n(infer CitedLevel (($l \"Level\") ($m \"Level\")) (read (LeanLevel $l $m)) --- (level $l $m))\n(infer CitedConstant (($c \"Expr\") ($t \"Expr\")) (read (LeanConstant $c $t)) --- (eq $c $c $t))\n"))

; Restrict the inherited clauses that depend on the edition. The
; additional premise is an ordinary scoped GSLT step, so the choice is
; part of the proof checked by Transform, including in recursive calls.
(= (lean:edition-clauses)
   ("CI-DELTA-THM" "QUOT-TYPE" "BLK-LARGEELIM" "BLK-BLOCKEQNS"
    "FIELDCLAIMS" "FIELDCLAIMS-K-NONREC" "BLK-RECINFO" "STRUCTREC-2-ONE" "ETASTRUCTL-4-SOME" "CTORFOR-5-SOME"
    "STEPJ-PROJ" "STEPJ-STR" "BLK-IOTARULES-GO-CONS" "STEPJ-MAJOR-SOME"))

(= (lean:edition-rules LNil $missing) (SelectedRules LNil $missing))
(= (lean:edition-rules (LCons $rule $more) $missing)
   (let (rewrite $label $ctx $ps $left $right $scope) $rule
     (if (is-member $label (lean:edition-clauses))
         (let* ((true (is-member $label $missing))
                ($guard (step (apply "rev.declared" LNil) (apply "bool.f" LNil)))
                ($old (rewrite $label $ctx (LCons $guard $ps) $left $right $scope))
                ((SelectedRules $tail $rest)
                 (lean:edition-rules $more (subtraction-atom $missing ($label)))))
           ; Both editions may propose a definitionally equal field
           ; type. That case replaces the syntactic test altogether.
           (if (is-member $label ("FIELDCLAIMS-K-NONREC" "STEPJ-MAJOR-SOME"))
               (SelectedRules $tail $rest)
               (SelectedRules (LCons $old $tail) $rest)))
         (let (SelectedRules $tail $rest) (lean:edition-rules $more $missing)
           (SelectedRules (LCons $rule $tail) $rest)))))

(= (lean:prepare-kernel $module-directory)
   (let $path (str:concat $module-directory "/../examples/LeanBytes.module")
     (case (gslt:read-theory-in $path "" (LCons $module-directory LNil))
       (((gslt:theory-document $name $value $_blocks)
         (case (gslt:transform-presentation $name $value ())
           (((Presentation (language $n $types $terms $eqs $rules) $named)
             (case (collapse (lean:edition-rules $rules (lean:edition-clauses)))
               ((((SelectedRules $active ()))
                 (gslt:transform-theory (language $n $types $terms $eqs $active) $named))
                ($_ (gslt:refused "inconsistent edition clauses" $name)))))
            ($error $error))))
        ($error $error)))))

(= (lean:prepare-logic $module-directory)
   (let $logic (str:concat $module-directory "/LeanLogic.module")
     (case (gslt:compile-transform-observing $logic "" (LCons $module-directory LNil)
             (("eq" (0 1)) ("lookup" (0))))
       (((Compiled $rules $frames $judgment)
         (Compiled $rules $frames (lean:prefix-rules $judgment)))
        ($error $error)))))

(= (lean:prepare $module-directory)
   (case (lean:prepare-kernel $module-directory)
     (((Compiled $_rules $_frames $algorithm)
       (case (lean:prepare-logic $module-directory)
         (((Compiled $_inferences $_ports $provided) (LeanPresentations $algorithm $provided))
          ($error $error))))
      ($error $error))))

; A caller may keep the prepared pair between checks. Only the syntax
; is reusable. Every check begins with an empty declaration history.
(= (lean:check-stream (LeanPresentations $kernel $logic) $path $policy $fuel $work)
   (lean:check-authored $path $kernel "" $policy $fuel $work))
(= (lean:derive-stream (LeanPresentations $kernel $logic) $path $policy $fuel $work)
   (lean:check-authored $path $kernel $logic $policy $fuel $work))


; Output is a new file. A declaration contains the two rooted Transform
; derivations in order, first formation and then value. Only a complete
; stream ends with (complete declarations lines).
(= (lean:derive-to (LeanPresentations $kernel $logic) $path $policy $fuel $work $output)
   (lean:write-derivations $path $kernel $logic $policy $fuel $work $output))
