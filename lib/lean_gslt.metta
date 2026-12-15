; Prepare Lean's two presentations once. Keep the judgment's binding
; telescope and choose the type as the output port for proof search.
!(import! &self lib_lean)
!(import! &self "tcalc_gslt_transform.metta")

; The environment supplies the two external families of LeanLogic.
; Both read the checked prefix of this declaration, never the input tail.
(= (lean:prefix-rules $logic)
   (str:concat $logic
     "\n(infer CitedLevel (($l \"Level\") ($m \"Level\")) (read (LeanLevel $l $m)) --- (level $l $m))\n(infer CitedConstant (($c \"Expr\") ($t \"Expr\")) (read (LeanConstant $c $t)) --- (eq $c $c $t))\n"))

(= (lean:prepare $module-directory)
   (let* (($modules (LCons $module-directory LNil))
          ($kernel (str:concat $module-directory "/../examples/LeanLiteralClaims.module"))
          ($logic (str:concat $module-directory "/LeanLogic.module")))
     (case (gslt:compile-transform $kernel "" $modules)
       (((Compiled $rules $frames $algorithm)
         (case (gslt:compile-transform-observing $logic "" $modules
                 (("eq" (0 1)) ("lookup" (0))))
           (((Compiled $inferences $ports $judgment)
             (let $provided (lean:prefix-rules $judgment)
               (LeanPresentations $algorithm $provided)))
            ($error $error))))
        ($error $error)))))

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
