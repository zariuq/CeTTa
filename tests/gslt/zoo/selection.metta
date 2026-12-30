; A PeTTa object language on either host. Check the actual choice of
; equations, then ask the installed program every question in Mimics.
!(import! &self "trials.metta")
!(import! &self "witnesses.metta")
!(import! &self "../../../langdef/basis/basis_select.metta")

(= (zoo:plan (BasisPlanV1 NativeOpcode $op $_variant $ctor $_strength $_code $_mapping)) ($ctor $op))
(= (zoo:plan (BasisPlanV1 EquationFallback $_why $ctor)) ($ctor fallback))

(= (zoo:selected ($name $choice $call))
   (let* (($path (zoo:path "Mimics"))
          ($base (zoo:one $name (collapse (gslt:to-metta $path $name LNil))))
          ($forms ("Superpose" "Call" "Once" "Collapse"))
          ($selected (basis:selected-program $path $name "value" $forms petta $base))
          ((SelectedProgramV1 $plans $next) $selected)
          ($all (gslt:list-to-tuple $plans))
          ($got (map-atom $all $plan (zoo:one $name (collapse (zoo:plan $plan)))))
          ($want (("Superpose" $choice) ("Call" $call) ("Once" first-success) ("Collapse" collect)))
          ($installed (zoo:one $name (collapse (gslt:define &self $next)))))
     (if (and (== $got $want) (== $installed defined))
         (zoo:run-rows $name (zoo:rows "Mimics"))
         (zoo:fail ($name $installed expected $want got $got)))))

!(let* (($plans (("Stock" ordered-choice invoke) ("Echo" fallback invoke)
                 ("Diet" ordered-choice fallback) ("Food" ordered-choice fallback)
                 ("Fed" ordered-choice fallback)))
        ($counts (map-atom $plans $case (zoo:one $case (collapse (zoo:selected $case)))))
        ($n (zoo:coverage selection $plans $counts)))
   (println! (PASS selection $n $counts)))
