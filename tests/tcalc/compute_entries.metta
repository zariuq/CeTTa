; Read one document and elaborate each theory once. A change of search
; policy does not change the inferences of its source. Each plan is
; written as the transforms that run and as declarations for queries.
!(import! &self "../../lib/tcalc_gslt_computed.metta")
!(import! &self system)
!(import! &self str)
!(import! &self fs)

(= (entries:write $name $value $blocks $theory $strategy $path)
   (case (gslt:apply-view actions $name $value $blocks $theory $strategy none)
     (((AskedPage $language $page $chosen $left)
       (let* (((Compiled $_ $_1 $text) (gslt:transform-theory-observing $language $page $chosen))
              ((ComputingPlan (Compiled $_2 $_3 $declared) $_4)
                (gslt:apply-view partial $name $value $blocks $theory $strategy none))
              ($program (str:concat $path ".tcalc")) (() (fs:write $program $text))
              ($inferences (str:concat $path ".inferences")) (() (fs:write $inferences $declared)))
         (plan $theory $strategy $left)))
      ($reason (invalid $theory $strategy $reason)))))

(= (entries:one $env $scope $module $blocks $job $folder $dialect)
   (let* (($fields (str:split "," (str:concat $job "")))
          (($entry $policies) (decons-atom $fields))
          ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module $entry)))
     (map-atom $policies $strategy
       (let $path (format-args "{}/{}-{}-{}" ($folder $entry $strategy $dialect))
         (println! (entries:write $name $value $blocks $entry $strategy $path))))))

!(let* (($arguments (system:args))
        (($file $a) (decons-atom $arguments))
        (($folder $b) (decons-atom $a))
        (($dialect $jobs) (decons-atom $b))
        ((gslt:parser $parser) (gslt:module-parser))
        ((some $path) (gslt:canonical-file (str:concat $file "")))
        ((gslt:parsed-document $module $blocks) (gslt:parse-document-file $parser $path))
        ((Scoped $env $scope) (gslt:theories-of $parser LNil (genv LNil) $path $module 64))
        ($_close (langdef:close-authored-parser $parser))
        ($_results (map-atom $jobs $job
           (entries:one $env $scope $module $blocks $job (str:concat $folder "") (str:concat $dialect "")))))
   (system:exit 0))
!(system:exit 2)
