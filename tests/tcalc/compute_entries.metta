; Read one document and elaborate each theory once. A change of search
; policy does not change the inferences of its source.
!(import! &self "../../lib/tcalc_gslt_computed.metta")
!(import! &self system)
!(import! &self str)
!(import! &self fs)

(= (entries:write $name $value $blocks $theory $strategy $path)
   (case (gslt:compute-with-blocks $name $value $blocks $theory $strategy)
     (((Compiled $_rules $_frames $text $left)
       (let () (fs:write $path $text) (compiled $theory $strategy $left)))
      ($reason (refused $theory $strategy $reason)))))

(= (entries:one $env $scope $module $blocks $job $folder $dialect)
   (let* (($fields (str:split "," (str:concat $job "")))
          (($entry $policies) (decons-atom $fields))
          ((gslt:theory-value $name $value) (gslt:entry-in $env $scope $module $entry)))
     (map-atom $policies $strategy
       (let $path (format-args "{}/{}-{}-{}.tcalc" ($folder $entry $strategy $dialect))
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
