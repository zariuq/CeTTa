; Force formation from the declaration value. Calling the file compiler
; here could compare the native projection with itself.
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (observed:from-value $path $entry)
   (observed:from-value $path $entry LNil))
(= (observed:from-value $path $entry $library)
   (case (gslt:read-theory-in $path $entry $library)
     (((gslt:theory-document $name $value $_blocks) (observed:compile $name $value))
      ($bad $bad))))
(= (observed:compile $name $value)
   (case (gslt:transform-presentation $name $value ())
     (((Presentation $lang $named) (gslt:transform-theory $lang $named))
      ($bad $bad))))

; A file can expose many entries. Resolve its imports once. The native
; projection receives the source bytes and the reference compiler
; evaluates each entry afresh in its lexical scope.
(= (observed:prepare $parser $library $path $document)
   (case ((gslt:canonical-file $path) $document)
     ((((some $key) (gslt:parsed-document $module $_))
       (case (gslt:theories-of $parser $library (gslt:collect (genv LNil) LNil) $key $module 64)
         (((Scoped (gslt:collect $env $files) $scope)
           (observed:ready $env $scope $module
             (catalog (gslt:logical-key $key) (gslt:list-to-tuple $files) (gslt:logical-library $library))))
          ((Scoped $env $scope) (observed:ready $env $scope $module none))
          ($bad $bad))))
      ((none $_2) (gslt:bad "no module file" $path))
      (($_3 $error) $error))))

(= (observed:select $prepared $entry)
   (let $result (case $prepared
          (((observed:ready $env $scope $module $_)
            (case (gslt:entry-in $env $scope $module $entry)
              (((gslt:theory-value $name $value) (observed:compile $name $value))
               ($bad $bad))))
           ($other $other)))
     (case $result
       (((gslt:bad $why $where) (gslt:refused $why $where)) ($answer $answer)))))
