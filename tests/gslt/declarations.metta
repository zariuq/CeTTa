; A declared source has two observable readings. The observer retains
; the rule and premise labels. The ordinary compiler lowers them into
; Transform firings, including control and continuation rules.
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

(= (observed:rows $label $text)
   (let $cols (str:split (str:concat "\n(" (str:concat $label " ")) $text)
     (- (size-atom $cols) 1)))

(= (observed:count $text)
   (let* (($all (str:concat "\n" $text))
          ($rules (+ (observed:rows "rewrite" $all) (observed:rows "infer" $all)))
          ($frames (observed:rows "context" $all))
          ($steps (observed:rows "transform" $all)))
     ($rules $frames $steps)))

(= (observed:program $n $k $program)
   (let $all (str:concat "\n" $program)
     (and (== (observed:count $program) (0 0 (+ $n $k)))
          (== (+ (observed:rows "mode" $all) (observed:rows "equation" $all)) 0))))

(= (observed:agreement $path $entry $source)
   (observed:compare $path $entry LNil $source (observed:from-value $path $entry)))
(= (observed:compare $path $entry $library (Declared $rules $frames $source) $reference)
   (case $reference
     (((Compiled $n $k $program)
       (and (== (observed:count $source) ($rules $frames 0))
            (and (observed:program $n $k $program)
                 (== (Compiled $n $k $program) (gslt:compile-transform $path $entry $library)))))
      ($_ False))))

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

(= (observed:entry $prepared $entry)
   (case $prepared
     (((observed:ready $env $scope $module $_) (gslt:diagnostic (gslt:entry-in $env $scope $module $entry)))
      ($other (gslt:diagnostic $other)))))
(= (observed:select $prepared $entry)
   (case (observed:entry $prepared $entry)
     (((gslt:theory-value $name $value) (gslt:diagnostic (observed:compile $name $value)))
      ($bad $bad))))
; The declarations of the entry, as the library writes them
(= (observed:declared $prepared $entry)
   (case (observed:entry $prepared $entry)
     (((gslt:theory-value $name $value)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $lang $named) (gslt:diagnostic (gslt:inference-program $lang $named LNil)))
          ($bad (gslt:diagnostic $bad)))))
      ($other $other))))
