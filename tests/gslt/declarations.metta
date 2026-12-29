; A declared source has two observable readings. The observer retains
; the rule and premise labels. The ordinary compiler lowers them into
; Transform firings, including control and continuation rules.
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (observed:from-value $path $entry)
   (case (gslt:read-theory-in $path $entry LNil)
     (((gslt:theory-document $name $value $_blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $lang $named) (gslt:transform-theory $lang $named))
          ($bad $bad))))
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

(= (observed:agreement $path $entry (Declared $rules $frames $source))
   (case (observed:from-value $path $entry)
     (((Compiled $n $k $program)
       (and (== (observed:count $source) ($rules $frames 0))
            (and (observed:program $n $k $program)
                 (== (Compiled $n $k $program) (gslt:compile-transform $path $entry LNil)))))
      ($_ False))))
