; Force formation from the declaration value. Calling the file compiler
; here could compare the native projection with itself.
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (observed:from-value $path $entry)
   (observed:from-value $path $entry LNil))
(= (observed:from-value $path $entry $library)
   (case (gslt:read-theory-in $path $entry $library)
     (((gslt:theory-document $name $value $_blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $lang $named) (gslt:transform-theory $lang $named))
          ($bad $bad))))
      ($bad $bad))))
