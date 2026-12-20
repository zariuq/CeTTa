; The PeTTa spelling of lib/lib_prolog.metta, maintained separately from
; the HE source, which follows HE's function rule.
(: prolog:available? (-> Bool))

(= (prolog:available?)
   (function
     (case (__cetta_lib_prolog_available ())
       (($result (return $result))))))

(= (prolog:query $goal $projection)
   (function
     (case (__cetta_lib_prolog_query $goal $projection)
       (($result (return $result))))))
