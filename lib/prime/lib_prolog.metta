; The Prime spelling of lib/lib_prolog.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

(: prolog:available? (-> Bool))

(= (prolog:available?)
   (function
     (case (__cetta_lib_prolog_available ())
       (($result (return $result)))){$result}))

(= (prolog:query $goal $projection)
   (function
     (case (__cetta_lib_prolog_query $goal $projection)
       (($result (return $result)))){$result}))
