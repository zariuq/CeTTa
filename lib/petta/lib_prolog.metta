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

; The database, goal and projection form a single native request.
(= (prolog:open) (__cetta_lib_prolog_query (open)))
(= (prolog:open $profile) (__cetta_lib_prolog_query (open $profile)))
(= (prolog:asserta $db $clause) (__cetta_lib_prolog_query (asserta $db $clause)))
(= (prolog:assertz $db $clause) (__cetta_lib_prolog_query (assertz $db $clause)))
(= (prolog:erase $db $ref) (__cetta_lib_prolog_query (erase $db $ref)))
(= (prolog:clauses $db) (__cetta_lib_prolog_query (clauses $db)))
(= (prolog:query $db $goal $projection) (__cetta_lib_prolog_query (query $db $goal $projection)))
(= (prolog:answers $db $goal $projection) (__cetta_lib_prolog_query (answers $db $goal $projection)))
(= (prolog:begin $db $goal $projection) (__cetta_lib_prolog_query (begin $db $goal $projection)))
(= (prolog:next $db $fuel) (__cetta_lib_prolog_query (next $db $fuel)))
(= (prolog:cancel $db) (__cetta_lib_prolog_query (cancel $db)))
(= (prolog:close $db) (__cetta_lib_prolog_query (close $db)))
