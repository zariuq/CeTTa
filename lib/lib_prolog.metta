(: prolog:available? (-> Bool))

(= (prolog:available?)
   (__cetta_lib_prolog_available ()))

(= (prolog:query $goal $projection)
   (__cetta_lib_prolog_query $goal $projection))

; A unary request goes to the native database. The binary form above
; selects the optional foreign provider. Request fields are data.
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
