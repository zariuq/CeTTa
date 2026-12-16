(: prolog:available? (-> Bool))

(= (prolog:available?)
   (__cetta_lib_prolog_available ()))

(= (prolog:query $goal $projection)
   (__cetta_lib_prolog_query $goal $projection))

; Native databases are explicit capabilities. Clauses, goals and projections
; are structured data. The optional two-argument query has its own provider.
(= (prolog:open) (__cetta_lib_prolog_open ()))
(= (prolog:asserta $db $clause) (__cetta_lib_prolog_asserta $clause $db))
(= (prolog:assertz $db $clause) (__cetta_lib_prolog_assertz $clause $db))
(= (prolog:erase $db $ref) (__cetta_lib_prolog_erase $db $ref))
(= (prolog:clauses $db) (__cetta_lib_prolog_clauses $db))
(= (prolog:query $db $goal $projection) (__cetta_lib_prolog_query $goal $projection $db))
(= (prolog:begin $db $goal $projection) (__cetta_lib_prolog_begin $goal $projection $db))
(= (prolog:next $db $fuel) (__cetta_lib_prolog_next $db $fuel))
(= (prolog:cancel $db) (__cetta_lib_prolog_cancel $db))
(= (prolog:close $db) (__cetta_lib_prolog_close $db))
