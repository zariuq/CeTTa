(: prolog:available? (-> Bool))

(= (prolog:available?)
   (__cetta_lib_prolog_available ()))

(= (prolog:query $goal $projection)
   (__cetta_lib_prolog_query $goal $projection))
