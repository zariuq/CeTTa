; CeTTa also accepts the original one-argument spelling of get-doc.
(: get-doc (-> Atom %Undefined%))
(= (get-doc $atom) (get-doc &self $atom))
; The native library prints the type itself beside a parameter.
(parameter-format "  {} {}")
