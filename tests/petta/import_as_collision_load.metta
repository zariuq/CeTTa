; A definition the document makes after an import-as! is a write to the
; importer: spelling a name the prefix gives, it is refused, and the load
; stops there, as a refused declaration stops it.
!(import-as! &self import_as_lib t)
(= (t:twice $x) 5)
!(t:twice 1)
