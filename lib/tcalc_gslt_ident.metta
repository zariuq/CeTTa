; The module grammar and the Transform printer share one identifier alphabet.
; Initial characters follow Lean.isIdFirst. A subsequent character can also
; be a digit, a prime or a subscript. In module source, ? opens a pattern
; or is a regular-expression mark and ![ opens a modifier.
!(import! &self "lib_lbnf.metta")
!(import! &self str)
!(import! &self "gslt/syntax/identifiers.metta")
