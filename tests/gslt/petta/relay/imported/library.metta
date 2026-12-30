; Only a part of this can be used by the program that imports it.
!(import! &self library)
!(import! &self more)
(= (used $x) (more $x))
(= (not-used $x) (import_prolog_function $x))
(fact from-library)
!(println! loaded)
