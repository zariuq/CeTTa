; A library that a call imports is loaded as one that a directive imports: the
; directives in it run at their own root while the call waits for the import.
!(let $r (import! &self (library lib_memo)) (imported $r))
(= (sq $x) (* $x $x))
!(memoize sq)
!(let $r (is-memoized sq) $r)
!(sq 9)
