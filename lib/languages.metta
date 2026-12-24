; Several languages in one program.  Import with (import! &self languages).
;
; (in LANGUAGE EXPRESSION) answers what EXPRESSION answers as a program of
; LANGUAGE.  EXPRESSION is not evaluated here; what the caller has bound in
; it is filled in, and the answers are values: nobody evaluates them again.
; Each language has one session in the run, with its own program space (its
; &self), names and imports; the store of atoms is one for all, so a space or
; a right made in one language is the same value in another.

(: in (-> Atom Atom Atom))
(: __cetta_lib_languages_in (-> Atom Atom Atom))
(= (in $language $expression)
   (function (chain (eval (__cetta_lib_languages_in $language $expression)) $answer
      (return $answer))))
