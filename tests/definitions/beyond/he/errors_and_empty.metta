; An error is an atom: written, it is an input like any other, and what became one ends the call.  Errors are results only
; where nothing else is one, and Empty is no result.
(= (bad) (Error here reason))
(= (some) (bad))
(= (some) 1)
(= (none) Empty)
(: look (-> Atom Atom))
(= (look $x) (looked $x))
!(some)
!(collapse (superpose (1 (bad) (none) 2)))
!(collapse (none))
!(look (bad))
!(look Empty)
!(look (Error a b))
! Empty
!(seen (none) (println! unreached))
!(seen (bad) (println! unreached))
!(println! unreached)
