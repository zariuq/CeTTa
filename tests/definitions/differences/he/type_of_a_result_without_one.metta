; The result of look has the type %Undefined%, which fits every place.  The definition gives (+ "s" 1); the engine asks
; again for the type of "s" and gives (Error "s" (BadType Number String)).
(: look (-> Atom %Undefined%))
(= (look $x) $x)
!(+ (look "s") 1)
