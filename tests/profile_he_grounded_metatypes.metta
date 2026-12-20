; Hyperon's reader builds a grounded atom for each word its standard library
; registers as a grounded operation, so the word's metatype is Grounded, also
; where a meta-typed parameter checks it. A word the library defines by
; equations stays a Symbol.
(: fg (-> Grounded Number))
(= (fg $x) 1)
(: fs (-> Symbol Number))
(= (fs $x) 2)
!(get-metatype +)
!(get-metatype match)
!(get-metatype get-type)
!(get-metatype superpose)
!(get-metatype nop)
!(get-metatype pragma!)
!(get-metatype if)
!(get-metatype let)
!(get-metatype new-state)
!(fg +)
!(fs if)
!(collapse (fs +))
!(collapse (let $f + (get-metatype $f)))
