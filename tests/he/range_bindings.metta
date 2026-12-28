; An evaluated answer can have a different type from the declared result.
; The caller observes the latter through its type variable.
(: via (-> Atom $out))
(= (via $x) $x)
(: direct (-> Atom Expression))
(= (direct $x) $x)
(: box (-> $t (Box $t)))
(: wrap (-> $t (Box $t)))
(= (wrap $x) (box $x))

!(collapse (let $r (metta (cdr-atom (x + 1 2)) $t &self) ($r $t)))
!(collapse (let $r (metta (via (cdr-atom (x + 1 2))) $t &self) ($r $t)))
!(collapse (let $r (metta (direct (+ 1 2)) $t &self) ($r $t)))
!(collapse (wrap (via (direct (+ 1 2)))))
!(collapse (wrap (via (cdr-atom (x + 1 2)))))
!(collapse (let $r (metta (if (superpose (True False)) 42 (cdr-atom (x + 1 2))) $t &self) ($r $t)))

; No declared Expression range, so no such refinement.
!(collapse (let $r (metta (cons-atom + (1 2)) $t &self) ($r $t)))
!(collapse (let $r (metta (collapse (+ 1 2)) $t &self) ($r $t)))

; The library passes the evaluated argument and its types to _new-state.
!(collapse (let $s (metta (new-state (cons-atom + (1 2))) $t &self) ($s $t)))
!(collapse (new-state (if True (cdr-atom (x + 1 2)) (cdr-atom (x - 3 2)))))
