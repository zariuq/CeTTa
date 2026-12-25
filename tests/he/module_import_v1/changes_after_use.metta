; What a call asks its modules, whether they have equations and types for a
; name, is kept.  An answer holds until a module changes: every question here
; is asked before and after such a change, with a second module that has
; nothing to say about it.
!(import! &self mi_changed)
!(import! &m mi_changed)
!(import! &self mi_silent)
!(known 1)
!(collapse (known "one"))

; A supertype that the module has from the beginning.
(: area (-> Shape Number))
(= (area $s) 3)
!(collapse (get-type square))
!(collapse (area square))

; An equation of the module, new and taken back.
!(later 1)
!(add-atom &m (= (later $x) (Later $x)))
!(later 1)
!(add-atom &m (= (later $x) (Again $x)))
!(collapse (later 1))
!(remove-atom &m (= (later $x) (Again $x)))
!(remove-atom &m (= (later $x) (Later $x)))
!(later 1)

; An equation for every head.
!(add-atom &m (= ($any 77) (Any $any)))
!(collapse (later 77))
!(remove-atom &m (= ($any 77) (Any $any)))
!(collapse (later 77))

; A declaration for the name.
!(get-type (later 1))
!(collapse (later "one"))
!(add-atom &m (: later (-> Number Fact)))
!(get-type (later 1))
!(collapse (later "one"))
!(remove-atom &m (: later (-> Number Fact)))
!(get-type (later 1))
!(collapse (later "one"))

; A declaration for an expression with this head, for every expression with
; one part more, and for an expression that no name heads.
!(collapse (get-type (made 1)))
!(add-atom &m (: (made 1) One))
!(collapse (get-type (made 1)))
!(collapse (get-type (made 2)))
!(add-atom &m (: (made $x) (Made $x)))
!(collapse (get-type (made 2)))
!(remove-atom &m (: (made $x) (Made $x)))
!(remove-atom &m (: (made 1) One))
!(collapse (get-type (made 1)))
!(collapse (get-type (1 2)))
!(add-atom &m (: (1 2) Pair))
!(collapse (get-type (1 2)))
!(remove-atom &m (: (1 2) Pair))
!(collapse (get-type (1 2)))

; A declaration for every expression with this part, whatever heads it, and one
; for every atom.
!(collapse (get-type (later 5)))
!(add-atom &m (: ($any 5) (Applied $any)))
!(collapse (get-type (later 5)))
!(remove-atom &m (: ($any 5) (Applied $any)))
!(collapse (get-type (later 5)))
!(add-atom &m (: $any Everything))
!(collapse (get-type (later 5)))
!(remove-atom &m (: $any Everything))
!(collapse (get-type (later 5)))

; A supertype that comes and goes.
!(collapse (get-type circle))
!(collapse (area circle))
!(add-atom &m (:< Circle Shape))
!(collapse (get-type circle))
!(collapse (area circle))
!(remove-atom &m (:< Circle Shape))
!(collapse (get-type circle))
!(collapse (area circle))
