; A word that gets its first equations after a function that uses it was
; defined, or was called: the function uses them, one or several.

(= (old $x) (later $x))
(= (inside $x) (pair (later $x) (other $x)))
!(old 7)
!(add-atom &self (= (later 7) 31))
!(old 7)
!(add-atom &self (= (later 7) 32))
!(later 7)
!(old 7)
!(old 8)
!(inside 7)

; An equation for every argument, and one more word in the same body.
!(add-atom &self (= (later $y) (+ $y 1)))
!(old 7)
!(old 8)
!(add-atom &self (= (other 7) (seven)))
!(inside 7)

; They go again, the last one too.
!(remove-atom &self (= (later 7) 32))
!(old 7)
!(remove-atom &self (= (later $y) (+ $y 1)))
!(remove-atom &self (= (later 7) 31))
!(old 7)
!(inside 7)

; A call that is made in between, from a function of functions.
(= (twice $x) (old (old $x)))
!(twice 1)
!(add-atom &self (= (later 1) 2))
!(add-atom &self (= (later 1) 3))
!(twice 1)
!(add-atom &self (= (later 2) 4))
!(twice 1)
