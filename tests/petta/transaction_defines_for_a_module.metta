; The body of a module's function runs in the space that imports the module.
; What a transaction defines there is called from the body inside the
; transaction, however often the function was called before, and outside only
; once the transaction is committed.
!(import-as! &self transaction_defines_for_a_module_lib m)
!(bind! &notes (new-space))
!(m:wrap 7)

; Other definitions come between the calls first.
!(transaction (progn
   (add-atom &self (= (unrelated-a) 1))
   (m:wrap 2)
   (add-atom &self (= (unrelated-b) 1))
   (m:wrap 3)
   (add-atom &self (= (unrelated-c) 1))
   (add-atom &self (= (later $x) (* $x 10)))
   (println! (inside (m:wrap 7) (m:pair-of 1)))
   (empty)))
!(m:wrap 7)

; Definitions in another space between the calls, and one transaction in
; another, which is given up.
!(transaction (progn
   (add-atom &notes (= (noted-a) 1))
   (m:pair-of 2)
   (add-atom &notes (= (noted-b) 1))
   (m:pair-of 3)
   (add-atom &notes (= (noted-c) 1))
   (add-atom &self (= (later $x) (* $x 10)))
   (println! (outer (m:pair-of 1)))
   (collapse (transaction (progn
      (add-atom &self (= (deeper $x) (+ $x 100)))
      (println! (inner (m:pair-of 1)))
      (empty))))
   (m:pair-of 4)))
!(m:pair-of 1)

; What a transaction removes is data inside it, and a function again after it.
!(transaction (progn
   (remove-atom &self (= (later $x) (* $x 10)))
   (println! (removed (m:pair-of 1)))
   (empty)))
!(m:pair-of 1)
