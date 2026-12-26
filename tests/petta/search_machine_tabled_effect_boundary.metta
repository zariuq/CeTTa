!(import! &self (library lib_tabling))

!(tabled (changing $x))
(= (changing one) pure)
!(collapse (changing one))

; Adding an equation to a table's own definition invalidates the first
; answer. Replaying the new table leaves the recorded change alone.
(= (record-change)
   (add-atom &effects changed))
(= (changing one)
   (record-change))
!(collapse (changing one))
!(collapse (changing one))
!(collapse (get-atoms &effects))
