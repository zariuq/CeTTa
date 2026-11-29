; Writes through the names import-as! gives one module instance, and a copy
; import! makes of the instance after them.
!(import-as! &self import_as_state_lib s)
!(import! &self import_as_state_lib)
; The copy takes the instance's atoms as of the copy, its data included: the
; importer holds its own (loaded once) beside the instance's, which s shows.
!(collapse (match &self (loaded $n) $n))
; A removal through s removes the instance's; the copy keeps its own.
!(remove-atom (s:home) (loaded once))
!(collapse (match &self (loaded $n) $n))
!(collapse (match (s:home) (loaded $n) $n))
; Through s the module's definition is s:known.  The module's own spelling
; there is the importer's symbol, which the instance cannot hold apart from
; the definition: a write that spells it is refused and writes nothing.
!(catch (add-atom (s:home) (= (known) 9)))
!(collapse (s:known))
!(catch (remove-atom (s:home) (= (known) 0)))
!(collapse (s:known))
!(catch (add-atom (s:home) (note known)))
!(catch (add-atoms (s:home) ((note a) (note learn))))
!(collapse (match (s:home) (note $x) $x))
; The name s gives, and a symbol the module does not define, are written.
!(add-atom (s:home) (= (s:known) 9))
!(collapse (s:known))
!(add-atom (s:home) (note unknown-name))
!(collapse (match (s:home) (note $x) $x))
!(remove-atom (s:home) (= (s:known) 9))
!(collapse (s:known))
; The importer's own known, from the copy, is not the instance's.
!(collapse (known))
