; Bulk add-atoms with a collapse source shape into a renamed import-as! view
; must not bypass prefix renaming and hijack the module's prefixed definition.
!(import-as! &self import_as_state_lib s)
!(before (collapse (s:known)))
!(bind! &payload (new-space))
!(add-atom &payload (= (known) 99))
!(catch (add-atoms (s:home) (collapse (get-atoms &payload))))
!(after (collapse (s:known)))
