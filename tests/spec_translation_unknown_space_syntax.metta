; Audit: unknown-space error syntax for the core space operations,
; beside right twins on a real space.

!(bind! &known (new-space))
!(add-atom &known token)
!(get-atoms &known)
!(collapse (match &known $x $x))
!(remove-atom &known token)
!(collapse (get-atoms &known))

!(collapse (get-atoms &fresh))
!(collapse (add-atom &fresh token))
!(collapse (remove-atom &fresh token))
!(collapse (match &fresh $x $x))
