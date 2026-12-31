; Imported by transaction_defines_for_a_module.metta. The module defines
; neither `later` nor `deeper`.
(= (wrap $x) (later (+ $x 1)))
(= (pair-of $x) (both (later $x) (deeper $x)))
