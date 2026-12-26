; The third guest has no stated preference. What can we infer?
!(import! &self fd)
!(bind! &early (quote ((1 2) (1 2 3) (1 2 3))))
!(bind! &later (quote ((1 2) (1 2) (1 2 3))))
!(fd:project &early Apart 2)
!(fd:project &later Apart 2)
!(fd:project &later Free 2)

; A tight group reserves its entire pool. Recheck that particular
; reason, not just the value computed from the old rows.
!(bind! &why (fd:hall &later Apart (0 1)))
!(fd:refine &later Apart &why)
!(fd:refine &early Apart &why)
!(fd:refine &later Free &why)
!(fd:project ((1 2) (1 2) (1 2)) Apart 2)
