; Run one authored dispatch arm against a captured live world. The CEK
; observer must finish with a single guest reply. Use dispatch-world-start
; and dispatch-world-resume to carry the publication epoch between arms.
; A world space holds one (dispatch-world ENCODED-STORE) occurrence.
!(import! &self "tcalc_gslt_cek_occurrences.metta")
!(import! &self (library lib_tcalc_control))
!(import! &self "gslt/execution/dispatch_world.metta")
