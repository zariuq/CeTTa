; Flat CEK refocusing machine generated from declarative evaluation schemas.
; Accepts the exact same (evaluation (values V ...) (strict C I ...) ...)
; declaration as lib/tcalc_gslt_control.metta, but lowers evaluation contexts
; into an explicit continuation stack (Danvy-Nielsen refocusing) with zero
; step premises for ordinary strictness. A local root attempt at a data head
; returns on a closed miss. Linear roots use disjoint residual patterns.
; Repeated variables use constructor comparisons before offering all hits.
;
;   !(import! &self "lib/tcalc_gslt_cek.metta")
;   !(tcalc:cek-generate PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:cek-generated LANGUAGE CONTROL RULES CLAUSES), or a diagnostic
;   !(tcalc:cek-observe OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START)
;       ; (observed VERDICT ...), or a diagnostic
;   !(tcalc:cek-observe-write OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START OUT)
;       ; (tcalc:gslt-written OUT), or a diagnostic
;
; Inside OBSERVATION, (target (value "V")) is shorthand for the halted state
; (target (term "\"CekDone_<SORT>\"(V)")), while (target (term "STATE"))
; observes arbitrary CekState terms directly.
!(import! &self "tcalc_gslt_observe.metta")
!(import! &self "tcalc_gslt_cases.metta")
!(import! &self "gslt/execution/cek_equality.metta")
!(import! &self "gslt/execution/cek_premises.metta")
!(import! &self "gslt/execution/cek.metta")
