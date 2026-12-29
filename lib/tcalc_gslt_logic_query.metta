; Pure moded shared logic variables, clause freshening, occurs check, Miller
; eigenvariable non-escape (with level lowering), and goal suspension/resumption
; over GSLT modules (works in both HE and PeTTa; no live space transactions).
;
;   !(import! &self "lib/tcalc_gslt_logic_query.metta")
;   !(tcalc:logic-check PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:logic-checked CLAUSE-COUNT MODES), or a diagnostic
;   !(tcalc:logic-query PATH THEORY LIBRARY DECLARATION GOALS)
;       ; (logic-proved ((VAR VALUE) ...)) | (logic-no) | (logic-floundered REMAINING)
;       ; | (logic-unknown fuel) | diagnostic
;   !(tcalc:logic-query-all PATH THEORY LIBRARY DECLARATION GOALS)
;       ; (logic-all STATUS (ANSWER ...)) where STATUS is complete | floundered | unknown-fuel
!(import! &self "tcalc_gslt.metta")
!(import! &self "gslt/execution/logic.metta")
