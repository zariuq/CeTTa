; Moded shared logic variables, clause freshening, occurs check, Miller eigenvariable
; non-escape (with level lowering), and goal suspension/resumption over GSLT modules,
; integrated with transactional commitment (tcalc:commit-first).
;
;   !(import! &self "lib/tcalc_gslt_logic.metta")
;   !(tcalc:logic-check PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:logic-checked CLAUSE-COUNT MODES), or a diagnostic
;   !(tcalc:logic-query PATH THEORY LIBRARY DECLARATION GOALS)
;       ; (logic-proved ((VAR VALUE) ...)) | (logic-no) | (logic-floundered REMAINING)
;       ; | (logic-unknown fuel) | diagnostic
;   !(tcalc:logic-query-all PATH THEORY LIBRARY DECLARATION GOALS)
;       ; (logic-all STATUS (ANSWER ...)) where STATUS is complete | floundered | unknown-fuel
;   !(tcalc:logic-resolve POLICY ARMS)
;       ; (dispatched NAME ANSWER WITNESS) | (dispatch-pending NAME floundered|unknown)
;       ; | (dispatch-exhausted LAST) | diagnostic
;
; Declaration syntax:
;   (logic
;     (holds "Yes")
;     (mode "Pred" (in out))     ; optional, repeatable (distinct predicates); modes: in | out | ground | any
;     (universal "Forall")       ; optional, constructor taking 1 binder parameter ^x.Goal
;     (fuel 500))                ; optional step budget (positive int, default 500)
;
; GOALS is a PeTTa expression tuple of .module pattern strings sharing query variables, e.g.:
;   ("\"Good\"(x)" "\"Path\"(\"A\", x)")
!(import! &self "tcalc_gslt_logic_query.metta")
!(import! &self (library lib_tcalc_control))
!(import! &self "gslt/execution/logic_plans.metta")
