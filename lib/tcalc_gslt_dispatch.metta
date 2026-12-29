; Declared dispatch and guarded ordered-otherwise resolution over GSLT modules and live CeTTa spaces.
;
;   !(import! &self "lib/tcalc_gslt_dispatch.metta")
;   !(tcalc:dispatch-generate PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:dispatch-generated LANGUAGE CONTROL RULES CLAUSES), or a diagnostic
;   !(tcalc:dispatch-observe OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START)
;       ; (observed VERDICT ...), or a diagnostic
;   !(tcalc:dispatch-resolve POLICY ARMS)
;       ; (dispatched NAME ANSWER) | (dispatch-pending NAME unknown) | (dispatch-exhausted NAME) | diagnostic
;
; ---- Guarded ordered otherwise & effect isolation ----
;   (tcalc:dispatch-resolve speculative-commit|immediate-once ARMS)
; Each arm is (guarded NAME GUARD PLAN ANSWER) or a final (otherwise NAME PLAN ANSWER), where GUARD
; evaluates to an observation verdict (observed yes|no|unknown ...).  Crucially, an earlier arm
; whose guard returns (observed unknown) NEVER falls through to otherwise: it returns
; (dispatch-pending NAME unknown).  Under speculative-commit, each arm's plan runs via
; tcalc:commit-first (private transaction; failed/pending candidates roll back); under
; immediate-once, plan steps execute directly on live spaces without rollback (matching HE/PeTTa
; once semantics in docs/stream-control.txt).
!(import! &self "tcalc_gslt_cases.metta")
!(import! &self (library lib_tcalc_control))
!(import! &self "gslt/execution/dispatch_plans.metta")
