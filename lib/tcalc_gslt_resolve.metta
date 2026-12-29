; Parametric Valuation (V) & Resolver (R) library over Focus (F) engines and
; transactional commitment (tcalc:commit-first).
;
;   !(import! &self "lib/tcalc_gslt_resolve.metta")
;   !(tcalc:resolve-check PROFILE)
;       ; (tcalc:resolve-checked VALUATION RESOLVER EFFECTS BUDGET), or a diagnostic
;   !(tcalc:resolve PROFILE CANDIDATES)
;       ; (resolved NAME ANSWER GRADE WITNESS)
;       ; | (resolved-sample NAME ANSWER (Prob P) WITNESS)
;       ; | (resolved-join VALUE NAMES)
;       ; | (resolved-dist ((NAME PROB) ...) TOTAL-WEIGHT)
;       ; | (resolved-evidence (Ev POS NEG) (STV S C) NAMES)
;       ; | (resolve-pending NAME REASON)
;       ; | (resolve-unknown budget DECIDED-NAMES)
;       ; | (resolve-exhausted REASON)
;       ; | (resolve-commit-failed NAME)
;       ; | (tcalc:resolve-invalid REASON DETAIL)
;
; Profile syntax:
;   (profile
;     (valuation boolean | tropical-min | tropical-max | powerset | stochastic | pln | (pln-scalar expected-utility))
;     (resolver first-commit | argmax | argmin | collect-join | distribution | (sample SEED) | map-mode | collapse-evidence)
;     (effects pure | speculative-commit | immediate-once)   ; optional, default speculative-commit
;     (on-commit-fail stop | retry-next)                     ; optional, default stop
;     (floor EPS)                                            ; optional, non-negative float (stochastic only, default 0.0)
;     (budget N))                                            ; optional, non-negative int (default 1000)
;
; Each candidate in CANDIDATES is:
;   (cand NAME GUARD GRADE PLAN ANSWER)
; where GUARD is one of:
;   (verdict (observed yes|no|unknown))
;   (obs-control OBS PATH THEORY LIB DECL SORT START)
;   (obs-cek OBS PATH THEORY LIB DECL SORT START)
;   (obs-logic PATH THEORY LIB DECL GOALS)
!(import! &self "tcalc_gslt_profile.metta")
