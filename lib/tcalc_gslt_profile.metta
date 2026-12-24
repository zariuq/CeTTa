; Unified SER-style (Focus, Valuation, Resolver) execution profile layer for GSLT modules,
; including linear Value-judgment congruence lowering (|values| + #strict + |rules|).
;
; Bare .module theories remain inert until paired with an explicit execution profile:
;   !(import! &self "lib/tcalc_gslt_profile.metta")
;   !(tcalc:theory-def PATH THEORY LIBRARY)
;       ; (tcalc:inert-theory PATH THEORY LIBRARY LANGUAGE) | refusal
;   !(tcalc:profile-def THEORY-SPEC EXEC-PROFILE)
;       ; (tcalc:profile-ready PATH THEORY LIBRARY FOCUS-KIND FOCUS-SPEC VR-PROFILE SUMMARY) | refusal
;   !(tcalc:profile-observe READY-OR-INERT QUERY)
;       ; (profile-verdict yes WITNESS) | (profile-verdict no ()) | (profile-verdict pending REASON) | refusal
;   !(tcalc:profile-resolve READY-PROFILE CANDIDATES)
;       ; delegates to tcalc:resolve using READY-PROFILE's (valuation, resolver, effects, floor, budget)
;
; Linear Value-judgment congruence lowering is also directly callable:
;   !(tcalc:eval-linear-generate PATH THEORY LIBRARY EVAL-DECL)
;       ; (tcalc:eval-linear-generated LANGUAGE RULES CLAUSES) | refusal
;   !(tcalc:eval-linear-observe OBSERVATION PATH THEORY LIBRARY EVAL-DECL SORT START)
;       ; (observed VERDICT ...) | refusal
; The resolver calls back into the selected observation profile.
!(import! &self "tcalc_gslt_control.metta")
!(import! &self "tcalc_gslt_cek.metta")
!(import! &self "tcalc_gslt_logic.metta")
!(import! &self "gslt/execution/resolve.metta")
!(import! &self "tcalc_gslt_dispatch.metta")
!(import! &self "gslt/execution/profile.metta")
