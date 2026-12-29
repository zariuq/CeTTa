; Unified SER-style (Focus, Valuation, Resolver) execution profile layer for GSLT modules,
; including linear Value-judgment congruence lowering (|values| + #strict + |rules|).
;
; Bare .module theories remain inert until paired with an explicit execution profile:
;   !(import! &self "lib/tcalc_gslt_profile.metta")
;   !(tcalc:theory-def PATH THEORY LIBRARY)
;       ; (tcalc:inert-theory PATH THEORY LIBRARY LANGUAGE) | diagnostic
;   !(tcalc:profile-def THEORY-SPEC EXEC-PROFILE)
;       ; (tcalc:profile-ready PATH THEORY LIBRARY FOCUS-KIND FOCUS-SPEC VR-PROFILE SUMMARY) | diagnostic
;   !(tcalc:profile-observe READY-OR-INERT QUERY)
;       ; (profile-verdict yes WITNESS) | (profile-verdict no ()) | (profile-verdict pending REASON) | diagnostic
;   !(tcalc:profile-resolve READY-PROFILE CANDIDATES)
;       ; delegates to tcalc:resolve using READY-PROFILE's (valuation, resolver, effects, floor, budget)
;
; Linear Value-judgment congruence lowering is also directly callable:
;   !(tcalc:eval-linear-generate PATH THEORY LIBRARY EVAL-DECL)
;       ; (tcalc:eval-linear-generated LANGUAGE RULES CLAUSES) | diagnostic
;   !(tcalc:eval-linear-observe OBSERVATION PATH THEORY LIBRARY EVAL-DECL SORT START)
;       ; (observed VERDICT ...) | diagnostic
; The resolver calls back into the selected observation profile.
!(import! &self "tcalc_gslt_profile_pure.metta")
!(import! &self "tcalc_gslt_logic.metta")
!(import! &self "tcalc_gslt_dispatch.metta")
!(import! &self "gslt/execution/resolve_plans.metta")
