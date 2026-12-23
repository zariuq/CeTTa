; A finite diagram names each stage once and gives one word per stage.
; The word entries are indices into the generator list, starting at zero.
;
;   (diagram (stages A B) (arrows (arrow A (to B MAP)))
;     (cone B (routes (word 0) (word))))
;
; A fragment replaces the finite generators with a listing and the
; indices whose commuting squares are being checked.
;
;   (fragment (stages A B) listing (indices 0)
;     (cone C (routes (word 0 1) (word 1))))
;
; (along SOURCE (legs (via ...) ...) TARGET) supplies one representative
; per source stage. (then-map FIRST SECOND) composes two such maps. Image
; search and replay check an answer in the target at the resulting terms.
; gslt:transport-transform-at applies a leg to a local path or derivation.
; gslt:transport-transform-image accepts a receipt from the source diagram.
; gslt:search-transform-family enumerates concrete pieces or maps, and
; gslt:check-transform-family checks the exact piece, routes and evidence.
; (refinements SHAPE) leaves the receiving cone open. Search visits
; every cone with the whole question, even after an earlier cone checked.
; (generated ARROWS) takes its finite set of origins from the question.
;
; A route acts on the source signature. Compare all sorts and judgment
; heads, and each constructor applied to a full list of rigid parameters.
; Equality here concerns the resulting syntax action. Distinct indices,
; proof histories and declaration origins may still have the same action.
; Modal questions and family actions dispatch to each other on a chosen route.
!(import! &self "tcalc_gslt_behavior.metta")
!(import! &self "gslt/observations/stage_observations.metta")
!(import! &self "gslt/observations/modal.metta")
!(import! &self "gslt/observations/modal_route.metta")
!(import! &self "gslt/observations/modal_family.metta")
!(import! &self "gslt/families/equal_routes.metta")
!(import! &self "gslt/families/relations.metta")
!(import! &self "gslt/families/sequents.metta")
!(import! &self "gslt/families/diagrams.metta")
