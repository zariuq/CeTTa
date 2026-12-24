; Finite proof tables on a filtered diagram. A table names occurrences,
; so equal events may occupy different positions. A generator specifies
; one receiving position per occurrence, in the order of the source.
; Check the ordinary diagram before testing this additional observation.
;
; (gslt:check-transform-event-cone DIAGRAM
;   (tables (at STAGE CLAIM ...) ...)
;   (actions (at GENERATOR INDEX ...) ...) LIBRARY WORK)
;
; Each CLAIM is a typed one-step receipt, possibly open under a scope.
; Each INDEX is zero-based. The answers retain the images of every
; position at the common stage. A fragment covers only its listed data.
;
; (gslt:check-transform-event-map MAP TABLES ACTIONS LEGS LIBRARY WORK)
; The tables include the common receiving vertex. ACTIONS describes
; the generators of the source. LEGS gives (at STAGE INDEX ...) for
; each source vertex in order, naming positions in the receiving table.
!(import! &self "tcalc_gslt_ind.metta")
!(import! &self "gslt/observations/event_maps.metta")
