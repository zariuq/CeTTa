; Observations at a common stage, including different presentations of
; the same term. A positive image claim concerns exactly the reached stage.
;
;   (observe declared step LEFT RIGHT)
;   (observe compatible reach LEFT RIGHT)
;   (cover declared presentation ORIGIN (points (point SORT TERM) ...))
;
; LEFT and RIGHT are (at STAGE SORT TERM). The observer can request
; same, conversion, step, reach, modulo or behavior. Reach is a finite
; sequence of primitive moves, with equality of endpoints as the empty
; case. Modulo also permits a final change of representative.
!(import! &self "tcalc_gslt_ind.metta")
