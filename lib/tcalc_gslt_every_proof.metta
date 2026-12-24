; Enumerate paths and derivations with a resumable cursor.
;
; gslt:stage-search-diagonal keeps serving callers that ask for one proof.
; The cursor publishes checked proofs once per key, in order of discovery.
; Its state is an ordinary atom that can be printed, stored and resumed in
; another process. One round does finite work. Work bounds belong to the
; cursor's settings, never to the program being searched.
;
;   (every:start QUESTION SETTINGS)          a cursor before any round
;   (every:advance CURSOR)                   (every:advanced NEW CURSOR)
;   (every:resume CURSOR ROUNDS)             the cursor after more rounds
;   (every:published CURSOR)                 the receipts published so far
;   (every:status CURSOR)                    (exhausted CERTIFICATE) or (open)
;
; Questions:
;   (local-paths PROGRAM SORT FROM TO)       every path FROM ~>* TO
;   (local-judgment PROGRAM CLAIM)           every derivation of CLAIM
;   (local-judgment PROGRAM CLAIM (supply TERM ...))
;                                            the same, offering closed terms
;                                            to the unknowns at every level
;   (stage-paths PROBES LEFT RIGHT LIBRARY)  every path at every listed probe
;   (diagram-paths ARROWS LEFT RIGHT LIBRARY)
;                                            every path at every cospan of
;                                            the arrow listing
;   (stage-judgment VISITS POINT LIBRARY)    every derivation at every visit
;
; Settings: (every:settings UNIT SCHEDULE). A description served for the
; n-th time grants UNIT * n per search and check. For a path of rank k,
; one native call pools the k per-step allowances. The separate replay
; still gets UNIT * n. SCHEDULE is diagonal (fair dovetailing over
; probe indices) or sequential (all work to the first index, for contrast).
; Listings of probes and visits come from the stage search and from the
; route producers of tcalc_gslt_growth (sequences and arrow listings).
!(import! &self "tcalc_gslt_ind.metta")
!(import! &self "gslt/families/every_proof.metta")
