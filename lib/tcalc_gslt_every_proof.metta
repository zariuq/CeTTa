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
; Local questions take the StageActions value from
; (Ok (StageProgram STAGE PRESENTATION ACTIONS)) returned by
; (gslt:compile-probe-stage STAGE LIBRARY).
;
;   (local-paths ACTIONS SORT FROM TO)       every path FROM ~>* TO
;   (local-judgment ACTIONS CLAIM)           every derivation of CLAIM
;   (local-judgment ACTIONS CLAIM (supply (TERM ...)))
;                                            the same, offering closed terms
;                                            to the unknowns at every level
;   (stage-paths PROBES LEFT RIGHT LIBRARY)  every path at every listed probe
;   (diagram-paths ARROWS LEFT RIGHT LIBRARY)
;                                            every path at every cospan of
;                                            the arrow listing
;   (stage-judgment VISITS POINT LIBRARY)    every derivation at every visit
;
; (every:settings UNIT SCHEDULE) grants UNIT * n per search and check at
; the n-th turn. A path search at rank k pools k such allowances across
; observations of the graph and its walks. Replay still gets UNIT * n.
; A path records the ordered firing choices, including an occurrence
; number when several firings of one rule share a successor. Within a
; conversion, representatives cannot repeat. A directed step opens a
; new conversion and may return to an earlier vertex. SCHEDULE is
; diagonal (fair over probe indices) or sequential (only the first).
; Listings of probes and visits come from the stage search and from the
; route producers of tcalc_gslt_growth (sequences and arrow listings).
!(import! &self "tcalc_gslt_ind.metta")
!(import! &self "gslt/families/every_proof.metta")
