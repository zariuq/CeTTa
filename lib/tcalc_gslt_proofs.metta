; Compute the checker of a page's proofs from the page. Each inference
; becomes an operation that builds proofs, and the page then answers what
; a given proof proves. The recording projection returns the proof at
; the first output position of the original judgment.
!(import! &self "tcalc_gslt_theory_maps.metta")
!(import! &self "gslt/interpretation/recorded_equality.metta")
