; Distinct representatives for ground rows (KEY CHOICE ...), with a
; different key for each position. Keys and offers use the caller's
; equality. In HE, 1 and 1.0 name the same choice. In PeTTa they differ.
; Use ground values that compare equal to themselves.
; In HE, pass the value of a computation with let. In PeTTa, quote
; rows that contain expressions meant as data. See examples/csp_sittings.metta.
;
; csp:distinct removes each choice that belongs to no complete assignment.
; Row order, choice order and repeated offers are preserved. If there is
; no solution, all rows retain their keys and have no offers.
;
; Ask csp:why about (KEY VALUE) in the original rows. A supported offer
; has a witness (sdr ((KEY VALUE) ...)). A blocked offer has a reason
; (because (/= KEY VALUE) (hall (OTHER ...) (POOL ...))). Those rows
; have exactly as many options between them as there are rows, so they
; use the entire pool. A shortage in the original problem gives
; (hall (KEY ...) (POOL ...)) with fewer options than rows. An offer
; missing from the input gives (absent (KEY VALUE)).
;
; To reuse a witness after an edit, check that it still covers every
; subject and each selected offer is still present. A Hall reason depends
; on all the offers of its named rows staying inside the given pool.
; For an exclusion, also check that the question still names an offer.
(: __cetta_lib_csp_distinct (-> Atom Atom))
(: __cetta_lib_csp_why (-> Atom Atom Atom))
(: csp:distinct (-> Atom Expression))
(: csp:why (-> Atom Atom Expression))
(= (csp:distinct $rows) (__cetta_lib_csp_distinct $rows))
(= (csp:why $rows $pair) (__cetta_lib_csp_why $rows $pair))
