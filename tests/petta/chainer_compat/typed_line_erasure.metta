; PeTTa's typed line erases (the T x) and (brand T x) to x when it compiles a
; program.  Corrected stable PeTTa has neither form: CeTTa reads both as
; data in every profile.  A program written for the typed line runs here
; with these two equations, which give each form the meaning its erasure
; had.  The other typed-line forms PeTTaChainer uses, `data` and the `@`
; as-pattern of match, are extended-profile operations of CeTTa.
(= (the $type $value) $value)
(= (brand $type $value) $value)
