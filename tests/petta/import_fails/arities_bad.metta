(= (offered $x $y) (lost $x $y))
(= (offered $x $y) also-lost)
(= (kept $x $y) lost)
; A form can run a second document in the very space this file writes.
!(module:run-source &self "(= (from-text $x $y) also-lost)")
!(println! (inside (from-text a b)))
!(/ 1 0)
; The parser announced this arity before the failure.
(= (deferred $x $y) unread)
