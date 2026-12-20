; nil_pln_core's conditional-probability-consistency divides by the probability
; it tests.  It guards with `if`: `and` evaluates both of its operands, so an
; `and` guard let an integer zero reach (/ $Bs $As), which raised
; (Error (/ 1 0) DivisionByZero).
!(import! &self ../../../showcase/nil_pln_core.metta)

; A zero probability, integer or float, is inconsistent (False) and divides nothing.
!(conditional-probability-consistency 0 1 0)
!(conditional-probability-consistency 0 1 1)
!(conditional-probability-consistency 0.0 0.6 0.0)

; The formula that asks the check: a zero middle term fails the preconditions.
!(deduction-formula (STV 0.5 0.7) (STV 0 0.8) (STV 0.6 0.9) (STV 0.25 0.85) (STV 0 0.95))
!(deduction-formula (STV 0.5 0.7) (STV 0.0 0.8) (STV 0.6 0.9) (STV 0.25 0.85) (STV 0.0 0.95))

; The Deduction constructor computes its result type with that formula.
(: P Atom) (: Q Atom) (: R Atom)
(: pP (≞ P (STV 0.5 0.7)))
(: pQ0 (≞ Q (STV 0 0.8)))
(: pR (≞ R (STV 0.6 0.9)))
(: pPQ (≞ (→ P Q) (STV 0.25 0.85)))
(: pQR (≞ (→ Q R) (STV 0 0.95)))
!(get-type (Deduction pP pQ0 pR pPQ pQR))

; Away from zero the check decides as before, integer and float alike.
!(conditional-probability-consistency 1 1 1)
!(conditional-probability-consistency 0.5 0.6 0.5)
!(conditional-probability-consistency 0.5 0.2 0.9)
!(deduction-formula (STV 0.8 0.9) (STV 0.7 0.8) (STV 0.6 0.7) (STV 0.75 0.8) (STV 0.8 0.75))
(: pQ (≞ Q (STV 0.7 0.8)))
(: pQR7 (≞ (→ Q R) (STV 0.8 0.75)))
(: pPQ7 (≞ (→ P Q) (STV 0.75 0.8)))
(: pP8 (≞ P (STV 0.8 0.9)))
(: pR6 (≞ R (STV 0.6 0.7)))
!(get-type (Deduction pP8 pQ pR6 pPQ7 pQR7))
