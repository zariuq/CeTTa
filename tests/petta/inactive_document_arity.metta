; A signature is registered as the document is read. An equation of a
; different arity cannot supply its answer. An equation of the right
; arity that fails to match gives no answer.
(= (offered $x) (one $x))
!(Before (collapse (offered 1 2)))
(= (offered 3 $y) (two $y))
!(Miss (collapse (offered 1 2)))
!(Hit (collapse (offered 3 2)))
!(remove-atom &self (= (offered 3 $y) $body))
!(After (collapse (offered 1 2)))
!(Excess (collapse (catch (offered 1 2 3))))

; A registered rule can expand only where it has a body.
!(add-translator-rule! expand-pair)
(= (expand-pair $x) (quote (+ $x 1)))
!(Before (collapse (expand-pair 2 3)))
(= (expand-pair $x $y) (quote (* $x $y)))
!(Hit (collapse (expand-pair 2 3)))
!(remove-atom &self (= (expand-pair $x $y) $body))
!(After (collapse (expand-pair 2 3)))
!(Other (collapse (expand-pair 2)))
!(Excess (collapse (catch (expand-pair 2 3 4))))
