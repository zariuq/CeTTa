; Confirm that the MeTTa interface (both mg:check-document and retained
; sessions) runs the compiled MegalodonKernel.module kernel rather than the
; test-only hand-written C oracle.
;
; 1. On tests/megalodon/verdict/budget.mg, theorem Large takes 23 compiled
;    rule-step work units (vs 21 in the hand-written oracle): budget 22 marks
;    Large out-of-budget and UsesLarge dependent, while budget 23 verifies all
;    four theorems.
; 2. In a retained session after mg:define introduces a new immutable TermTrie
;    root, re-checking rows (1 2) charges 6 compiled work units (2 for row 1
;    + 2 for row 2 loop/rule + 2 for C_tm_norm_tt/C_delta_tt_named on the new
;    TermTrie root; the hand-written oracle reused its node-cached m->dnf and
;    charged 4).
!(import! &self megalodon)
!(case (mg:check-document () "tests/megalodon/verdict/budget.mg" ((theorem-work 22)))
   (((Megalodon.document $theory $authority $verdict $summary $entries)
     ($verdict $entries))))
!(case (mg:check-document () "tests/megalodon/verdict/budget.mg" ((theorem-work 23)))
   (((Megalodon.document $theory $authority $verdict $summary $entries)
     ($verdict $entries))))

!(let $state (mg:new-theory-state custom) (bind! &th $state))
(= (T) (mg:use (get-state &th)))
(= (AUTH) (mg:authority (get-state &th)))
!(mg:parameter (AUTH) "A" (Tp.prop))
!(bind! &rows (new-space))
!(add-atom &rows (Megalodon.node 1 (Megalodon.row (Megalodon.judgment (Megalodon.context 0 (types) (hypotheses (Tm.named "A"))) (Tm.named "A")) (Megalodon.hyp 0) (parents) 0)))
!(add-atom &rows (Megalodon.node 2 (Megalodon.row (Megalodon.judgment (Megalodon.context 0 (types) (hypotheses)) (Tm.imp (Tm.named "A") (Tm.named "A"))) (Megalodon.proofLam (Tm.named "A")) (parents 1) 0)))
!(let $s1 (mg:session-begin (T) &rows) (mg:session-advance $s1 &rows (1 2) 0 0))
!(mg:define (T) "AA" (Tp.prop) (Tm.imp (Tm.named "A") (Tm.named "A")))
!(bind! &lazy-rows (new-space))
!(add-atom &lazy-rows (Megalodon.node 1 (Megalodon.row (Megalodon.judgment (Megalodon.context 0 (types) (hypotheses (Tm.named "A"))) (Tm.named "A")) (Megalodon.hyp 0) (parents) 0)))
!(add-atom &lazy-rows (Megalodon.node 2 (Megalodon.row (Megalodon.judgment (Megalodon.context 0 (types) (hypotheses)) (Tm.named "AA")) (Megalodon.proofLam (Tm.named "A")) (parents 1) 0)))
!(let $s2 (mg:session-begin-mode (T) &lazy-rows lazy) (mg:session-advance $s2 &lazy-rows (1 2) 0 0))
!(let $s3 (mg:session-begin (T) &rows) (mg:session-advance $s3 &rows (1 2) 0 0))
