; ============================================================================
; ROMAN QUERY AUDIT --- audit, top ties, and lightweight pruning
; ============================================================================
;
; This file keeps policy explicit:
;   - QueryAudit      returns all matching candidates,
;   - QueryTopTies    returns all top-confidence ties,
;   - QueryPrunedAudit drops only weaker same-strength candidates.
;
; No default selection policy is imposed here.
;
; Important runtime note:
;   These exact counts are CeTTa-specific. PeTTa reaches a different audit
;   frontier under the same numeric maxsteps on this benchmark.
; ============================================================================

!(import! &self ../lib/lib_pln_query_audit)

(= (STV A) (stv 0.5 0.9))
(= (STV B) (stv 0.25 0.9))
(= (STV C) (stv 0.25 0.9))
(= (STV D) (stv 0.5 0.9))

(= (kb)
   ((Sentence ((Inheritance A B) (stv 0.25 0.9)) (1))
    (Sentence ((Inheritance B D) (stv 0.5  0.9)) (2))
    (Sentence ((Inheritance A C) (stv 0.25 0.9)) (3))
    (Sentence ((Inheritance C D) (stv 0.5  0.9)) (4))))

(= (audit15)
   (PLN.QueryAudit (kb) (Inheritance A D) 15))

(= (audit25)
   (PLN.QueryAudit (kb) (Inheritance A D) 25))

; Each audit is derived once; the policies read the bound audit.
!(bind! &audit15 (audit15))
!(bind! &top15 (PLN.QueryTopTiesFromAudit &audit15))
!(bind! &audit25 (audit25))
!(bind! &top25 (PLN.QueryTopTiesFromAudit &audit25))
!(bind! &pruned25 (PLN.QueryPrunedAuditFromAudit &audit25))

!(println! "===========================================================")
!(println! " ROMAN QUERY AUDIT --- budget 15 and 25")
!(println! "===========================================================")
!(println! ("audit15 :" &audit15))
!(println! ("top15   :" &top15))
!(println! ("audit25 :" &audit25))
!(println! ("top25   :" &top25))
!(println! ("pruned25:" &pruned25))

!(assertEqual (TupleCount &audit15) 2)
!(assertEqual (PLN.TupleContains &audit15 ((stv 0.5 0.9) (1 2))) True)
!(assertEqual (PLN.TupleContains &audit15 ((stv 0.5 0.486) (1 2))) True)
!(assertEqual (PLN.TupleContains &audit15 ((stv 0.5 0.9) (3 4))) False)
!(assertEqual (TupleCount &top15) 1)
!(assertEqual (PLN.TupleContains &top15 ((stv 0.5 0.9) (1 2))) True)
!(assertEqual (TupleCount &audit25) 4)
!(assertEqual (PLN.TupleContains &audit25 ((stv 0.5 0.9) (3 4))) True)
!(assertEqual (PLN.TupleContains &audit25 ((stv 0.5 0.486) (3 4))) True)
!(assertEqual (TupleCount &top25) 2)
!(assertEqual (PLN.TupleContains &top25 ((stv 0.5 0.9) (1 2))) True)
!(assertEqual (PLN.TupleContains &top25 ((stv 0.5 0.9) (3 4))) True)
!(assertEqual (TupleCount &pruned25) 2)
!(assertEqual (PLN.TupleContains &pruned25 ((stv 0.5 0.9) (1 2))) True)
!(assertEqual (PLN.TupleContains &pruned25 ((stv 0.5 0.9) (3 4))) True)
!(assertEqual (PLN.TupleContains &pruned25 ((stv 0.5 0.486) (1 2))) False)
!(assertEqual (PLN.TupleContains &pruned25 ((stv 0.5 0.486) (3 4))) False)

!(println! "All Roman query audit checks passed.")
