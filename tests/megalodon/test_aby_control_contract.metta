; Declared-search and check-before-commit publication contract for Megalodon `aby`
; (MegalodonAbyAgenda.module, theory AbyAgenda), using lib/tcalc_gslt_control.metta
; without modifying LocalAssumptionSearch.module, ScopedImplication.module, or tests/tcalc.
;
; Mirrors the 6 goals of tests/megalodon/verdict/aby-search.mg:
;   1. and_comm:  (A /\ B) => (B /\ A)                         -> published
;   2. or_comm:   (A \/ B) => (B \/ A)                         -> published
;   3. iff_trans: (A <-> B) => ((B <-> C) => (A <-> C))        -> published
;   4. eq_trans:  (x = y) => ((y = z) => (x = z))              -> published
;   5. uses_hint: (A <-> B) => (B => A)                        -> published
;   6. peirce:    (((A => B) => A) => A)                       -> NOT published (unproved)
; Plus fuel-exhausted control on and_comm (fuel 1)             -> NOT published (incomplete)
!(import! &self "../../lib/tcalc_gslt_control.metta")
!(import! &self (library lib_tcalc_control))

!(bind! &aby_tickets (new-space))
!(bind! &aby_published (new-space))
!(add-atom &aby_tickets (ticket and_comm))
!(add-atom &aby_tickets (ticket or_comm))
!(add-atom &aby_tickets (ticket iff_trans))
!(add-atom &aby_tickets (ticket eq_trans))
!(add-atom &aby_tickets (ticket uses_hint))
!(add-atom &aby_tickets (ticket peirce))
!(add-atom &aby_tickets (ticket fuel_exhausted))

(= (aby-mod) "tests/megalodon/MegalodonAbyAgenda.module")
(= (aby-decl) (agenda (judgment "AbyProves") (holds "AbyYes")))

(= (publish-aby-goal $name $obs $goal)
   (case (tcalc:control-observe $obs (aby-mod) "AbyAgenda" LNil (aby-decl) "Judgment" $goal)
     (((observed yes)
       (tcalc:commit-first
         ((take &aby_tickets (ticket $name))
          (absent &aby_published (certified $name))
          (make &aby_published (certified $name)))
         (published $name)))
      ($verdict (not-published $name $verdict)))))

!(publish-aby-goal and_comm (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"And\"(\"AtomA\", \"AtomB\"), \"And\"(\"AtomB\", \"AtomA\")))")
!(publish-aby-goal or_comm (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"Or\"(\"AtomA\", \"AtomB\"), \"Or\"(\"AtomB\", \"AtomA\")))")
!(publish-aby-goal iff_trans (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"Iff\"(\"AtomA\", \"AtomB\"), \"Imp\"(\"Iff\"(\"AtomB\", \"AtomC\"), \"Iff\"(\"AtomA\", \"AtomC\"))))")
!(publish-aby-goal eq_trans (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"Eq\"(\"ObjX\", \"ObjY\"), \"Imp\"(\"Eq\"(\"ObjY\", \"ObjZ\"), \"Eq\"(\"ObjX\", \"ObjZ\"))))")
!(publish-aby-goal uses_hint (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"Iff\"(\"AtomA\", \"AtomB\"), \"Imp\"(\"AtomB\", \"AtomA\")))")
!(publish-aby-goal peirce (observe)
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"Imp\"(\"Imp\"(\"AtomA\", \"AtomB\"), \"AtomA\"), \"AtomA\"))")
!(publish-aby-goal fuel_exhausted (observe (fuel 1))
   "\"AbyProves\"(\"Empty\", \"Imp\"(\"And\"(\"AtomA\", \"AtomB\"), \"And\"(\"AtomB\", \"AtomA\")))")
!(published-set (collapse (get-atoms &aby_published)))
!(remaining-tickets (collapse (get-atoms &aby_tickets)))
