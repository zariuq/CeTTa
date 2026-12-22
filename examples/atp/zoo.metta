;; Run from the CeTTa root under PeTTa extended. The optional XGBoost
;; host and Datalog compiler are not needed for this tour.
!(import! &self ./guidance.metta)
!(import! &self ./nil_chainer.metta)
!(import! &self ./connection_tptp.metta)
!(import! &self ./equality.metta)

; The same proof checker judges every scheduling discipline.
!(guide:case oldest "tests/atp/problems/superposition_unit.p" 32)
!(guide:case guide:hand "tests/atp/problems/superposition_unit_satisfiable.p" 32)

; Refute the same three units using a ground instance and congruence.
; The evidence identifies the two opposite occurrences and the equation.
!(eu:prove "tests/atp/problems/superposition_unit.p" TPTP:NoLibraryRoot 1)

; Transfer an identity proof to a different formula. Its two applications
; of modus ponens still count when using the lemma in a single step.
!(let* (($rb (nc:p2)) ($p (nc:prepare)) ($book (new-space set))
        ($cold (nc:controller $p $rb $book 5 ((mp 1)) 2 10000))
        ($one (nc:forward $rb $cold (imp p p)))
        ($_learned (nc:learn $book $one))
        ($warm (nc:controller $p $rb $book 5 ((mp 1)) 2 10000))
        ($short (nc:controller $p $rb $book 5 ((mp 1)) 1 10000)))
   (Transfer $one (nc:forward $rb $warm (imp (notp q) (notp q)))
                  (nc:forward $rb $short (imp p p))))

; Two distinct instantiations of the same universally quantified clause.
!(cx:prove "tests/atp/problems/renaming_two_steps.p" TPTP:NoLibraryRoot 5)

; A non-clausal extension descends through a conjunction without
; distributing it over the disjunction. Removing the goal breaks replay.
!(bind! &matrix (new-space))
!(add-atom &matrix (row root (pos p)))
!(add-atom &matrix (row mixed (And (pos q) (Or (neg p) (Or (neg p) (pos q))))))
!(add-atom &matrix (row goal (neg q)))
!(let* (((Refuted $proof) (cx:attempt &matrix root 4))
        ($_edit (remove-atom &matrix (row goal (neg q))))
        ($now (collapse (cx:verify &matrix $proof))))
    (Withdrawn $proof (if (== $now ()) Rejected $now)))
