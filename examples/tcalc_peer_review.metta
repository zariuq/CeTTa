; Run from the repository root with ./cetta examples/tcalc_peer_review.metta
; An editor changes a single-reader policy into a panel. Each reviewer
; sees the same paper. This policy checks only authorship and subject.
; A reviewer who wrote the paper must recuse even when qualified.
!(import! &self "peer_review_policy.metta")

; Run the actual endpoint of the transported path. The second paper
; changes both the author and the subject without changing the policy.
!(let* (((Arrived $stage (prove "Program" $start ~>* $policy $trace)) (peer:panel (peer:file) ("Workshop")))
        ($steps (cdr-atom $trace))
        ((Compiled $rules $frames $program) (gslt:compile-inferences (peer:file) "Trials" LNil))
        ($mira ("Expert" ("Mira") ("Ecology")))
        ($kai ("Expert" ("Kai") ("Ecology")))
        ($sam ("Expert" ("Sam") ("Logic"))))
   (peer-review
     (compilation (map-atom $steps $part (peer:action $part)))
     (ecology (peer:trial $program $policy ("Manuscript" ("Mira") ("Ecology")) $mira $kai))
     (logic (peer:trial $program $policy ("Manuscript" ("Kai") ("Logic")) $mira $sam))))
