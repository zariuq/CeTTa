; Import from a driver to check other tracks and try other panels.
; The runnable example is examples/tcalc_peer_review.metta.
!(import! &self "../lib/tcalc_gslt_ind.metta")

(= (peer:file) "examples/PeerReview.module")

; One design decision in Single. The address descends under the paper
; binder and then into field 1 of Review, past the track in field 0.
(= (peer:policy $track)
   (let* (($before ("ForPaper" (paper. ("Review" $track (reader. ("Assess" paper reader))))))
          ($after ("ForPaper" (paper. ("Review" $track (reader.
                    ("Exclude" ("Author" paper) reader ("Expertise" ("Subject" paper) reader))))))))
     (prove "Program" $before ~> $after (witness (rewrite "Expand" (at 0 0 1 0) $after)))))

; Copy the function of a reviewer. Each slot binds a fresh argument.
(= (peer:panel $file $track)
   (ind:carry path (stage $file "Single")
     (LCons (to (stage $file "Panel")
       (interpret (sorts)
         (operators ("Review" "\"Pair\"(track,^lead.?f[lead],^alternate.?f[alternate])"))
         (judgments))) LNil)
     (peer:policy $track) LNil "budget=50000"))

; Extract reads the author and topic. Prioritize puts the authorship
; check before the subject test. Read both actions from the proof.
(= (peer:action (prove "Program" $before ~> $after
     (witness (rewrite $slot $place $result (premises (scope (sorts "Paper" "Reviewer")
       (lam (lam (step "Decision" $asked $decided (witness (rewrite $rule $at $reached)))))))))))
   ($slot $rule))

(= (peer:final $value)
   (case $value
     ((("Invite" $_) True) (("Recuse" $_) True) (("OutsideField" $_) True) ($_ False))))

; Ask for all reachable reports. Check each finished answer in the
; receiving program, including any judgments of distinct people or topics.
(= (peer:checked $program (reached (prove "Report" $start ~>* $end $proof)))
   (case $end
     ((("Results" $track $first $second)
       (if (and (peer:final $first) (peer:final $second))
           (case (gslt:run-stage-goal $program (check-proof (prove "Report" $start ~>* $end $proof))
                   "budget=100000")
             ((((proof checked $_)) $end) ($bad $bad)))
           (empty)))
      ($_ (empty)))))

(= (peer:trial $program $policy $paper $lead $alternate)
   (let $query (reachable "Report" ("Try" $policy $paper $lead $alternate))
     (case (gslt:reverse (gslt:tuple-list (gslt:run-stage-goal $program $query "budget=300000")))
       (((LCons (reachable complete $_) $rows)
         (let $goals (gslt:list-to-tuple $rows) (collapse (peer:checked $program (superpose $goals)))))
        ((LCons $status $_) $status)))))
