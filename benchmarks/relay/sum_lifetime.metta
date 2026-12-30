; Charge both searches to the retained method. Ordinary and retained
; readers receive the same list. The total depends on the elements.
!(include "../../examples/relay/observations/sum_law.metta")
!(bind! &goal (rotation-law none))
!(bind! &trial-query (quote (Query Results (Items (3 5 1 7)))))
!(bind! &trial-mode ThroughInput)

(= (discover-score)
   (let (Page ((Proved (Definition $_type $lemma))) $_end)
          (plan:proof &book &append-goal 4000000)
     (plan:proof &book (rotation-law $lemma) 7000000)))

!(include "score_visits.metta")
!(cost &ordinary)
!(cost &shared)
!(issued &d1 &s1)
!(preview-cost &one)
!(preview-cost &first)

; Another proof outside the totals separates the costs of writing
; the local functions and checking them with the receiving kernel.
!(breakdown)
!(world:revoke &hall &a)
!(status &s1)
