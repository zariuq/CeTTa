; Time the recursive same-length replacement, including the first
; search and both checks. The final breakdown uses another search
; outside the totals, on the same book and goal.
!(include "../../examples/relay/observations/subset_law.metta")
!(bind! &proof-fuel 4000000)
(= (discover-score) (plan:proof &book &goal &proof-fuel))
!(bind! &trial-query (quote (Query Results 4)))
!(bind! &trial-mode ThroughSum)
!(include "score_visits.metta")
!(cost &ordinary)
!(cost &shared)
!(issued &d1 &s1)
!(preview-cost &one)
!(preview-cost &first)


!(breakdown)
!(world:revoke &hall &a)
!(status &s1)
