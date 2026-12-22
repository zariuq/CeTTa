; Did a worker commit the job, or did the job disappear?
; Each tick prints a record. The letters are membership graphs:
; 0 = idle; 1 = status only; 2 adds a job reference; 3 also links
; to a commit ticket; 4 continues through a cyclic history.
!(import! &self relay_trace_pairs)
!(import! &self relay_relations)
!(bind! &log (() (0) (1) (2) (4)))

; Row i lists possible next states from state i. The final vector says
; which record each state emits. Both models start by printing idle.
!(bind! &sent (Monitor 0 ((1 2) (1) (3) (1)) (0 3 4 3)))
!(bind! &lost (Monitor 0 ((1 2) (1) (3) (1)) (0 1 2 2)))

; Read just the status. One indistinguishable cycle defeats a guarantee
; for all runs. The last point in the path repeats an earlier one.
!(bind! &cycle (twin:diagnose &log &sent &lost 1))
!(AtDepth 1 &cycle)
!(twin:check &log &sent &lost 1 &cycle)

; Looking for a job reference exposes the immediate loss on one branch.
; The retry branch keeps that reference for two ticks. The ranks prove
; four records suffice, including idle, and that three need not suffice.
!(bind! &delay (twin:diagnose &log &sent &lost 2))
!(AtDepth 2 &delay)
!(twin:check &log &sent &lost 2 &delay)
!(twin:check &log &sent &lost 2 &cycle)

; The matching pairs form a material relation. Their transitions give
; another graph, now well-founded. Swapping the coordinates matters.
!(bind! &graph (twin:product &log &sent &lost 2))
!(let (Compatible $pairs $steps) &graph
   (let $r (relation:build $pairs 100)
     (Reading (set:member (relation:pair 1 2) $r)
              (set:member (relation:pair 2 1) $r)
              (set:interpret $steps foundation))))

; A commit-ticket sensor needs only two records.
!(twin:diagnose &log &sent &lost 3)

; Ask for the trade-off rather than guessing either budget. Each
; option includes the evidence for its own exact deadline.
!(let (Options $xs) (twin:options &log &sent &lost)
   (map-atom $xs ($d (Separated $n $ranks))
      (LogPlan (Depth $d) (Records $n) (twin:check &log &sent &lost $d (Separated $n $ranks)))))

; Change the worker: it can retry indefinitely, or eventually report
; failure. Without a fairness assumption, one successful exit is not enough.
!(bind! &retry (Monitor 0 ((1 2) (1) (2 3) (1)) (0 1 2 2)))
!(twin:check &log &sent &retry 2 &delay)
!(twin:diagnose &log &sent &retry 2)
!(twin:diagnose &log &sent &retry 3)

; A candidate that survives two levels of detail may fail at three.
; The dictionary is shared by the two monitors at a given depth. Entry
; 2 is a record with a job reference. State 1 on the left and state 2
; on the right can both emit it. The reversed pair cannot.
!(import! &self relay_trace_fibres)
!(bind! &point (twin:point 1 2 2))
!(let (Fibre $reports $family) (twin:fibre &log &sent &lost 2)
    (Local (let $p &point (car-atom (type:check $p $family)))
           (let $bad (twin:point 2 1 2) (car-atom (type:check $bad $family)))))
!(let (Fibre $reports $family) (twin:fibre &log &sent &lost 3)
    (Finer (let $p &point (car-atom (type:check $p $family)))))
