; Equal readings from two contexts retain separate justifications.
; A review names one particular correspondence to the lab record.
!(import! &self work)
!(bind! &links (new-space))
!(bind! &reviews (new-space))
!(add-atom &links (Bridge a1 alice dawn lab))
!(add-atom &links (Bridge b1 bob noon lab))
!(add-atom &reviews (Reviewed a1))
!(add-atom &reviews (Reviewed b1))

(= (reading) (Observation a1 alice dawn 7))
(= (reading) (Observation b1 bob noon 7))
(= (admit (Observation $id $who $when $value))
   (match &links (Bridge $id $who $when lab)
     (match &reviews (Reviewed $id) (Accepted $id $value))))

!(collapse (admit (Observation b1 bob noon 7)))

; The first answer has been accepted when the second consumer pauses.
; Replace Bob's correspondence with a new one having the same endpoints.
!(let* (($h (work:then (reading) admit))
        ((taken () paused) (work-take $h 1))
        ((taken ($first) paused) (work-take $h 2))
        ($view (work:view $h)))
   (match $view (Work:Input $ticket (Observation b1 bob noon 7))
     (let* (($r (remove-atom &links (Bridge b1 bob noon lab)))
            ($w (add-atom &links (Bridge b2 bob noon lab))))
       (History $first (work-take $h 2)))))

; Alice still qualifies. Only the new link can support Bob now,
; and it requires its own review.
!(collapse (admit (Observation a1 alice dawn 7)))
!(collapse (admit (Observation b1 bob noon 7)))
!(collapse (admit (Observation b2 bob noon 7)))
!(add-atom &reviews (Reviewed b2))
!(collapse (admit (Observation b2 bob noon 7)))
