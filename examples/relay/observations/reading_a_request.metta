; The same stored request has two interpretations. Only run the
; selected field. Evaluating the second field would leave a trace.
!(bind! &events (new-space))
!(bind! &east (new-space))
!(bind! &west (new-space))
!(add-atom &east (= (scale $x) (* $x 10)))
!(add-atom &west (= (scale $x) (* $x 11)))
!(add-atom &east (= (stamp) (add-atom &self touched)))
!(add-atom &west (= (stamp) (add-atom &self touched)))
!(add-atom &events (quote (ping (scale 4) (stamp))))

!(count (reify (match &events (ping 40 $other) direct)))
!(in &east
   (transform &events (, (read (ping $x $_)) (let $y (run $x))) (East $y)))
!(in &west
   (transform &events (, (read (ping $x $_)) (let $y (run $x))) (West $y)))

; The guard that disagrees leaves the occurrence available.
!(in &west
   (transform &events (, (take (ping $x $_)) (let 40 (run $x))) unexpected))
!(match &events (ping $x $y) (Still $x $y))
!(in &east
   (transform &events (, (take (ping $x $_)) (let 40 (run $x))) (Accepted $x)))
!(count (reify (match &events (ping $x $y) remaining)))
!(count (reify (amb (match &east touched yes) (match &west touched yes))))
; Positive control for the untouched field.
!(in &east (stamp))
!(count (reify (match &east touched yes)))
