; Run with --relay-text channels examples/oslf/channels.tcalc
; East, west and south can proceed independently. Two sends compete
; for the single receiver on north. The south reply still binds its
; second argument after the first one has been supplied.
!(bind! &program (document:text &channels))
!(bind! &serial (transform:outcomes &program "oslf=reference"))
!(bind! &one (transform:planned-outcomes &program "" 1))
!(bind! &three (transform:planned-outcomes &program "" 3))

(= (observations $run)
   (filter-atom $run $row (== (car-atom $row) outcome)))
(= (counts $run)
   (let ((explored (states $states) (work $work) (finished $done) (cycle $cycle)))
         (filter-atom $run $row (== (car-atom $row) explored))
     (Exploration (States $states) (Work $work) (Finished $done) (Cycle $cycle))))

!(Reference (counts &serial))
!(OneWorker (counts &one) (Same (== (observations &serial) (observations &one))))
!(ThreeWorkers (counts &three) (Same (== (observations &serial) (observations &three))))
!(observations &three)
