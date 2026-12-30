; Inspect the failed arm before repair, at the cut and afterwards.
!(include "shared_frontier.metta")
!(import! &self history)
!(bind! &before (history:graph &record))
!(bind! &during (history:graph (open:cut &right &record)))
!(bind! &after (history:graph &repaired))
!(let $events &before $events)
!(history:past &before 3)
!(history:past &before 6)
!(history:replay (reading) (history:path &before 6))
!(history:path &during 5)
!(history:replay (reading) (history:path &after 6))

; Retain the old verdict while claiming the new answer to question one.
; Inspecting a path grants no right to repeat the original observation.
!(bind! &altered
   (map-atom &before $row
     (case $row
       (((Event 5 $parents $old) (Event 5 $parents (Saw (succ zero) (succ zero))))
        ($keep $keep)))))
!(history:replay (reading) (history:path &altered 6))
