; Measure formation, search and sending in separate processes. The
; receiver reads only the article printed by emit.
!(include "../../examples/relay/observations/itinerary.metta")
!(import! &self system)
!(import! &self str)

!(bind! &question (quote (theorem return (a b : Nat) (p : (Route a b))
    (== (rec.reverse b a (rec.reverse a b p)) p))))

(= (run-stage $stage)
   (let* (($job (auto &m ByConstructors &question))
          ((Page () paused) (take $job 1 1))
          ((Page ((Proved (Definition $T $p))) complete) (take $job 4 2000000)))
     (if (== $stage search) (road:check &m $p $T)
       (let $doc (road:export &m $p $T &journey)
         (if (== (get-metatype $doc) Grounded)
           (if (== $stage emit) (println! (str:trim $doc))
               (lean:check-ndjson (lean:theory sealed) $doc))
           $doc)))))

!(case (system:args)
  (((setup) (car-atom (module:scoped &m)))
   ((search) (run-stage search))
   ((emit) (run-stage emit))
   ((check) (run-stage check))
   ($_ (Usage setup search emit check))))
