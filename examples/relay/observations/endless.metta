; Endless values. A run is a finite log, or a log that never ends, written
; as a loop: (then START (forever CYCLE)). The laws make every way of
; writing the same endless run equal. Two sorts live in one world; SEE
; answers Skip for combinations that are not runs at all.
!(import-as! &self observed-types obs)
!(import! &self observed-types (example lawful? respects? subtype? typed?))

!(include "run_world.metta")
!(lawful? (runs))
; => (Always 11)

; If every request is served and requests never stop, answers never stop.
!(subtype? (runs) (And Unending (And Served Busy)) Answering)
; => (Always 11)
; Without the requests that is false, and the exception is an endless run.
!(subtype? (runs) (And Unending Served) Answering)
; => (Except (forever idle))
!(subtype? (runs) Answering Served)
; => (Always 11)
!(example (runs) (And Busy (And Answering (Not Served))))
; => (NoExample 11)
!(example (runs) (And Unending (And (Not Served) (Not Busy))))
; => (Example (then req (forever idle)))

; A worker that answers each request at once serves every run, endless or
; not. A worker that answers only at the end of a finite log does not.
(= (prompt req) (then req ans))
(= (prompt ans) ans)
(= (prompt idle) idle)
(= (prompt (then $x $y)) (then (prompt $x) (prompt $y)))
(= (prompt (forever $x)) (forever (prompt $x)))
!(typed? (runs) prompt Any Served)
; => (Always 11)
!(respects? (runs) prompt)
; => (Always 11)
(= (late req) req)
(= (late ans) idle)
(= (late idle) idle)
(= (late (then $x $y)) (then (late $x) (late $y)))
(= (late (forever $x)) (forever (then (late $x) ans)))
!(typed? (runs) late Any Served)
; => (Except req gives req)
!(typed? (runs) late Unending Served)
; => (Always 11)

; Play the first N events of a run, endless ones included.
(= (events $n $run)
   (if (== $n 0) ()
     (case $run
       (((then $x $y)
          (let $first (events $n $x)
            (obs:append $first (events (- $n (size-atom $first)) $y))))
        ((forever $x)
          (let $first (events $n $x)
            (obs:append $first (events (- $n (size-atom $first)) (forever $x)))))
        ($event ($event))))))
!(events 5 (forever idle))
; => (idle idle idle idle idle)
!(events 7 (prompt (then idle (forever (then req idle)))))
; => (idle req ans idle req ans idle)
