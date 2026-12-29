; Compare checking done at a known program type in three spellings.
; The proof development, the saved arguments and a wrong target are
; checked before the timed loop. The counters cover the whole loop.
!(import! &self system)
!(import! &self str)
!(include "../../examples/relay/observations/owned_memory.metta")

(= (ask omitted $goal $saved) (type:check done $goal))
(= (ask recover $goal $saved) (type:check (done $A $G) $goal))
(= (ask replay $goal $saved) (type:check $saved $goal))

(= (many $mode $goal $saved $n)
   (if (== $n 0) Checked
     (case (ask $mode $goal $saved)
       (((Checked $T) (many $mode $goal $saved (- $n 1)))
        ($bad (Stopped $n $bad))))))

(= (measure $mode $goal $saved $n)
   (let* (($start (system:monotonic-ns))
          ($result (many $mode $goal $saved $n))
          ($finish (system:monotonic-ns)))
     (ElapsedNs $mode $n (- $finish $start) $result)))

(= (compare $n)
   (let* (($goal (quote (Prog Unit nil nil)))
          ((Checked $T) (type:check (done $A $G) $goal))
          ($saved (quote (done $A $G)))
          ($bad (quote (Prog Unit nil (cons (owned Unit ()) nil)))))
     (if (and (== (car-atom (ask recover $bad $saved)) Residual)
              (== (car-atom (ask replay $bad $saved)) Rejected))
       (Comparison $saved
          (measure omitted $goal $saved $n)
          (measure recover $goal $saved $n)
          (measure replay $goal $saved $n))
       UnexpectedVerdict)))

!(case (system:args)
   ((() (compare 100))
    (($arg)
     (let $digits (str:concat $arg "")
       (if (and (> (str:char-length $digits) 0) (str:is-all-in digit $digits))
         (let $n (str:string->number $digits)
           (if (> $n 0) (compare $n) ExpectedPositiveCount))
         ExpectedPositiveCount)))
    ($other (Usage count))))
