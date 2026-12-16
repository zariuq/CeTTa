; PeTTa companion to the independent agenda_strategy_swap.metta example.
; Load the agenda example as the first input file. It supplies the three
; reference runs, resolution producer and separate certificate checker.
!(import! &self work)
!(bind! &trial (new-space))
!(ag:setup &trial oldest-first)

; Pause after the prefix that the original mixed strategy used.
(= (prove-prefix)
   (ag:run &trial (ag:half (ag:fired-count &a))))
(= (keep-strategy budget-spent) (ag:run &trial 100))
(= (change-strategy budget-spent)
   (let $_ (ag:use &trial smallest-first) (ag:run &trial 100)))

!(let* (($h (work:then (prove-prefix) keep-strategy))
        ((taken () paused) (work-take $h 1))
        ($view (work:view $h)))
   (match $view (Work:Pending $ticket $n $parent Work:Replace)
     (let* (($before (ag:counts &trial))
            (() (work:replace $h $ticket change-strategy))
            ((taken (saturated) complete) (work-take $h 2)))
       (ProofRun $before (ag:counts &trial) (ag:repeats &trial)
          (ag:refutation-at &trial)
          (== (ag:order &trial) (ag:order &ab))
          (== (ag:checks &trial) (ag:checks &ab))))))
