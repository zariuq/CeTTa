; Run with --relay-text measure examples/relay/observations/Measure.ndjson.
; A list with n cells has n+1 cuts. A proof could turn n+1 scores
; into one. Keep the remaining threshold across demands for this law.
!(include "square_law.metta")
!(import-as! &self mathematics math)

(= (request-proof $job $n $prices $fuel)
   (let* (($estimate (math:break-even (+ 1 $n) $prices))
          ($page (case $estimate
                   (((Inspect $_direct $_best $_scan) (take $job 1 $fuel))
                    ($_ none)))))
     (Offer $estimate $page)))

!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &pass))
!(bind! &job (square:search))
!(bind! &declined (request-proof &job 3 (Prices 40 1 10 1 1) 20000000))
!(let (Offer $estimate $_) &declined (Search $estimate (work:view &job)))
!(bind! &plain (let (Offer $_ $page) &declined
                  (live:prepare &measure &goal $page &pass &ticket)))
!(live:ask &plain (Query Results 3))
; Each request could save 22. Two would cover the setup price of 40.
!(bind! &early (let (Offer (Defer $_d $_b $next) none) &declined
                  (request-proof &job 3 $next 1)))
!(let (Offer $estimate $page) &early (Search $estimate $page (work:view &job)))
!(let (Offer $_ $page) &early
   (live:ask (live:prepare &measure &goal $page &pass &ticket) (Query Results 3)))
; Resume the very same attempt. An exhausted budget proves nothing.
!(bind! &ready (live:prepare &measure &goal (take &job 1 20000000) &pass &ticket))
!(bind! &closed (work:cancel &job))
!(live:ask &ready (Query Work 3))
!(live:ask &ready (Query Results 3))
!(add-atom &self (= (irrelevant $x) $x))
!(live:ask &ready (Query Results 3))
!(remove-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r))))
!(add-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (plus (times $l $r) (times $l $r)))) (times $r $r))))
!(live:ask &ready (Query Results 3))
!(world:revoke &hall &pass)
!(live:ask &ready (Query Results 3))
