; Run from the repository root with CeTTa's PeTTa evaluator.
; Two requests share both bound names. Each has its own occurrence.
; A has a red ticket. B admits green and equates requests with jobs.
; C splits one call. D identifies two images of an unused constructor.
!(import! &self "../lib/tcalc_gslt_ind.metta")
(= (tv:visit $name)
   (stage "examples/TwoVisits.module" $name
      (relations (relation-step "mark" (sorts "Nat" ("Ticket" ("Zero")))
                  (from "Nat" 0) (to ("Ticket" ("Zero")) 1)))))
(= (tv:a) (tv:visit "A"))
(= (tv:b) (tv:visit "B"))
(= (tv:c) (tv:visit "C"))
(= (tv:d) (tv:visit "D"))
(= (tv:one $s) (diagram (stages $s) (arrows) (cone $s (routes (word)))))
(= (tv:id) (interpret (sorts) (operators) (judgments)))
(= (tv:merge) (interpret (sorts) (operators ("Other" "\"Spare\"()")) (judgments)))
(= (tv:edge $s $t $interp) (along (tv:one $s) (legs (via (to $t $interp))) (tv:one $t)))
(= (tv:open-job $op) ("Under" (x. ("Under" (y. ("Pair" ($op x y) ($op x y)))))))
(= (tv:begin $s) (at $s "Term" (tv:open-job "Request")))
(= (tv:end $s) (at $s "Term" (tv:open-job "Done")))
(= (tv:whole $s) (together (between (tv:begin $s) (tv:end $s))
    (judgment-at (at $s (finish ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed")))))))
(= (tv:solve $map $q) (gslt:search-transform-family (fixed $map) $q LNil (rounds 0 0 150000)))
; The source, both endpoints, and the hypothesis telescope are
; reconstructed from Call. The author supplies the chosen path.
(= (tv:split $ops $index)
   (let* (($x ((Free "Term") "x"))
          ($y ((Free "Term") "y"))
          ($job ("Job" $x $y))
          ($wait ("Waiting" $x $y))
          ($done ("Done" $x $y)))
     (interpret (sorts) $ops (judgments)
       (rewrites ("Call" (by ~>* (witness
          (prove "Term" $job ~> $wait
            (witness (rewrite "Admit" (at) $wait (premises (hypothesis $index)))))
          (prove "Term" $wait ~> $done (witness (rewrite "Release" (at) $done))))))))))
(= (tv:square $final)
   (diagram (stages (tv:a) (tv:b) (tv:c) (tv:d))
     (arrows (arrow (tv:a) (to (tv:b) (tv:id)))
             (arrow (tv:b) (to (tv:c) (tv:split (operators) 1)))
             (arrow (tv:b) (to (tv:c) (tv:split (operators ("Other" "\"Spare\"()")) 1)))
             (arrow (tv:c) (to (tv:d) $final)))
     (cone (tv:d) (routes (word 0 1 3) (word 1 3) (word 3) (word)))))

; Search and check the same two claims, at the same receiving stage.
(= (tv:check $map $q)
   (let $r (tv:solve $map $q)
     (case $r
       (((found $_ $_ $_ $_) (gslt:check-transform-family (fixed $map) $q $r LNil 150000))
        ($other $other)))))
!(tv:check (tv:one (tv:a)) (tv:whole (tv:a)))
!(tv:check (tv:square (tv:merge)) (tv:whole (tv:a)))
