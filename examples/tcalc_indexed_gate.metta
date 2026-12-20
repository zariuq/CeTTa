; Run from the repository root with ./cetta examples/tcalc_indexed_gate.metta
; The provider for the pair (n, tag) asks for a real rewrite n -> tag.
; The first language can ask. The second adds the operation that answers.
!(import! &self "../lib/tcalc_gslt_ind.metta")
(= (gate:stage $theory $relation)
   (stage "examples/IndexedGate.module" $theory
     (relations (relation-step $relation (sorts "Nat" ("TagValue" ("Zero")))
                  (from "Nat" 0) (to ("TagValue" ("Zero")) 1)))))
(= (gate:a) (gate:stage "Source" "mark"))
(= (gate:b) (gate:stage "Target" "view"))
(= (gate:arrow $i)
   (if (== $i 0)
     (some (arrow (gate:a) (to (gate:b)
     (interpret (sorts) (operators) (judgments ("mark" "view" (ports "port0" "port1")))))))
     none))

; Both observations must hold at the same stage. The bound argument
; of Under remains in the first field while the second one changes.
(= (gate:question)
   (together
     (between (at (gate:a) "Test" ("Under" (x. ("Pair" x ("Job")))))
              (at (gate:b) "Test" ("Under" (y. ("Pair" y ("Done"))))))
     (judgment-at (at (gate:a) (finish ("Job"))))))
(= (gate:search $begin $end)
   (gslt:search-transform-family (generated gate:arrow) (gate:question)
                                 LNil (rounds $begin $end 18000)))
!(gate:search 0 0)
!(let $receipt (gate:search 1 1)
   (gslt:check-transform-family (generated gate:arrow) (gate:question) $receipt LNil 24000))
