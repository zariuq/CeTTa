; A theory writes a binary operation of another one as a bag. One of its rules runs, and a proved step of the
; first theory is taken along. In profile extended collect is an operation of MeTTa; the answers are the same.
!(import! &self "../../lib/tcalc_gslt_transport.metta")
!(import! &self "../../lib/tcalc.metta")

(= (page) "tests/tcalc/collection_replacement.module")
(= (result $theory $state)
   (let* (((Compiled $rules $frames $text) (gslt:compile-inferences (page) $theory LNil))
          ($written (repr $state)) ($together (format-args "({}{})" ($text $written))) ($program (parse $together)))
     (case (tcalc:outcomes $program "") ((($reading (outcome $term) $explored) $term) ($other $other)))))
!(println! (result "PackedEntry" ("Pool" ("Request" ("Marker")) ("Marker") ("Marker"))))

(= (taken-along $left $right)
   (let $route (gslt:compile-inference-route (page) "Binary" "Packed" LNil)
     (case (gslt:transport-transform-proof $route
              (prove "Proc" $left ~> $right (witness (rewrite "Advance" (at 0) $right))) "")
       (((Transported (prove $sort $from ~> $to $witness)) ($from ~> $to)) ($other $other)))))
!(println! (taken-along ("P" ("Request" ("Marker")) ("Empty")) ("P" ("Reply" ("Marker")) ("Empty"))))
