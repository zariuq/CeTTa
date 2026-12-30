; Open-tail disequality inside rewrite rules over a bare, flattened, unital HashBag.
; Neither permutation nor unit absorption across an open rest tail may satisfy /= ,
; while genuinely apart elements with the same open rest succeed.
!(import! &self "../../lib/tcalc_gslt_modal.metta")
!(import! &self (library lang))
!(lang:use apr "tests/tcalc/apart_open_rest_rewrite.module" "T")

(= (verdict $rows)
   (case $rows
     ((((proof $v $_)) $v)
      (($_w (proof $v $_)) $v)
      ($other $other))))

!(let* (((Compiled $_r $_f $prog) (gslt:compile-inferences "tests/tcalc/apart_open_rest_rewrite.module" "T" LNil))
        ($gs (lang:parse apr "go-swap {a, b}"))
        ($gu (lang:parse apr "go-unit {a, b}"))
        ($gd (lang:parse apr "go-diff {a, b}"))
        ($bad (lang:parse apr "bad"))
        ($ok (lang:parse apr "ok"))
        ($s (verdict (gslt:run-stage-goal $prog (prove "Item" $gs ~> $bad) "budget=50000")))
        ($u (verdict (gslt:run-stage-goal $prog (prove "Item" $gu ~> $bad) "budget=50000")))
        ($d (verdict (gslt:run-stage-goal $prog (prove "Item" $gd ~> $ok) "budget=50000"))))
   (apart-open-rest (swap $s) (unit $u) (diff $d)))
