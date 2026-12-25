; Fairness control for late higher-order judgment witness supply in stage search:
; valid witness (lam ("Wrap" ("Wrap" ("Wrap" ^0)))) appears only at rank 4
; (Cantor diagonal 14 for (visit=0, rank=4)); rounds 0..13 return (not-yet 14),
; while rounds 0..14 find and replay the witness cleanly.
!(import! &self "../../lib/tcalc_gslt_stage_search.metta")

(= (r5:f) "tests/tcalc/late_judgment_supply_fairness.module")
(= (r5:s) (stage (r5:f) "DeepFn"))
(= (r5:visit $i) (if (== $i 0) (some (visit (r5:s) (via))) none))
(= (r5:late-fn $s $q $rank)
   (if (== $rank 4) (lam ("Wrap" ("Wrap" ("Wrap" ^0)))) (lam ("A"))))
(= (r5:always-wrong $s $q $rank) (lam ("A")))

!(let* (($pt (at (r5:s) (ready)))
        ($r_wrong (gslt:derive-transform-stages r5:visit $pt r5:always-wrong LNil (rounds 0 14 800)))
        ($r_early (gslt:derive-transform-stages r5:visit $pt r5:late-fn LNil (rounds 0 13 800)))
        ($r_hit (gslt:derive-transform-stages r5:visit $pt r5:late-fn LNil (rounds 0 14 800)))
        ($chk (gslt:check-transform-derivation r5:visit $pt $r_hit LNil 15000)))
   (println! (REPRO_LATE_SUPPLY_FAIRNESS
     (always_wrong $r_wrong)
     (early_0_13 $r_early)
     (hit_0_14 $r_hit)
     (replay $chk))))
