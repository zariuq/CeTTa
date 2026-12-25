; Fairness reproduction for nested Cantor pairing starvation in (representatives ...):
; Two origins with valid representative at small offsets (k0=0, k1=2):
; nested pairing maps (0, 2) -> images=5 -> i=15 -> probe_rank=120
; (requiring 7,381 diagonal probes from round 0 and missing rounds 0..20).
!(import! &self "../../lib/tcalc_gslt_ind.metta")

(= (r4:f) "tests/tcalc/representatives_fairness.module")
(= (r4:q) (stage (r4:f) "Quiet"))
(= (r4:m) (stage (r4:f) "Mid"))
(= (r4:g) (stage (r4:f) "Goal"))
(= (r4:id) (interpret (sorts) (operators) (judgments)))

(= (r4:sup $s $i)
   (if (== $s (r4:q))
       (if (== $i 0) (some (via (to (r4:g) (r4:id)))) none)
       (if (== $i 2) (some (via (to (r4:g) (r4:id)))) none)))

!(let* (($src (diagram (stages (r4:q) (r4:m)) (arrows)))
        ($tgt (fragment (stages) (arrows) (indices)))
        ($fam (representatives $src r4:sup $tgt))
        ($q (between (at (r4:q) "T" ("A")) (at (r4:m) "T" ("C"))))
        ($r_20 (gslt:search-transform-family $fam $q LNil (rounds 0 20 12000)))
        ($r_120 (gslt:search-transform-family $fam $q LNil (rounds 120 120 12000)))
        ($chk (gslt:check-transform-family $fam $q $r_120 LNil 15000)))
   (println! (REPRO_REPRESENTATIVES_FAIRNESS
     (rounds_0_20 $r_20)
     (rounds_120_120 $r_120)
     (replay $chk))))
