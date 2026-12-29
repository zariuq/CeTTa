; Pure-MeTTa Baseline Benchmark Suite: tcalc_gslt_transform (ZERO Python!)
; Exact workload counterpart to tests/metta_il/bench_native_lanes.metta.
; Measure directly with:
;   ulimit -v 25165824 && perf stat -e instructions:u -- \
;     ./runtime/cetta-w10integrated --no-results --lang petta --profile extended \
;     tests/metta_il/bench_tcalc_baseline.metta

!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (enc-digits $n)
   (if (== $n 0) ("Zero")
       (let* (($r (% $n 2))
              ($q (trunc-math (/ (- $n $r) 2))))
         (if (== $r 0) ("Even" (enc-digits $q)) ("Odd" (enc-digits $q))))))

(= (enc-z $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (enc-digits $n)) ("zNeg" (enc-digits (- 0 $n))))))

(= (bench-tcalc-iter $n $txt)
   (if (<= $n 0) done
       (let* (($_1 (tcalc:outcomes-with $txt "budget=200" ((Poll) (Fresh (Yes)) (Phase (Focus)) (Notice))))
              ($_2 (tcalc:outcomes-with $txt "budget=200" ((Poll) (Task) (Fresh (Yes)) (Phase (Focus)) (Notice)))))
         (bench-tcalc-iter (- $n 1) $txt))))

(= (bench-tcalc-table $n $txt)
   (if (<= $n 0) done
       (let* (($_1 (tcalc:outcomes-with $txt "budget=5000" ((goal (kindOf ("A") $k) (@ (answer $k))))))
              ($_2 (tcalc:outcomes-with $txt "budget=5000" ((goal (kindOf ("C") $k) (@ (answer $k)))))))
         (bench-tcalc-table (- $n 1) $txt))))

(= (bench-tcalc-bp $n $txt)
   (if (<= $n 0) done
       (let $_ (tcalc:outcomes-with $txt "budget=5000" ((goal (plans $p) (@ (answer $p)))))
         (bench-tcalc-bp (- $n 1) $txt))))

(= (bench-tcalc-arith $n $txt $a1 $b1 $a2 $b2)
   (if (<= $n 0) done
       (let* (($_1 (tcalc:outcomes-with $txt "budget=50000" ((goal (zAdd $a1 $b1 $r) (@ (answer $r))))))
              ($_2 (tcalc:outcomes-with $txt "budget=50000" ((goal (zMul $a2 $b2 $r) (@ (answer $r)))))))
         (bench-tcalc-arith (- $n 1) $txt $a1 $b1 $a2 $b2))))

!(let* (((Compiled $_r1 $_f1 $ti) (gslt:compile-transform "examples/IterPoll.module" "IterPoll" LNil))
        ((Compiled $_r2 $_f2 $tt) (gslt:compile-transform "tests/tcalc/absent_judgments.module" "Table" LNil))
        ((Compiled $_r3 $_f3 $tb) (gslt:compile-transform "tests/metta_il/fixtures/bounded_plans.module" "Plans" LNil))
        ((Compiled $_r4 $_f4 $ta) (gslt:compile-transform "langdef/definitions/ho/BinArithText.module" "ArithText" LNil))
        ($a1 (enc-z 123456)) ($b1 (enc-z 654321))
        ($a2 (enc-z 4095)) ($b2 (enc-z 4097))
        ($_1 (bench-tcalc-iter 500 $ti))
        ($_2 (bench-tcalc-table 500 $tt))
        ($_3 (bench-tcalc-bp 500 $tb))
        ($_4 (bench-tcalc-arith 100 $ta $a1 $b1 $a2 $b2)))
   (println! BENCH_TCALC_ALL_4_DONE))
