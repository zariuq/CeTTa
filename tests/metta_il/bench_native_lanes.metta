; Pure-MeTTa Slice 2A Benchmark Suite (ZERO Python!)
; Runs all 4 admitted native CeTTa lanes (native-R3 IterPoll, native-R2 Table,
; native-R2 bounded_plans, native-R0 BinArithText big add+mul) with ZERO tcalc loaded.
; Measure directly with:
;   ulimit -v 25165824 && perf stat -e instructions:u -- \
;     ./runtime/cetta-w10integrated --no-results --lang petta --profile extended \
;     tests/metta_il/bench_native_lanes.metta

!(import! &self "../../lib/metta_il.metta")

(= (enc-digits $n)
   (if (== $n 0) ("Zero")
       (let* (($r (% $n 2))
              ($q (trunc-math (/ (- $n $r) 2))))
         (if (== $r 0) ("Even" (enc-digits $q)) ("Odd" (enc-digits $q))))))

(= (enc-z $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (enc-digits $n)) ("zNeg" (enc-digits (- 0 $n))))))

(= (bench-r3 $n $p)
   (if (<= $n 0) done
       (let* (($_1 (mil:step $p root ((Poll) (Fresh (Yes)) (Phase (Focus)) (Notice))))
              ($_2 (mil:step $p root ((Poll) (Task) (Fresh (Yes)) (Phase (Focus)) (Notice)))))
         (bench-r3 (- $n 1) $p))))

(= (bench-r2-table $n $p)
   (if (<= $n 0) done
       (let* (($_1 (mil:infer $p 5000 kindOf (("A"))))
              ($_2 (mil:infer $p 5000 kindOf (("C")))))
         (bench-r2-table (- $n 1) $p))))

(= (bench-r2-bp $n $p)
   (if (<= $n 0) done
       (let $_ (mil:infer $p 5000 plans ())
         (bench-r2-bp (- $n 1) $p))))

(= (bench-r0-arith $n $p $in1 $in2)
   (if (<= $n 0) done
       (let* (($_1 (mil:infer $p 50000 zAdd $in1))
              ($_2 (mil:infer $p 50000 zMul $in2)))
         (bench-r0-arith (- $n 1) $p $in1 $in2))))

!(let* (($pi (mil:load-module "examples/IterPoll.module" "IterPoll" LNil))
        ($pt (mil:load-module "tests/tcalc/absent_judgments.module" "Table" LNil))
        ($pb (mil:load-module "tests/metta_il/fixtures/bounded_plans.module" "Plans" LNil))
        ($pa (mil:load-module "langdef/definitions/ho/BinArithText.module" "ArithText" LNil))
        ($in1 ((enc-z 123456) (enc-z 654321)))
        ($in2 ((enc-z 4095) (enc-z 4097)))
        ($_1 (bench-r3 500 $pi))
        ($_2 (bench-r2-table 500 $pt))
        ($_3 (bench-r2-bp 500 $pb))
        ($_4 (bench-r0-arith 100 $pa $in1 $in2))
        ($loaded (collapse (get-atoms &mil-tcalc-loaded))))
   (println! (BENCH_NATIVE_ALL_4_DONE (tcalc-loaded $loaded))))
