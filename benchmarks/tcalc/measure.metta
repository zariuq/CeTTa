; cetta --no-results --lang petta measure.metta [BINARY ...]
;   [--perf] [--repeat 1] [--timeout SECONDS]
; Each job also checks a refused query. The pool statistics describe the
; table left by the job, while peak_kib includes the rest of the process.
!(import! &self "process_metrics.metta")

(= (pool:amount $prefix $item)
   (let* (($_prefix (bench:require (str:starts-with $item $prefix) (bad-pool-field $item)))
          ($n (str:byte-slice $item (str:byte-length $prefix) (str:byte-length $item)))
          ($_num (bench:require (and (str:is-all-in digit $n) (> (str:byte-length $n) 0))
                                (bad-pool-number $item))))
     (str:string->number $n)))

(= (pool:info $report)
   (let* (($text (str:trim $report))
          ($_last (bench:require (str:ends-with $text ")") (incomplete-pool-report)))
          ($inner (str:byte-slice $text 0 (- (str:byte-length $text) 1)))
          (("(TransformPool" $live $bytes $collections) (str:split-whitespace $inner)))
     (Pool (pool:amount "live=" $live) (pool:amount "bytes=" $bytes)
           (pool:amount "collections=" $collections))))

(= (pool:trial $binary ($name $answer) $k $index $mode)
   (let* (($settings (append
                       (if (== $index "ordinary") () (("CETTA_TCALC_INDEX" $index)))
                       (if (== $mode "default") () (("CETTA_TCALC_SESSION_ROOM" "0")))))
          ($case (str:join "/" ((system:entry-directory) $name)))
          ((Measured $text $report $metrics)
           (bench:invoke $binary ("--no-results" "--lang" "petta" $case)
             (cons-atom ("CETTA_TCALC_POOL_STATS" "1") $settings) "" true))
          ($_ok (bench:require (== $text (str:concat $answer "\n")) (wrong-answer $name $text)))
          ((Pool $live $bytes $count) (pool:info $report))
          ($_collected (bench:require (or (== $mode "default") (> $count 0))
                         (no-forced-collection $name))))
     (bench:report $binary
       ((JsonPair "case" $name) (JsonPair "index" $index) (JsonPair "collection" $mode)
        (JsonPair "repeat" (- $k 1)) (JsonPair "live" $live) (JsonPair "bytes" $bytes)
        (JsonPair "collections" $count)) $metrics)))

(= (pool:work $k $order $row)
   (bench:each ("ordinary" "bucket10")
     (|-> ($index) (bench:each ("default" "forced")
       (|-> ($mode) (bench:each $order
         (|-> ($bin) (pool:trial $bin $row $k $index $mode))))))))

(= (bench:work $bins)
   (bench:trials $bins (bench:option "--repeat" 1)
     (|-> ($k $order)
       (bench:each (("retain.metta" "(Checked 32000 120)")
                    ("apply.metta" "(Checked 300 300)")
                    ("distinct.metta" "(Checked 4096)"))
         (|-> ($row) (pool:work $k $order $row))))))

!(bench:run ())
