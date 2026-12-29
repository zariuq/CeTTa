; cetta --no-results --lang petta measure_partners.metta [BINARY ...]
;   [--queries READS_PER_PUBLICATION] [--size 200] [--group 12] [--workers 1 2 4 8] [--repeat 3] [--perf] [--timeout SECONDS]
;   or [--size 200] --diagonal N [--perf] [--repeat 3] [--timeout SECONDS]
; The oracle below constructs the entire run directly from its ordinal.
; A canonical run prints quadratically many bytes in the number of jobs.
!(import! &self "process_metrics.metta")

(= (jobs:power $n) (if (== $n 0) 1 (* 2 (jobs:power (- $n 1)))))
(= (jobs:column $n $head $layout)
   (let $width (str:byte-length (repr $n))
     (bench:text 0 $n (|-> ($i) (format-args $layout ($head (bench:digits $i $width)))))))

(= (jobs:shape $kind $n)
   (case $kind
     (("maximal" (Job "maximal" "" 2 (+ 1 (jobs:power $n)) "false"))
      ("every" (Job "every" "" 2 2 "false"))
      ("independent" (Job "one" "" (+ $n 1) (+ $n 1) "false"))
      ("chain" (Job "one" "(rule ack (take (pong $x)) (make (done $x)))\n"
                     (+ (* $n 2) 1) (+ (* $n 2) 1) "false"))
      ("cycle" (Job "one" "(rule rearm (take (pong $x)) (make (wait $x)) (make (ping $x)))\n"
                     2 3 "true")))))

(= (jobs:source $step $budget $extra $n)
   (str:join ""
     ((format-args "(step {})\n(store multiset)\n(observe run)\n(budget {})\n" ($step $budget))
      "(rule serve (take (wait $x)) (take (ping $x)) (make (pong $x)))\n"
      $extra (jobs:column $n "ping" "({} k{})\n") (jobs:column $n "wait" "({} k{})\n"))))

; All four columns have equal-width keys. The first transition removes the
; last ping. An acknowledgement sorts before any new pong. In a cycle it
; restores the entry state, which must be counted but never printed twice.
(= (jobs:state (Columns $ping $wait $pong $done $width $end) $sent $ack)
   (let* (($p (- $end (* $sent $width))) ($q (- $end (* $ack $width))))
     (str:join "" ("(state" (str:byte-slice $done $q $end) (str:byte-slice $ping 0 $p)
                   (str:byte-slice $pong $p $q) (str:byte-slice $wait 0 $p) ")\n"))))

(= (jobs:at $columns $kind $n $i)
   (case $kind
     (("chain" (let $count (/ (- $i (% $i 2)) 2)
                 (jobs:state $columns (+ $count (% $i 2)) $count)))
      ("maximal" (jobs:state $columns (* $n $i) 0))
      ("every" (jobs:state $columns (* $n $i) 0))
      ($_ (jobs:state $columns $i 0)))))

(= (jobs:expected $kind $n (Job $step $_extra $states $budget $cycle))
   (let* (($format " ({} k{})")
          ($ping (jobs:column $n "ping" $format)) ($end (str:byte-length $ping))
          ($cols (Columns $ping (jobs:column $n "wait" $format) (jobs:column $n "pong" $format)
                          (jobs:column $n "done" $format) (/ $end $n) $end)))
     (str:join ""
       ((format-args "(interpretation (version tcalc@0.1) (step {}) (ask after-tells) (store multiset){} (matches symmetric) (solver mgu-first-order) (observe run) (schedule canonical) (budget {}) (backend c))\n" ($step (if (== $step "every") " (region all)" "") $budget))
        (bench:text 0 $states (|-> ($i) (jobs:at $cols $kind $n $i)))
        (format-args "(explored (states {}) (work {}) (finished true) (cycle {}))\n"
                     ($states $budget $cycle))))))

(= (jobs:trial $binary (TestRun $kind $expected $fields) $k $workers)
   (let* (((CheckedOutput $out $data)
           (bench:measure $binary ("--lang" "tcalc" "-j" (repr $workers) (bench:path "input"))))
          ($_same (bench:require (== $out $expected) (wrong-state-sequence $kind $k $workers))))
     (bench:report $binary
       (append $fields ((JsonPair "workers" $workers) (JsonPair "trial" $k))) $data)))

(= (jobs:measure $binaries $kind)
   (let* (($n (if (== $kind "maximal") (bench:option "--group" 12) (bench:option "--size" 200)))
          ($job (jobs:shape $kind $n))
          ((Job $step $extra $count $cost $_cycle) $job)
          ($src (jobs:source $step $cost $extra $n))
          ($_write (bench:write (bench:path "input") $src))
          ($expected (jobs:expected $kind $n $job))
          ($fields ((JsonPair "case" $kind) (JsonPair "size" $n)
                    (JsonPair "states" $count) (JsonPair "work" $cost)
                    (JsonPair "input" (str:sha256 $src))
                    (JsonPair "output" (str:sha256 $expected))
                    (JsonPair "bytes" (str:byte-length $expected)))))
     (jobs:run $binaries (TestRun $kind $expected $fields))))

(= (jobs:run $binaries $test)
   (let $counts (bench:option "--workers" (1))
     (bench:trials $binaries (bench:option "--repeat" 3)
       (|-> ($k $bins)
         (bench:each (if (== (% $k 2) 1) $counts (reverse $counts))
           (|-> ($j) (bench:each $bins
             (|-> ($binary) (jobs:trial $binary $test $k $j)))))))))

(= (jobs:all $bins)
   (let $_within (bench:require (<= (bench:option "--group" 12) 62) (group-budget-too-large))
     (bench:each ("independent" "chain" "cycle" "every" "maximal")
       (|-> ($kind) (jobs:measure $bins $kind)))))

; A single ticket makes all successful reads alternatives. Each diagonal
; entry gives a different output bag. Compare the two stores with these
; bags in order, independently of how many extra candidates each offers.
(= (jobs:row $width $hits $i)
   (let $name (bench:digits $i $width)
     (format-args " (pair k{} {}{})" ($name (if (< $i $hits) "k" "z") $name))))

(= (jobs:diagonal-trial $binary $fields $expected $k $store)
   (let* (($opts (if (== $store "space") ("--space-engine" "native") ()))
          ($args (append ("--lang" "tcalc") (append $opts ((bench:path "input")))))
          ((CheckedOutput $out $data) (bench:measure $binary $args))
          ($_same (bench:require (== $out $expected) (unexpected-diagonal $k $store))))
     (bench:report $binary
       (append $fields ((JsonPair "store" $store) (JsonPair "trial" $k))) $data)))

(= (jobs:diagonal $bins $hits)
   (let* (($n (bench:option "--size" 200))
          ($_bound (bench:require (<= $hits $n) (too-many-diagonal-entries)))
          ($_shape (bench:require
                     (== ((bench:option "--workers" (1)) (bench:option "--group" none)) ((1) none))
                     (diagonal-requires-one-worker-and-no-group)))
          ($width (str:byte-length (repr $n)))
          ($rows (bench:text 0 $n (|-> ($i) (jobs:row $width $hits $i))))
          ($cost (+ 1 $hits))
          ($src (str:join ""
            ((format-args "(step one)\n(store multiset)\n(observe outcomes)\n(budget {})\n" ($cost))
             "(rule choose (take (go)) (read (pair $x $x)) (make (good $x)))\n(go)" $rows "\n")))
          ($_write (bench:write (bench:path "input") $src))
          ($expected (str:join ""
            ((format-args "(interpretation (version tcalc@0.1) (step one) (ask after-tells) (store multiset) (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget {}) (backend c))\n" ($cost))
             (bench:text 0 $hits (|-> ($i)
               (format-args "(outcome (good k{}){})\n" ((bench:digits $i $width) $rows))))
             (format-args "(explored (states {}) (work {}) (finished true) (cycle false))\n" ($cost $cost)))))
          ($fields ((JsonPair "case" "diagonal") (JsonPair "size" $n)
                    (JsonPair "diagonal" $hits) (JsonPair "states" $cost) (JsonPair "work" $cost)
                    (JsonPair "input" (str:sha256 $src)) (JsonPair "output" (str:sha256 $expected))
                    (JsonPair "bytes" (str:byte-length $expected)))))
     (bench:trials $bins (bench:option "--repeat" 3)
       (|-> ($k $order)
         (bench:each (if (== (% $k 2) 1) ("space" "tcalc") ("tcalc" "space"))
           (|-> ($store) (bench:each $order
             (|-> ($binary) (jobs:diagonal-trial $binary $fields $expected $k $store)))))))))

; A publication changes the only item. The adjacent repeated reads
; agree, and a read of the value just consumed must now be refused.
(= (jobs:wave $ordinal $queries $replies)
   (let* (($value (+ $ordinal 1))
          ($publish (if $replies
             (format-args "(published (item {}))\n(answer set (arguments (item {})) (evidence 1))\n(evidence 1 turn (parents))\n(fired set published)\n" ($value $value))
             (format-args "(fire set {})\n" ($value))))
          ($yes (if $replies "(answer current arguments (evidence 1))\n(evidence 1 now (parents))\n(queried current answered)\n"
                               (format-args "(query current {})\n" ($value))))
          ($no (if $replies "(queried current refused)\n" (format-args "(query current {})\n" ($ordinal)))))
     (str:concat $publish
       (bench:text 0 $queries (|-> ($i) (if (== (% $i 3) 2) $no $yes))))))

(= (jobs:queries $bins $queries)
   (let* (($_no (bench:require (== ((bench:option "--group" none) (bench:option "--diagonal" none)) (none none))
                               (incompatible-query-options)))
          ($rounds (bench:option "--size" 4))
          ($src (str:join ""
            ("(step one)\n(budget 100000)\n(item 0)\n(mode current (in $x))\n"
             "(infer now (read (item $x)) --- (current $x))\n"
             "(admit turn (read (set $x)) (take (item $old)) --- (item $x))\n"
             (bench:text 0 $rounds (|-> ($i) (jobs:wave $i $queries false))))))
          ($_write (bench:write (bench:path "input") $src))
          ($expected (bench:text 0 $rounds (|-> ($i) (jobs:wave $i $queries true))))
          ($fields ((JsonPair "case" "queries") (JsonPair "publications" $rounds)
                    (JsonPair "queries" (* $rounds $queries))
                    (JsonPair "input" (str:sha256 $src)) (JsonPair "output" (str:sha256 $expected))
                    (JsonPair "bytes" (str:byte-length $expected)))))
     (jobs:run $bins (TestRun "queries" $expected $fields))))

(= (bench:work $bins)
   (let* (($hits (bench:option "--diagonal" 0)) ($queries (bench:option "--queries" 0)))
     (if (> $queries 0) (jobs:queries $bins $queries)
         (if (> $hits 0) (jobs:diagonal $bins $hits) (jobs:all $bins)))))

!(bench:run ("--size" "--group" "--workers" "--diagonal" "--queries"))
