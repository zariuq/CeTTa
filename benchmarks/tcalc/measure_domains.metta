; cetta --no-results --lang petta benchmarks/tcalc/measure_domains.metta
;   [BINARY ...] [--size GROUPS] [--items PER-GROUP] [--workers 1 2 4 8] [--perf]
;   [--queries SCANS] switches to the single-worker Space scan over GROUPS
;   distinct keys, each with PER-GROUP copies.
; Keep a common read among interleaved jobs. Each native abstraction
; must retain its binder and the substituted payload from the same group.
!(import! &self "process_metrics.metta")

(= (domains:source $n $k $width)
   (str:join ""
     ("(step one)(space multiset)(observe outcomes)(budget 100000000)\n"
      "(transform deliver (read (allowed)) (take (queued $route $payload (x. (@apply $k x)))) (make (returned $route (@apply $k $payload))))\n"
      (bench:text 0 $k
        (|-> ($i)
          (str:concat
            (if (== $i (% $n $k)) "(allowed)\n" "")
            (bench:text 0 $n (|-> ($g)
              (format-args "(queued g{} p{} (value. (seal. (pair value seal))))\n"
                ((bench:digits $g $width) (bench:digits $i $width)))))))))))

(= (domains:outcome $n $k $width)
   (str:join ""
     ("(outcome (allowed)"
      (bench:text 0 $n (|-> ($g)
        (bench:text 0 $k (|-> ($i)
          (format-args " (returned g{} (seal. (pair p{} seal)))"
            ((bench:digits $g $width) (bench:digits $i $width)))))))
      ")")))

(= (domains:team $threads $n $detail)
   (if (== $threads 1)
       (let $_checked (bench:require (== $detail "oslf: checked terminating prefix for final outcomes (1 of 1 rules)\n")
                                     (unexpected-serial-run $detail))
         1)
       (let* (($prefix (format-args "oslf: checked terminating prefix for final outcomes ({} independent groups, team " ($n)))
              ($_prefix (bench:require (and (str:starts-with $detail $prefix) (str:ends-with $detail ")\n"))
                              (expected-physical-groups $detail)))
              ($word (str:byte-slice $detail (str:byte-length $prefix) (- (str:byte-length $detail) 2)))
              ($_valid (bench:require (bench:positive $word) (bad-team-size $word)))
              ($team (str:string->number $word))
              ($_size (bench:require (and (<= 2 $team) (and (<= $team $n) (<= $team $threads)))
                            (bad-team-size $team))))
         $team)))

(= (domains:one $bin (Test $n $k $hash $expected) $image $threads $trial)
   (let* (((Measured $text $detail $cost)
           (bench:invoke $bin ("--oslf" "--run" (bench:path "job.tcalc") (bench:path "order.json")
                               (str:concat "threads=" (repr $threads))) () "" true))
          ($team (domains:team $threads $n $detail))
          (($header $got $last "") (str:split "\n" $text))
          ($_same (bench:require (and (str:starts-with $header "(interpretation ") (== $got $expected))
                         (wrong-outcome $n $k)))
          ((explored (states $count) (work $w) (finished true) (cycle false)) (sread $last))
          ($_work (bench:require
                   (and (== $count (+ 1 (* $n $k))) (and (> $w 0) (<= $w 100000000)))
                   (bad-summary $last))))
     (bench:report $bin
       ((JsonPair "action" "run") (JsonPair "groups" $n) (JsonPair "items" $k)
        (JsonPair "workers" $threads) (JsonPair "team" $team) (JsonPair "trial" $trial)
        (JsonPair "input" $hash) (JsonPair "evidence" $image) (JsonPair "work" $w)
        (JsonPair "states" $count) (JsonPair "outcome" (str:sha256 $got))) $cost)))

(= (domains:trial $bin $task $workers $trial)
   (let* (((Test $n $k $hash $_expected) $task)
          ((CheckedOutput $order $cost) (bench:measure $bin ("--oslf" "--ntt" (bench:path "job.tcalc"))))
          ($_written (bench:write (bench:path "order.json") $order))
          ($image (str:sha256 $order))
          (done (bench:each $workers (|-> ($threads) (domains:one $bin $task $image $threads $trial)))))
     (bench:report $bin
       ((JsonPair "action" "evidence") (JsonPair "groups" $n) (JsonPair "items" $k)
        (JsonPair "trial" $trial) (JsonPair "input" $hash) (JsonPair "evidence" $image)) $cost)))

(= (domains:measure $bins $n $k)
   (let* (($workers (bench:option "--workers" (1 2 4 8)))
          ($width (str:byte-length (repr (if (> $n $k) $n $k))))
          ($src (domains:source $n $k $width))
          ($_sent (bench:write (bench:path "job.tcalc") $src))
          ($task (Test $n $k (str:sha256 $src) (domains:outcome $n $k $width))))
     (bench:trials $bins (bench:option "--repeat" 1)
       (|-> ($trial $order)
         (bench:each $order (|-> ($b) (domains:trial $b $task $workers $trial)))))))

; With a binder the Space visits the held range. Disjoint literal
; heads stop before the scoped solver, so extra skip rules cost no
; solver work. Each state checks each distinct job once against the
; failing guard (5 units). The successful read costs one per key,
; with five fixed units across both states. Copies remain visible.
(= (scan:row $i $width)
   (format-args " (job g{})" ((bench:digits $i $width))))

(= (scan:source $n $copies $queries $width $extra)
   (str:join ""
     ("(step one)(space multiset)(observe outcomes)(budget 100000000)\n"
      (bench:text 0 $queries
        (|-> ($i) (format-args "(transform skip{} (take (missing{} $x)) (make (miss $x)))\n" ($i $i))))
      (bench:text 0 $copies (|-> ($_)
        (bench:text 0 $n (|-> ($i) (scan:row (- (- $n 1) $i) $width)))))
      "\n(seed)\n(transform inspect (take (job $x)) (check (/= $x $x)) (make (unreachable $x)))\n"
      (format-args "(transform hit (take (seed)) (read (job g{})) (make (seen)))\n" ((bench:digits 0 $width)))
      $extra)))

(= (scan:trial $bin (ViewScan $n $copies $queries $solver $input $answer $work) $trial)
   (let* (((CheckedOutput $text $cost)
           (bench:measure $bin ("--lang" "tcalc" "--space-engine" "native" (bench:path "job.tcalc"))))
          (($header $got $last "") (str:split "\n" $text))
          ($_same (bench:require
                   (and (== $header (format-args "(interpretation (step one) (ask after-tells) (space multiset) (matches symmetric) (solver {}) (observe outcomes) (budget 100000000) (backend c))" ($solver))) (== $got $answer))
                   (wrong-space-view $solver $n $copies $queries)))
          ($_checked (bench:require
                      (== (sread $last) (explored (states 2) (work $work) (finished true) (cycle false)))
                      (incomplete-or-changed-work $solver $last))))
     (bench:report $bin
       ((JsonPair "action" "scan") (JsonPair "solver" $solver) (JsonPair "rows" $n)
        (JsonPair "copies" $copies) (JsonPair "queries" $queries)
        (JsonPair "trial" $trial) (JsonPair "input" $input) (JsonPair "outcome" (str:sha256 $got))
        (JsonPair "work" $work)) $cost)))

(= (scan:measure $bins $n $copies $queries $solver)
   (let* (($width (str:byte-length (repr $n)))
          ($scoped (== $solver "scoped-pattern"))
          ($extra (if $scoped " (seal (x. (record x)))" ""))
          ($source (scan:source $n $copies $queries $width $extra))
          ($_written (bench:write (bench:path "job.tcalc") $source))
          ($expected (str:join ""
                       ("(outcome"
                        (bench:text 0 $n (|-> ($i)
                          (bench:text 0 $copies (|-> ($j) (scan:row $i $width)))))
                        $extra " (seen))")))
          ($work (if $scoped (+ (* 11 $n) 5) 2))
          ($job (ViewScan $n $copies $queries $solver (str:sha256 $source) $expected $work)))
     (bench:trials $bins (bench:option "--repeat" 1)
       (|-> ($trial $order)
         (bench:each $order (|-> ($bin) (scan:trial $bin $job $trial)))))))

(= (bench:work $bins)
   (let* (($n (bench:option "--size" 24))
          ($_count (bench:require (> $n 1) (expected-at-least-two-groups)))
          ($k (bench:option "--items" 6))
          ($queries (bench:option "--queries" 0)))
     (if (== $queries 0) (domains:measure $bins $n $k)
         (let $_one (bench:require (== (bench:option "--workers" (1)) (1)) (scans-have-one-worker))
           (bench:each ("mgu-first-order" "scoped-pattern")
             (|-> ($solver) (scan:measure $bins $n $k $queries $solver)))))))

!(bench:run ("--size" "--items" "--workers" "--queries"))
