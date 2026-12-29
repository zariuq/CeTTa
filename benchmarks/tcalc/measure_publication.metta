; Run with cetta --no-results --lang petta measure_publication.metta
;   [BINARY ...] [--size 1000] [--repeat 3] [--perf] [--timeout SECONDS]
; Each job moves once. A missing, extra or wrongly computed answer fails.
!(import! &self "process_metrics.metta")

(= (publication:case $kind $n)
   (case $kind
     (("take" (Move "(take (job $x))" "$x" (repr $n)))
      ("let" (Move "(, (take (job $x)) (let $y (+ $x 1)))" "$y" (repr (+ $n 1))))
      ("absent" (Move "(, (take (job $x)) (absent (stop $x)))" "$x" (repr $n)))
      ("collect" (Move "(, (take (job $x)) (collect (tag $z) $xs))" "($x $xs)"
                        (format-args "({} ((tag ok)))" ($n))))
      ("all" (Move "(, (take (job $x)) (all (read (tag $z))))" "($x $z)"
                    (format-args "({} ok)" ($n)))))))

(= (publication:input $clause $result $n)
   (format-args "!(import! &self (library lib_transform))
!(bind! &src (new-space))
!(bind! &dst (new-space))
!(add-atom &src (tag ok))
(= (fill $i) (if (> $i 0) (let $_ (add-atom &src (job $i)) (fill (- $i 1))) ready))
(= (run $i) (if (> $i 0)
     (let $_ (transform &src (once {}) (done {}) &dst)
       (run (- $i 1))) finished))
!(fill {})
!(run {})
!(length (collapse (match &src (job $x) $x)))
!(length (collapse (match &dst (done $x) $x)))
!(once (match &dst (done $x) $x))
" ($clause $result $n $n)))

(= (publication:trial $binary $kind $n $hash $expected $trial)
   (let* (((CheckedOutput $stdout $metrics)
           (bench:measure $binary ("--lang" "petta" (bench:path "input"))))
          ($_checked (bench:require (== $stdout $expected)
                       (wrong-publication $kind $trial $expected $stdout))))
     (bench:report $binary
       ((JsonPair "case" $kind) (JsonPair "size" $n)
        (JsonPair "input" $hash) (JsonPair "trial" $trial)) $metrics)))

(= (publication:measure $bins $kind)
   (let* (($n (bench:option "--size" 1000))
          ((Move $clause $result $first) (publication:case $kind $n))
          ($src (publication:input $clause $result $n))
          ($_file (bench:write (bench:path "input") $src))
          ($hash (str:sha256 $src))
          ($answers (format-args "true\ntrue\nready\nfinished\n0\n{}\n{}\n" ($n $first))))
     (bench:trials $bins (bench:option "--repeat" 3)
       (|-> ($trial $order)
         (bench:each $order
           (|-> ($bin) (publication:trial $bin $kind $n $hash $answers $trial)))))))

(= (bench:work $bins)
   (bench:each ("take" "let" "absent" "collect" "all")
     (|-> ($kind) (publication:measure $bins $kind))))

!(bench:run ("--size"))
