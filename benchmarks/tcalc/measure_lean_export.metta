; cetta --no-results --lang petta benchmarks/tcalc/measure_lean_export.metta
;   [BINARY ...] [--program DEFINITION] [--article FILE --expect TRANSCRIPT]
;   [--reader transform|json] [--budget N] [--perf] [--repeat N]
;   or [BINARY ...] --reader native [--workers N ...] [--article FILE --declarations N]
;   or [BINARY ...] --reader native --constructor-pairs N [--workers N ...]
; With N >= 2 the generated constructor takes N propositions and one proof
; of each. The paired rejection changes the last dependency of the minor.
; The compiled readers expect exactly one known Checked response. A timeout,
; a decline or an undecided search never supplies a measurement.
!(import! &self "process_metrics.metta")

(= (article:status $text)
   (case (str:split "\n" $text)
     ((($form "")
       (case (sread $form)
         (((Checked (Stated $_n) (asked $_a) (computed $_c) (axioms $_x) (aside $_s)) 0)
          ((Checked (Invalid $_n $_line $_cause) (asked $_a) (computed $_c) (axioms $_x) (aside $_s)) 1)
          ($_ (bench:fail (expected-checked-decision))))))
      ($_ (bench:fail (expected-one-decision-line))))))

(= (article:input)
   (let* (($path (bench:option "--article" none))
          ($expected (bench:option "--expect" none)))
     (case ($path $expected)
       (((none none) (Input "tests/lean/computed_kernel/files/theorems.ndjson"
                     "(Checked (Stated 3) (asked 3) (computed 0) (axioms (\"P\")) (aside ()))\n"))
        ((none $_expected) (bench:fail (missing-article)))
        (($_file none) (bench:fail (missing-transcript)))
        (($file $answer) (Input $file (bench:read $answer)))))))

(= (article:trial $binary $program $input $answer $rc $reader $budget $trial)
   (let* (((Binary $file $digest $_fileStamp) $input)
          ((Binary $definition $module $_programStamp) $program)
          ($_input (bench:current $input))
          ($_program (bench:current $program))
          ((Measured $text "" $metrics)
           (bench:invoke-expect $binary
             ("--no-results" "--lang" "petta" "tools/check_lean_export.metta"
              "--reader" $reader "--budget" (repr $budget) $definition $file)
             (("CETTA_TCALC_INDEX" "bucket10")) "" false $rc))
          ($_agree (bench:require (== $text $answer) (changed-decision $text)))
          ($_keptInput (bench:current $input))
          ($_keptProgram (bench:current $program)))
     (bench:report $binary
       ((JsonPair "article" $digest) (JsonPair "program" $module)
        (JsonPair "bytes" (bench:bytes $file)) (JsonPair "output" (str:sha256 $text))
        (JsonPair "reader" $reader) (JsonPair "budget" $budget) (JsonPair "trial" $trial)
        (JsonPair "index" "bucket10")
        (JsonPair "decision" (if (== $rc 0) "Stated" "Invalid"))) $metrics)))

(= (article:measure-compiled $bins)
   (let* (((Input $file $answer) (article:input))
          ($rc (article:status $answer))
          ($reader (bench:option "--reader" "transform"))
          ($_ok (bench:require (is-member $reader ("transform" "json")) (unknown-reader $reader)))
          ($budget (bench:option "--budget" 1000000000))
          ($program (bench:binary (bench:option "--program" "runtime/checkers/lean.tcalc")))
          ($input (bench:binary $file)))
     (bench:trials $bins (bench:option "--repeat" 1)
       (|-> ($k $order)
         (bench:each $order
           (|-> ($bin) (article:trial $bin $program $input $answer $rc $reader $budget $k)))))))

; A native export can be much larger than the checking process. Digest
; it once without keeping a second copy in the measurement process.
(= (article:stream $path)
   (let* (($_len (bench:bytes $path))
          ($file (fs:canonical-path $path))
          ($stamp (bench:stamp $file))
          ($raw (proc:run ("sha256sum" "--" $file) ((env (get-state &bench:environment)))))
          ((Text $line "") (bench:capture $raw false 0))
          ($start (if (str:starts-with $line "\\") 1 0))
          ($digest (str:byte-slice $line $start (+ $start 64)))
          ($_valid (bench:require (== (str:byte-length $digest) 64) (bad-digest))))
     (Binary $file $digest $stamp)))

; A telescope of P0 ... P(n-1) : Prop followed by x0 : P0, ...,
; x(n-1) : P(n-1). Every xi reads n-1 positions back, so opening
; one binder at a time would traverse a new open suffix at each step.
(= (article:bvar $index) (+ 4 $index))

(= (article:pi $id $domain $body)
   (str:join "" ("{\"forallE\":{\"binderInfo\":\"default\",\"body\":" (repr $body)
                 ",\"name\":0,\"type\":" (repr $domain) "},\"ie\":" (repr $id) "}\n")))

(= (article:apply $id $fn $arg)
   (str:join "" ("{\"app\":{\"arg\":" (repr $arg) ",\"fn\":" (repr $fn)
                 "},\"ie\":" (repr $id) "}\n")))

(= (article:telescope $first $n $result $change)
   (bench:text 0 (* 2 $n)
     (|-> ($i)
       (let* (($id (+ $first $i))
              ($slot (if (and $change (== $i 0)) $n (- $n 1)))
              ($domain (if (< $i $n) (article:bvar $slot) 0)))
         (article:pi $id $domain (if (== $i 0) $result (- $id 1)))))))

(= (article:block $width $constructor $recursor)
   (str:join ""
     ("{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],"
      "\"name\":2,\"numFields\":" (repr $width) ",\"numParams\":0,\"type\":" (repr $constructor)
      "}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[],\"name\":3,"
      "\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[],"
      "\"type\":" (repr $recursor) "}],\"types\":[{\"all\":[1],\"ctors\":[2],\"hasEta\":false,"
      "\"hasLargeElim\":false,\"hasProjections\":true,\"isImpredicative\":false,\"isK\":false,"
      "\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,"
      "\"numNested\":0,\"numParams\":0,\"type\":1}]}}\n")))

; Expression 2 is the type, 3 its constructor. The recursor has
; motive Wide → Prop and a minor taking the very same telescope.
(= (article:wide $n $change)
   (let* (($w (* 2 $n))
          ($start (+ 1 (article:bvar $w)))
          ($call (+ $start $w))
          ($minorResult (+ $call $w))
          ($minor (+ $minorResult $w))
          ($motive (+ 1 $minor)))
     (str:join ""
       ("{\"meta\":{\"format\":{\"version\":\"3.2.0\"},\"lean\":{\"version\":\"4.38.0-rc1\"}}}\n"
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Wide\"}}\n"
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n"
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n"
        "{\"il\":1,\"succ\":0}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"sort\":1}\n"
        "{\"const\":{\"name\":1,\"us\":[]},\"ie\":2}\n{\"const\":{\"name\":2,\"us\":[]},\"ie\":3}\n"
        (bench:text 0 (+ 1 $w)
           (|-> ($j) (str:join "" ("{\"bvar\":" (repr $j) ",\"ie\":" (repr (article:bvar $j)) "}\n"))))
        (article:telescope $start $n 2 false)
        (bench:text 0 $w
          (|-> ($j)
            (let $id (+ $call $j)
              (article:apply $id (if (== $j 0) 3 (- $id 1)) (article:bvar (- (- $w $j) 1))))))
        (article:apply $minorResult (article:bvar $w) (- $minorResult 1))
        (article:telescope (+ 1 $minorResult) $n $minorResult $change)
        (article:pi $motive 2 0)
        (article:apply (+ $motive 1) (article:bvar 2) (article:bvar 0))
        (article:pi (+ $motive 2) 2 (+ $motive 1))
        (article:pi (+ $motive 3) $minor (+ $motive 2))
        (article:pi (+ $motive 4) $motive (+ $motive 3))
        (article:block $w (- $call 1) (+ $motive 4))))))

; Sharing may change the proof-node count. Preserve it in every report.
(= (article:accepted $text $n)
   (let* (($start (format-args "(lean:accepted {} " ($n)))
          ($_accepted (bench:require (and (str:starts-with $text $start) (str:ends-with $text ")\n"))
                              (wrong-decision $text)))
          ($at (str:byte-length $start))
          ($count (str:byte-slice $text $at (- (str:byte-length $text) 2)))
          ($_numeric (bench:require (and (> (str:byte-length $count) 0) (str:is-all-in digit $count))
                                (bad-proof-count $text))))
     ((JsonPair "decision" "accepted") (JsonPair "checked" $n)
      (JsonPair "proofs" (str:string->number $count)) (JsonPair "output" (str:sha256 $text)))))

(= (article:native $bin (Binary $file $digest $stamp) $n $workers $trial $fields $failure)
   (let* (($_before (bench:current (Binary $file $digest $stamp)))
          ($bad (not (== $failure "")))
          ((Measured $text $err $metrics)
           (bench:invoke-expect $bin ("--lang" "lean" "--profile" "open" "-j" (repr $workers) $file)
                                () "" $bad (if $bad 1 0)))
          ($_after (bench:current (Binary $file $digest $stamp)))
          ($result (if $bad
                      (let $_right (bench:require (== ($text $err) ("" $failure)) (wrong-refusal $text $err))
                        ((JsonPair "decision" "refused") (JsonPair "output" (str:sha256 $err))))
                      (article:accepted $text $n))))
     (bench:report $bin
       (append ((JsonPair "article" $digest) (JsonPair "bytes" (bench:bytes $file))
                (JsonPair "reader" "native") (JsonPair "profile" "open")
                (JsonPair "requested_workers" $workers) (JsonPair "trial" $trial))
               (append $fields $result)) $metrics)))

(= (article:run-native $bins $input $count $fields $failure)
   (bench:trials $bins (bench:option "--repeat" 1)
     (|-> ($k $order)
       (bench:each (bench:option "--workers" (1))
         (|-> ($w)
           (bench:each $order (|-> ($bin) (article:native $bin $input $count $w $k $fields $failure))))))))

(= (article:pairs $bins $n)
   (let* (($line (+ 17 (* 8 $n)))
          ($_range (bench:require (and (>= $n 2) (<= $line 4294967295)) (invalid-pairs $n))))
     (bench:each (false true)
       (|-> ($change)
         (let* (($path (bench:path "input"))
                ($_write (bench:write $path (article:wide $n $change)))
                ($case (if $change "changed-minor" "dependent-fields"))
                ($fields ((JsonPair "case" $case) (JsonPair "pairs" $n)))
                ($error (if $change (format-args "(lean:refused \"line {}: recursor type\")\n" ($line)) "")))
           (article:run-native $bins (article:stream $path) 1 $fields $error))))))

(= (article:measure-native $bins)
   (let $_valid (bench:require
                  (== ((bench:option "--expect" none) (bench:option "--program" none) (bench:option "--budget" none))
                      (none none none))
                  (unexpected-transform-option))
     (case ((bench:option "--article" none) (bench:option "--declarations" none) (bench:option "--constructor-pairs" none))
       (((none none none) (article:run-native $bins (article:stream "tests/lean/computed_kernel/files/theorems.ndjson") 3 () ""))
        ((none none $pairs) (article:pairs $bins $pairs))
        ((none $_n none) (bench:fail (missing-article)))
        (($_file none none) (bench:fail (missing-declaration-count)))
        (($file $n none) (article:run-native $bins (article:stream $file) $n () ""))
        ($_ (bench:fail (unexpected-article-option)))))))

(= (bench:work $bins)
   (if (== (bench:option "--reader" "transform") "native") (article:measure-native $bins)
       (let $_ok (bench:require
                 (== ((bench:option "--workers" none) (bench:option "--declarations" none)
                      (bench:option "--constructor-pairs" none)) (none none none))
                 (unexpected-native-option))
         (article:measure-compiled $bins))))

!(bench:run ("--program" "--article" "--expect" "--reader" "--budget" "--workers" "--declarations" "--constructor-pairs"))
