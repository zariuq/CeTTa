; Non-null facts must survive the loop backedge. Break, continue and
; condition-false observations include the writes on their own paths.
!(import! &self "ownership_test.metta")
!(import! &self "ownership/nullable-loops.metta")
!(ct:begin "nullable-loops")

(= (null:cases)
   (collapse (match &self (NullableLoop $name $ok $code $main)
                         ($name $ok $code $main))))

(= (null:exercise $name $cc $mode $unit $opts)
   (let* (($exe (ct:file "nullable"))
          ($flags (append (ow:strict) (ow:flags $mode true)))
          ($_compile (ct:run (cons-atom $cc (append $flags ($unit "-o" $exe))) 0))
          ($_observed (ct:run-options ($exe) $opts 0)))
     (ow:record $name $cc $mode ())))

(= (null:positive $name $cc $harness $c $plan $env)
   (let* (($_shape (ow:plan $plan))
          ($unit (ct:file "run.c"))
          ($_write (ct:write $unit
              (str:join "" ((ct:read $c) "\nint main(void){" $harness "}\n")))))
     (map-atom (ow:modes) $mode (null:exercise $name $cc $mode $unit $env))))

(= (null:compiler $name $ok $source $cc $harness $opts)
   (let* (($c (ct:file (str:concat $name ".c")))
          ($plan (ct:file (str:concat $name ".plan")))
          ($argv (ow:export $source $cc $c $plan)))
     (if $ok
         (let $_ (ct:run $argv 0) (null:positive $name $cc $harness $c $plan $opts))
         (let* (($why (ct:refuse $argv "ownership"))
                ($_message (ct:require (or (ct:contains $why "non-null") (ct:contains $why "nullable"))
                                        ($name $cc $why))))
           ()))))

(= (null:run $case $opts)
   (let* ((($name $ok $body $harness) $case)
          ($contract (if (ct:contains $body "int clear(") "(function clear (stores 0 static))" ""))
          ($rules (str:concat "(record Label (field text (static nullable))) " $contract))
          ($code (str:concat "typedef struct Label {const char *text;} Label;\n" $body))
          ($source (ow:authored $name $code $rules)))
     (ow:flatten (map-atom (ow:compilers) $cc (null:compiler $name $ok $source $cc $harness $opts)))))

(= (null:test)
   (let* (($cases (null:cases))
          ($env (filter-atom (system:environ) $pair (not (== (car-atom $pair) "ASAN_OPTIONS"))))
          ($opts ((env (cons-atom ("ASAN_OPTIONS" "detect_leaks=1:abort_on_error=1") $env))))
          ($runs (ow:flatten (map-atom $cases $row (null:run $row $opts))))
          ($accepted (size-atom (filter-atom $cases $row (index-atom $row 1))))
          ($refused (- (size-atom $cases) $accepted))
          ($_matrix (ct:require (== ($accepted $refused (size-atom $runs)) (7 8 42)) NullableCoverage))
          ($_summary (ct:summary "ownership-nullable-loops/summary.json"
               (JsonObject ((JsonPair "accepted" $accepted) (JsonPair "refused" $refused)
                            (JsonPair "runtime" (JsonArray $runs)) (JsonPair "admission" (JsonArray ())))))))
     (Passed "Loop nullability passed 7 positive cases, 8 refusals and 42 GCC and Clang executions.")))
!(ct:check (collapse (null:test)))
