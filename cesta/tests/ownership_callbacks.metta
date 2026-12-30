; A callback with fewer targets can satisfy a wider contract. A stored
; receiver retains its own lifetime, and a nullable call needs a guard.
!(import! &self "ownership_app_test.metta")
!(ct:begin "ownership-callbacks")

(= (cb:terms $data)
   (let* (($base (record:get $data "PREFIX")) ($rules (record:get $data "CONTRACTS"))
          ($cursor "typedef struct { const Context *ctx; Read next; } Cursor;")
          (($intro $_rest) (str:split $cursor $base))
          ($narrow (str:concat $intro (record:get $data "ReadFirst")))
          ($closed (record:get $data "NARROW_CONTRACTS"))
          ($optional (ct:replace-once $base "const int *invoke(const Cursor *c) { return c->next(c->ctx); }\n" ""))
          ($maybe (record:get $data "OPTIONAL_CONTRACTS"))
          ($capture (str:concat $base (record:get $data "factory")))
          ($factory (str:concat $rules " (function capture (returns-record ((ctx) (borrow 0)) ((next) static)))"))
          ($step "(callback Step (targets step)) (function apply (calls 0 Step))"))
     ($base $rules $narrow $closed $optional $maybe $capture $factory $step)))
(= (cb:assemble $data $cases)
   (map-atom $cases ($name $prefix $contract)
     ($name (str:concat $prefix (record:get $data $name)) $contract)))
(= (cb:accepted $data ($base $rules $narrow $closed $optional $maybe $capture $factory $step))
   (cb:assemble $data
      (("cursor" $base $rules)
       ("parameter" $base (str:concat $rules " (function apply (calls 0 Read) (returns-borrow 1 value))"))
       ("local" $base $rules)
       ("retained_context" $capture $factory)
       ("mutable_receiver" "" $step)
       ("consumed_receiver" ""
          (str:join "" ("(allocator heap malloc free (obligation \"C allocation/release family.\")) "
                        "(callback Consume (targets consume)) (function consume (owns 0 heap)) "
                        "(function apply (calls 0 Consume) (owns 1 heap))")))
       ("stored_context" "" (str:concat "(callback Save (targets save)) (function save (stores 1 0)) "
                                        "(function apply (calls 0 Save) (stores 2 1))"))
       ("narrow_into_wide" $narrow
          (str:join "" ($closed " (function wide (calls 0 Read) (returns-borrow 1 value))"
                             " (function relay (calls 0 ReadFirst) (returns-borrow 1 value))")))
       ("nullable_field_guarded" $optional $maybe))))
(= (cb:refused $data ($base $rules $narrow $closed $optional $maybe $capture $factory $step))
   (let* (($targets "(targets first second)")
          ($changes (("different_contract" "(function second (returns-borrow 0 value))" "(function second (returns-static))")
                     ("unknown_target" $targets "(targets missing)")
                     ("duplicate_target" $targets "(targets first first)")
                     ("empty_targets" $targets "(targets)")))
          ($contracts (map-atom $changes ($name $from $to) ($name $base (ct:replace-once $rules $from $to)))))
     (append $contracts (cb:assemble $data
       (("unlisted_target" $base (str:concat $rules " (function third (returns-borrow 0 value))"))
        ("null_callback" $base $rules)
        ("wrong_prototype" $base (ct:replace-once $rules $targets "(targets first other)"))
        ("unknown_parameter" $base (str:concat $rules " (function apply (returns-borrow 1 value))"))
        ("dangling_context" $capture (str:concat $factory " (function bad (returns-record ((ctx) static) ((next) static)))"))
        ("borrowed_result_write" $base $rules)
        ("context_read_then_mutate" "" $step)
        ("owned_global" "" "(global value step) (callback Step (targets step)) (function apply (calls 0 Step))")
        ("callee_changes_during_arguments" "" "(function replace (stores 0 static))")
        ("wide_into_narrow" $narrow
           (str:join "" ($closed " (function narrow (calls 0 ReadFirst) (returns-borrow 1 value))"
                              " (function relay (calls 0 Read) (returns-borrow 1 value))")))
        ("nullable_field_unguarded" $optional $maybe)
        ("nullable_field_local_unguarded" $optional $maybe)
        ("nullable_field_wrong_guard" $optional $maybe)
        ("cast_function_type" "" ""))))))

(= (cb:exercise ($name $body $contract) $compilers)
   (let* (($source (ow:authored $name $body $contract))
          ($c (ct:file (str:concat $name ".c"))) ($plan (ct:file (str:concat $name ".plan")))
          ($_export (ct:run ((ct:cesta) "export-c" $source "-o" $c "--plan" $plan) 0))
          ($_plan (ow:plan $plan))
          ($reference (ct:file (str:concat $name "-reference.c"))) ($_plain (ct:write $reference $body)))
     (foldl-atom $compilers 0 $n $cc
       (let $_text (app:compare $cc (app:flags) $c $reference)
         (+ $n (app:both $cc (app:flags) ($c)))))))
(= (cb:negative ($name $body $contract) $compilers)
   (let $source (ow:authored $name $body $contract)
     (foldl-atom $compilers 0 $n $cc
       (let $_bad (ct:refuse (append (ow:driver $cc) ("-std=c11" "-fsyntax-only" $source)) "ownership")
         (+ $n 1)))))
(= (cb:test)
   (let* (($quick (ct:member --quick (record:options (--quick))))
          ($data (record:load "callbacks.json")) ($terms (cb:terms $data))
          ($all (cb:accepted $data $terms)) ($negative (cb:refused $data $terms))
          ($_catalog (ct:require (== ((size-atom $all) (size-atom $negative)) (9 18)) CallbackInventory))
          ($selected (if $quick (filter-atom $all $row
                       (ct:member (car-atom $row) ("narrow_into_wide" "nullable_field_guarded" "consumed_receiver"))) $all))
          ($compilers (if $quick ("gcc") (ow:compilers)))
          ($runs (foldl-atom $selected 0 $n $case (+ $n (cb:exercise $case $compilers))))
          ($bad (foldl-atom $negative 0 $n $case (+ $n (cb:negative $case $compilers))))
          ($_count (ct:require (== ($runs $bad) (if $quick (6 18) (36 36))) (CallbackCoverage $runs $bad))))
     (Passed (format-args "Callbacks passed {} executions, {} instruction comparisons and {} compiler refusals."
                          ($runs (* (size-atom $selected) (size-atom $compilers)) $bad)))))
!(ct:check (collapse (cb:test)))
