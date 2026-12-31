; Region guards must be mechanically checked. Use the same guards and
; state-snapshot assertions as the C protocol fixture.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (region:allowed) ("--allow-pure-callee" "petta_program_relation_table_safe"))
(= (region:read) "(field prog (borrow read nullable))")
(= (region:guards $name $source $field $extra)
   (let $body (str:join ""
          ("(ownership (record EqActivationCtx " $field ")\n"
           "(foreign petta_program_relation_table_safe (obligation \"Read-only relation table safety check.\"))\n"
           $extra "\n(check-all))\n(native " (json:stringify $source) ")"))
     (fixture:save (ct:work) (str:concat $name ".cesta") (fixture:document $body))))

(= (region:args $mode $data $guards $allow $cc $options)
   (let* (($args (append ("protocol" "regions" $mode $data "Regions") $options))
          ($verify (append ("--verify-guards" $guards) $allow)))
     (append $args (append $verify ("--cc" $cc)))))

(= (region:check $data $guards $cc)
   (let $result (table:run (region:args "check" $data $guards (region:allowed) $cc ()))
     (table:need $cc $result ("regions: 2 checked (guards verified pure)"))))

(= (region:verify $data $guards)
   (let* (($header (ct:file "regions.h"))
          ($plan (ct:file "regions.plan"))
          ($opts ("-o" $header "--plan" $plan))
          ($allow (region:allowed))
          ($_exported (table:run (region:args "export" $data $guards $allow "gcc" $opts)))
          ($_checked (table:run (region:args "verify" $data $guards $allow "gcc" $opts)))
          ($source (ct:read $header))
          ($text (ct:read $plan))
          ($_metadata (table:need $plan $text
                ("(cesta-protocol-plan/2 eq_activation_relation_admit"
                 "(cesta-protocol-plan/2 ground_row_fast_admit"
                 "(cesta-region-admission/1 eq_activation_relation"
                 "(GuardVerified true (Mode pure) (PureCallees petta_program_relation_table_safe))")))
          ($drift (fixture:save (ct:work) "tampered.h" (str:concat $source "\n/* drift */\n")))
          ($wrong-header (table:reject ("protocol" "regions" "verify" $data "Regions" "-o" $drift)))
          ($_tamper (table:need header $wrong-header ("recorded region output differs")))
          ($altered (fixture:save (ct:work) "tampered.plan" (str:concat $text "\n(drift)\n")))
          ($wrong-plan (table:reject (region:args "verify" $data $guards $allow "gcc"
                                      ("-o" $header "--plan" $altered))))
          ($_plan (table:need plan $wrong-plan ("recorded region output differs" "tampered.plan")))
          ($_harness (table:copy (ct:work) "regions" "harness.c")))
     (table:builds (ct:work) "harness")))

(= (region:impure $source)
   (let* (($eq "bool eq_activation_relation_guard(const EqActivationCtx *ctx) {")
          ($ground "bool ground_row_guard(const GroundRowCtx *ctx) {")
          ($mut (ct:replace-once $source $eq
                "bool eq_activation_relation_guard(EqActivationCtx *ctx) { if (ctx) ctx->result = 1u;"))
          ($global (ct:replace-once $source $ground
                   "static uint32_t g_sneaky = 0u;\nbool ground_row_guard(const GroundRowCtx *ctx) { ++g_sneaky;"))
          ($field (ct:replace-once $source "const PettaProgram *prog;" "PettaProgram *prog;"))
          ($callee (ct:replace-once $field "extern bool petta_program_relation_table_safe(const PettaProgram *prog,"
                    "extern bool petta_program_relation_table_safe(PettaProgram *prog,"))
          ($local (ct:replace-once $source $ground
                  "extern bool sneaky_out(uint32_t *out);\nbool ground_row_guard(const GroundRowCtx *ctx) {
                    uint32_t tmp = 0u; if (!sneaky_out(&tmp)) return false;"))
          ($missing (ct:replace-once $source "bool ground_row_guard(" "bool other_fn_name("))
          ($allow (region:allowed))
          ($read (region:read)))
     (("unauthorized" $source $read "" ()
       ("calls unapproved foreign function 'petta_program_relation_table_safe'"))
      ("impure_write" $mut $read "" $allow ("is not pure: writes through parameter or record field"))
      ("impure_global" $global $read "" $allow ("global"))
      ("impure_callee" $callee "(field prog (borrow write nullable))" "" $allow
       ("write through a shared loan" "is not pure"))
      ("impure_local_callee" $local $read "(foreign sneaky_out (obligation \"Writes to out parameter.\"))"
       (append $allow ("--allow-pure-callee" "sneaky_out")) ("not read-only pure (writes=1"))
      ("missing_guard" $missing $read "" $allow ("has no ownership-checked C definition")))))

(= (region:reject-guard $data ($name $source $field $extra $allow $markers))
   (let* (($guards (region:guards $name $source $field $extra))
          ($err (table:reject (region:args "check" $data $guards $allow "gcc" ())))
          ($hits (filter-atom $markers $marker (ct:contains $err $marker))))
     (ct:require (> (size-atom $hits) 0) (WrongGuardFailure $name $err))))

(= (region:bad-tables $text)
   (let* (($removed (ct:replace-once $text "(Column theorem Text)" ""))
          ($first (ct:replace-once $removed "\"Mettapedia.Languages.MeTTa.PeTTa.EquationActivation.relation_admissible\"" ""))
          ($last (ct:replace-once $first "\"Mettapedia.Languages.MeTTa.NativeQuery.ground_row_exact\"" ""))
          ($before (car-atom (str:split "(Rows" $text))))
     (("missing-column" $last)
      ("empty-theorem" (ct:replace-once $text "Mettapedia.Languages.MeTTa.NativeQuery.ground_row_exact" ""))
      ("guard-equals-fast" (ct:replace $text "ground_row_run_fast" "ground_row_guard"))
      ("guard-equals-fallback" (ct:replace $text "ground_row_run_fallback" "ground_row_guard"))
      ("fast-equals-fallback" (ct:replace $text "ground_row_run_fallback" "ground_row_run_fast"))
      ("keyword-id" (ct:replace $text "ground_row_fast" "switch"))
      ("empty-rows" (str:concat $before "(Rows)))\n")))))

(= (region:reject-table ($name $text))
   (let $file (fixture:save (ct:work) (format-args "bad-{}.data" ($name)) $text)
     (table:reject ("protocol" "regions" "check" $file "Regions"))))

(= (region:overwrite $data)
   (let* (($header (ct:file "regions.h"))
          ($original (ct:read $data))
          ($prior (ct:read $header))
          ($base ("protocol" "regions" "export" $data "Regions" "-o"))
          ($input (table:reject (append $base ($data))))
          ($_no-input (table:need input $input ("would overwrite an input file")))
          ($collision (table:reject (append $base ($header "--plan" $header))))
          ($_distinct (table:need collision $collision ("must have distinct paths"))))
     (ct:require (and (== $original (ct:read $data)) (== $prior (ct:read $header))) RegionFilesChanged)))

(= (region:suite)
   (let* (($data (table:copy (ct:work) "regions" "regions.data"))
          ($_source (table:run ("tables" "check" $data)))
          ($source (table:fixture "regions/guards.c"))
          ($guards (region:guards "guards" $source (region:read) ""))
          ($_pure (map-atom ("gcc" "clang") $cc (region:check $data $guards $cc)))
          ($builds (region:verify $data $guards))
          ($bad-guards (map-atom (region:impure $source) $row (region:reject-guard $data $row)))
          ($bad-data (map-atom (region:bad-tables (ct:read $data)) $row (region:reject-table $row)))
          ($_count (ct:require (and (== (size-atom $bad-guards) 6) (== (size-atom $bad-data) 7))
                             (MissingRegionCases $bad-guards $bad-data)))
          ($_safe (region:overwrite $data))
          ($checks ("cesta-tables/1 Regions -> cesta-protocol/2" "mechanical ownership --mode pure guard bridge"
                    "read-only pure foreign callee contract" "decline zero-mutation snapshot"
                    "enter/admitted/declined/fallback counters" "Lean theorem metadata" "verify tamper check"))
          ($summary (JsonObject ((JsonPair "builds" $builds) (JsonPair "guard_refusals" 6)
                                 (JsonPair "table_refusals" 7) (JsonPair "checks" (JsonArray $checks)))))
          ($_report (ct:summary "region-admission/summary.json" $summary)))
     (Passed "Cesta regions passed six guard and seven schema refusals, tampered outputs, pure callbacks and four native runs")))

!(ct:begin "region-admission")
!(ct:check (collapse (region:suite)))
