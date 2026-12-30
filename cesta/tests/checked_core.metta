; Checked byte views, affine owners and deterministic native conversion.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")

(= (core:cases)
   (("exclusive_alias" "(array bytes 8) (borrow one write bytes) (borrow two write bytes) (return)")
    ("read_then_write" "(array bytes 8) (borrow one read bytes) (put bytes (usize 0) (u8 1)) (return)")
    ("owner_read_frozen" "(array bytes 8) (borrow one write bytes) (let x usize (len bytes)) (return)")
    ("drop_borrowed" "(array bytes 8) (borrow one read bytes) (drop bytes) (return)")
    ("move_borrowed" "(array bytes 8) (borrow one read bytes) (move other bytes) (return)")
    ("use_after_move" "(array bytes 8) (move other bytes) (put bytes (usize 0) (u8 1)) (return)")
    ("use_after_end" "(array bytes 8) (borrow one read bytes) (end one) (let x usize (len one)) (return)")
    ("use_after_drop" "(array bytes 8) (drop bytes) (let x usize (len bytes)) (return)")
    ("copy_owner" "(array bytes 8) (copy other bytes) (return)")
    ("copy_unique" "(array bytes 8) (borrow one write bytes) (copy other one) (return)")
    ("end_parent" "(array bytes 8) (borrow one write bytes) (borrow child read one) (end one) (return)")
    ("write_reborrowed" "(array bytes 8) (borrow one write bytes) (borrow child read one) (put one (usize 0) (u8 1)) (return)")
    ("readonly_write" "(array bytes 8) (borrow one read bytes) (put one (usize 0) (u8 1)) (return)")
    ("branch_owner" "(array bytes 8) (if true (then (drop bytes)) (else)) (return)")
    ("loop_owner" "(array bytes 8) (while true (body (drop bytes))) (return)")
    ("break_owner" "(array bytes 8) (while true (body (drop bytes) (break))) (return)")
    ("uninitialised" "(let value u8 unknown) (return)")
    ("mutable_only" "(let value u8 (u8 1)) (set value (u8 2)) (return)")
    ("implicit_narrow" "(let value u8 (as u8 (u64 256))) (return)")
    ("wrong_store_type" "(array bytes 8) (put bytes (usize 0) (u64 1)) (return)")
    ("wrong_index_type" "(array bytes 8) (put bytes (u8 0) (u8 1)) (return)")
    ("missing_effect" "(allocate bytes (usize 1) (then (return)) (else (return)))")
    ("break_outside" "(break)")))

(= (core:bad $name $body $result $params $effects $declarations)
   (let* (($text (str:join "" (
              "(cesta checked-c/1 (module controls) (failure checked_failure)\n"
              "      (allocator checked_allocate checked_release)\n      " $declarations "\n"
              "      (fn test (params " $params ") (returns " $result ") (effects " $effects ")"
              " (body " $body ")))\n")))
          ($file (ck:save (str:concat $name ".cesta") $text))
          ($error (ct:refuse ((ct:cesta) "checked" "check" $file) "error:")))
     (ct:require (ct:contains $error "| ") (MissingSourceExcerpt $name $error))))

(= (core:interfaces)
   (("escape_array" "(array bytes 8) (borrow view read bytes) (return view)"
       "read from input" "(input read)" "" "")
    ("wrong_origin" "(return other)" "read from input" "(input read) (other read)" "" "")
    ("owned_cleanup_effect" "(return)" "unit" "(input own)" "" "")
    ("call_unique_alias" "(array bytes 8) (call target bytes bytes) (return)" "unit" "" ""
       "(fn target (params (a write) (b read)) (returns unit) (effects) (body (return)))")
    ("call_owned_alias" "(call target input input) (return)" "unit" "(input own)" "heap"
       "(fn target (params (a own) (b own)) (returns unit) (effects heap) (body (return)))")
    ("foreign_effect" "(call print) (return)" "unit" "" ""
       "(foreign print native_print (params) (returns unit) (effects io) (obligation \"I/O\"))")
    ("ignored_owner" "(call maker input) (return)" "unit" "(input own)" "heap"
       "(fn maker (params (bytes own)) (returns own) (effects) (body (return bytes)))")
    ("missing_return" "(let value u8 (u8 1))" "u8" "" "" "")
    ("unreachable" "(return) (array bytes 1)" "unit" "" "" "")
    ("wrong_from" "(return)" "unit" "" ""
       "(foreign bad native_bad (params (bytes read)) (returns write from bytes) (effects) (obligation \"bad\"))")))

(= (core:refusals)
   (let* (($bad (map-atom (core:cases) ($name $body) (core:bad $name $body "unit" "" "" "")))
          ($interface (map-atom (core:interfaces) ($n $b $result $params $effects $declarations)
                          (core:bad $n $b $result $params $effects $declarations)))
          ($count (+ (size-atom $bad) (size-atom $interface)))
          ($_all (ct:require (== $count 33) (MissingRefusals $count))))
     $count))

(= (core:main)
   (let* (($sanitize (ck:sanitizers))
          ($examples (map-atom ("ByteViews" "Owners") $name ($name (ck:example $name))))
          ($inputs (append $examples (("Extra" (ck:copy "Extra.cesta")))))
          ($bundle (ck:bundle $inputs true (ck:copy "byte_views.c")))
          ($bad (core:refusals))
          ($faults ("bounds" "overflow" "shift" "division" "require"))
          ($builds (ck:builds $bundle ("-g0") $faults 73))
          ($_san (if $sanitize (ck:sanitized $bundle (ck:strict) $faults 73) true))
          ($_record (ck:summary "core" $sanitize ((JsonPair "refusals" $bad)
                                                 (JsonPair "builds" (JsonArray $builds))))))
     (Passed (format-args "Byte views and owners passed {} source refusals, four native builds, two authored builds and runtime traps." ($bad)))))

!(ct:begin "checked-core")
!(ct:check (collapse (core:main)))
