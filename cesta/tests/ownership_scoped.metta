; Scoped callback forwarding, generated cleanup and a receiver in another unit.
!(import! &self "protocol_test.metta")
!(ct:begin "ownership-scoped")

(= (scope:src $name) (ct:source (str:concat "tests/ownership/scoped/" $name)))
(= (scope:read $name) (ct:read (scope:src $name)))
(= (scope:rules) (ct:source "protocols/ScopedCall.module"))

(= (scope:bad-protocol $source ($from $to $why))
   (let* (($path (ct:file "Bad.module"))
          ($_write (ct:write $path (ct:replace-once $source $from $to)))
          ($_bad (ct:refuse ((ct:cesta) "protocol" "check" $path "Protocols") $why)))
     1))

; Follow the success path and collect just the live owners rechecked
; between binding the callback and invoking it.
(= (scope:owners $body $seen)
   (case $body
     (((Validate own $name $_ true $next) (scope:owners $next (cons-atom $name $seen)))
      ((Validate own $_ $_pred false $next) (scope:owners $next $seen))
      ((IfCall inspect $_yes $_no) $seen)
      ((IfCall $_ $yes $_no) (scope:owners $yes ()))
      ($_ (ct:fail (MissingInspection $body))))))

; The callback directly uses a frame and a budget. Only the frame
; mentions the source. Declare the callback first to exercise forward
; references and check both possible ways of losing the source.
(= (scope:nested)
   (let* (($close (Discharge input (Discharge budget (Return done))))
          ($pop (Discharge frame $close))
          ($clear (Discharge callback $pop))
          ($p (Protocol "cesta-protocol/2"
                (Context Nested)
                (Hooks (Hook see inspect guard (Requires) (Uses callback) (Proves)))
                (Resources (Resource callback bind unbind send (Captures frame budget))
                           (Resource frame push pop give (Captures input))
                           (Resource budget obtain finish leave)
                           (Resource input borrow release yield_input))
                (Entry (Facts) (Owns input budget))
                (Body (Claim frame (Claim callback (Call see $clear $clear) $pop) $close))
                (Checks (Own input has_input) (Own budget has_budget)
                        (Own callback bound) (Own frame pushed))))
          ($file (pt:write "Nested" "nested" $p))
          ($plan (ct:file "nested.plan"))
          ($_run (ct:run ((ct:cesta) "protocol" "export" $file "Protocols"
                          "-o" (ct:file "nested.h") "--plan" $plan) 0))
          ($owners (scope:owners (pt:get (sread (ct:read $plan)) (8 2 1)) ()))
          ($_all (ct:require (== (filter-atom (input budget frame callback) $o
                                      (ct:member $o $owners)) (input budget frame callback))
                             (LostOwner $owners)))
          ($bad (("(Captures input)" "(Captures callback)" "cyclic resource capture")
                 ((repr $clear) (repr (Discharge input (Discharge callback (Discharge frame
                                     (Discharge budget (Return done)))))) "still captured")
                 ("(Captures frame budget)" "(Captures frame) (Captures budget)" "duplicate"))))
     (foldl-atom $bad 0 $n $case (+ $n (scope:bad-protocol (ct:read $file) $case)))))

(= (scope:protocol)
   (let* (($src (ct:read (scope:rules)))
          ($out (ct:file "scoped_call.h"))
          ($plan (ct:file "scoped.plan"))
          ($_make (ct:run ((ct:cesta) "protocol" "export" (scope:rules) "Protocols" "-o" $out "--plan" $plan) 0))
          ($_exact (ct:run ((ct:cesta) "protocol" "verify" (scope:rules) "Protocols" "-o" $out "--plan" $plan) 0))
          ($bad (("(Owns input)" "(Owns)" "unowned resource")
                ("(Owns input)" "(Owns input callback)" "acquired inside")
                ("(Captures input)" "(Captures missing)" "undeclared resource")
                ("(Captures input)" "(Captures input input)" "duplicate Captures")
                ("(Captures input)" "(Captures callback)" "cyclic resource capture")
                ("(Captures input)" "(Captures)" "at least one resource")
                ("(Discharge callback (Discharge input (Return done)))"
                 "(Discharge input (Discharge callback (Return done)))" "still captured")
                ("(Discharge callback (Discharge input (Return raised)))"
                 "(TransferTo input (Discharge callback (Return raised)))" "still captured")
                ("(Discharge callback" "(TransferTo callback" "cannot escape by transfer")
                ("(Discharge callback (Discharge input (Return raised)))"
                 "(Discharge callback (Discharge callback (Discharge input (Return raised))))" "needs an owned resource")
                ("(Discharge callback (Discharge input (Return done)))" "(Return done)" "return leaves resource")))
          ($unheld (scope:bad-protocol (ct:replace-once $src "(Owns input)" "(Owns)")
                         ("(Uses input) (Proves enabled)" "(Uses) (Proves enabled)" "must be live"))))
     (foldl-atom $bad $unheld $n $case (+ $n (scope:bad-protocol $src $case)))))

(= (scope:compile $cc $name $source)
   (let* (($api (ct:file (str:concat $name ".api")))
          ($object (ct:file (str:concat $name ".o")))
          ($_cc (ct:run ((ct:cesta) "cc" "--cc" $cc "--contracts" $api "-std=c11" "-O2"
                         "-Wall" "-Wextra" "-Werror" "-c" $source "-o" $object) 0)))
     ($api $object)))

(= (scope:invalid $cc $code $rules $why)
   (let* (($file (ct:file "wrong.c"))
          ($_code (ct:write $file $code))
          ($_rules (ct:write (ct:file "wrong.c.ownership") $rules))
          ($_bad (ct:refuse ((ct:cesta) "cc" "--cc" $cc "-std=c11" "-O2" "-fsyntax-only" $file) $why)))
     1))

(= (scope:run $cc)
   (let* ((($visit $client) (scope:compile $cc "visit" (scope:src "visit.c")))
          (($invoke $server) (scope:compile $cc "invoke" (scope:src "invoke.c")))
          (($_out $info) (ct:run ((ct:cesta) "link-check" $visit $invoke) 0))
          ($_both (ct:require (ct:contains $info "2 cross-unit calls meet checked definitions") (NoLink $info)))
          ($exe (ct:file "visitor"))
          ($runs (map-atom ("-Dce_scoped_call_CHECKED=0" "-Dce_scoped_call_CHECKED=1") $mode
                   (let* (($_build (ct:run ($cc "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror" $mode "-I" (ct:work)
                                         (scope:src "driver.c") $client $server "-o" $exe) 0))
                          ($_run (ct:run ($exe) 0))) 1)))
          ($body (scope:read "invoke.c")) ($rules (scope:read "invoke.c.ownership"))
          ($wide (ct:replace-once $rules "Observe scoped" "Observe"))
          ($_body (ct:write (ct:file "loose.c") $body))
          ($_type (ct:write (ct:file "loose.c.ownership") $wide))
          (($loose $_obj) (scope:compile $cc "loose" (ct:file "loose.c")))
          ($_link (ct:refuse ((ct:cesta) "link-check" $visit $loose) "1 call disagrees"))
          ($_unguarded (scope:invalid $cc $body
                        (ct:replace-once $rules "(calls 0 Observe scoped)" "(calls 0 Observe scoped) (nullable 0)")
                        "requires a non-null callable"))
          ; A local with the same spelling is a different binding.
          ($_shadow (ct:write (ct:file "shadow.c")
                    (ct:replace-once $body "return (*step)(cursor);"
                       "if (cursor->stop) { int step = 0; int copy = step; return copy; } return step(cursor);")))
          ($_marks (ct:write (ct:file "shadow.c.ownership") $rules))
          ($_checked (scope:compile $cc "shadow" (ct:file "shadow.c")))
          ($escapes ("Observe kept = step; return kept(cursor);"
                     "Observe *slot = &step; return (*slot)(cursor);"
                     "struct Slot { Observe fn; }; struct Slot keep = {step}; return keep.fn(cursor);"
                     "static Observe later; later=step; return 0;"))
          ($bad (map-atom $escapes $use
                  (scope:invalid $cc (ct:replace-once $body "return (*step)(cursor);" $use) $rules "scoped callback")))
          ($_wrong (scope:invalid $cc (scope:read "visit.c")
                    (ct:replace-once (scope:read "visit.c.ownership") "Observe scoped" "Observe") "scoped callback"))
          ($_context (scope:invalid $cc
                (str:concat $body "\nCursor *escape(void) { Cursor c={0,0}; invoke(advance,&c); return &c; }\n")
                (ct:replace-once $rules "(check-unit)" "(check-unit) (function escape (returns-static))")
                "does not have static lifetime"))
          ($save (str:concat $body "\nObserve save(Observe step) { return step; }\n"))
          ($_static (scope:invalid $cc $save
                (ct:replace-once $rules "(check-unit)" "(check-unit) (function save (calls 0 Observe scoped) (returns-static))")
                "scoped callback"))
          ($_ret (scope:invalid $cc $save
                (ct:replace-once $rules "(check-unit)" "(check-unit) (function save (calls 0 Observe scoped) (returns-borrow 0))")
                "cannot borrow a scoped callback")))
     (ct:require (== ((size-atom $runs) (size-atom $bad)) (2 4)) (Incomplete $cc))))

(= (scope:suite)
   (let* (($_header (ct:write (ct:file "visit.h") (scope:read "visit.h")))
          ($protocol (+ (scope:protocol) (scope:nested)))
          ($runs (map-atom ("gcc" "clang") $cc (scope:run $cc)))
          ($_ok (ct:require (== ($protocol (size-atom $runs)) (15 2)) MissingScopeTests)))
     (Passed (format-args "Scoped callbacks passed 80 executions, {} protocol refusals and 20 interface refusals." ($protocol)))))
!(ct:check (collapse (scope:suite)))
