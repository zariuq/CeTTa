; Run from CeTTa's root with the Cesta executable, the Lean toolchain and
; the built frontend. Render the real interface and mutate one premise at a time.
!(import! &self "cesta_test.metta")
!(ct:begin "lean-host")

(= (lh:package $name) (ct:source (str:concat "packages/lean/" $name)))
(= (lh:host $name) (str:concat "native/lean/frontend/" $name))
(= (lh:include $tc)
   ("-I" (lh:package "") "-I" (str:concat $tc "/include") "-DKERNEL_VERSION=\"checked\""))

(= (lh:change $argv $source $decl ($where $from $to $why))
   (let* (($_host (ct:write (ct:file "host.c")
                    (if (== $where code) (ct:replace-once $source $from $to) $source)))
          ($_decl (ct:write (ct:file "host.c.ownership")
                    (if (== $where rules) (ct:replace-once $decl $from $to) $decl)))
          ($_refused (ct:refuse $argv $why)))
     1))

(= (lh:check $tc $cc)
   (let* (($source (ct:read (lh:host "host.c")))
          ($rules (ct:read (lh:package "examples/host.c.ownership")))
          ($cmd (append ((ct:cesta) "cc" "--cc" $cc "-std=gnu11" "-O2" "-fPIC") (lh:include $tc)))
          ($argv (append $cmd ("-fsyntax-only" (ct:file "host.c"))))
          ($_real (ct:write (ct:file "host.c") $source))
          ($_decl (ct:write (ct:file "host.c.ownership") $rules))
          ($_good (ct:run $argv 0))
          ($both ((rules "(initializes 5)" "(initializes 2)" "initializes requires")
                 (rules "(calls 2 CettaStop scoped)" "(calls 3 CettaStop scoped)" "calls requires")
                 (code "cetta_kernel_enter(b_lean_obj_arg cancel)" "cetta_kernel_enter(lean_obj_arg cancel)"
                       "two declarations state its ownership differently")
                 (code "lean_inc(decl);" "" "decl is only borrowed")
                 (code "lean_inc(cancel);" "" "cancel is only borrowed")
                 (code "lean_inc(t);" "" "t is only borrowed")
                 (code "lean_inc(t);\n        cetta_gate_install" "cetta_gate_install" "t is only borrowed")
                 (code "lean_dec(old);" "" "not released or handed on")
                 (code "lean_dec(old);" "lean_dec(old); lean_dec(old);" "moved value: old")))
          ; Clang reads the type of the assumption. It never acquires the share.
          ($bad (if (== $cc "clang")
                 (append $both ((code "lean_inc(decl);" "__builtin_assume((lean_inc(decl), 1));" "decl is only borrowed")
                                (code "lean_inc(decl);" "__builtin_assume(); lean_inc(decl);" "too few arguments")))
                 $both)))
     (foldl-atom $bad 0 $n $mutation (+ $n (lh:change $argv $source $rules $mutation)))))

(= (lh:runtime $tc $cc $mode)
   (let* (($flags (append ($cc "-std=gnu11" "-O2" "-Wall" "-Wextra" "-Werror" "-Wno-unused-parameter"
                           "-D_GNU_SOURCE" "-ffunction-sections" "-fdata-sections" $mode
                           "-I." "-Isrc" "-Inative" "-Inative/tcalc" "-I" (ct:work)) (lh:include $tc)))
          ($obj (ct:file "host.o"))
          ($exe (ct:file "probe"))
          ($lib (str:concat $tc "/lib/lean"))
          ($_host (ct:run (append $flags ("-Dmain=cetta_host_main" "-c" (lh:host "host.c") "-o" $obj)) 0))
          ($_link (ct:run (append $flags ("tests/lean/frontend/borrowed.c" $obj (lh:host "gate.c")
                      (lh:host "judge.c") "-Wl,--wrap=abort,--wrap=pthread_mutex_timedlock,--gc-sections"
                      "-pthread" "-L" $lib (str:concat "-Wl,-rpath," $lib) "-lleanshared" "-o" $exe)) 0))
          ($ok (ct:clean-run ($exe)))
          ($_good (ct:require (== (str:trim $ok) "Scoped polling and release passed") (Runtime $ok)))
          ($bad (map-atom ("double-leave" "leave-during-read" "late-poll"
                           "discard-without-entry" "discard-during-read") $bad
                  (ct:run ($exe $bad) 71))))
     (ct:require (== (size-atom $bad) 5) MissingInvalidRuns)))

; Link the same reader as the frontend. The worker starts only after
; observing a poll, or fails to start and the caller must read inline.
(= (lh:worker $tc $dir)
   (let* (($lib (str:concat $tc "/lib/lean"))
          ($exe (ct:file "worker"))
          ($flags (append ("gcc" "-std=gnu11" "-O2" "-Wall" "-Wextra" "-Werror"
                          "-Wno-unused-parameter" "-D_GNU_SOURCE") (lh:include $tc)))
          ($_link (ct:run (append $flags ("tests/lean/frontend/worker.c"
                         (str:concat $dir "/kernel.o") (str:concat $dir "/gate.o")
                         "-Wl,--wrap=pthread_create,--wrap=pthread_cond_timedwait" "-pthread"
                         "-L" $lib (str:concat "-Wl,-rpath," $lib) "-lleanshared" "-lm" "-lgmp" "-o" $exe)) 0))
          ($message (ct:clean-run ($exe))))
     (ct:require (== (str:trim $message) "Inline, polled and uninterrupted reads passed") (Worker $message))))

(= (lh:frontend $lean $name $status)
   (let* (($before (filter-atom (system:environ) $item
                    (let $name (car-atom $item)
                      (not (or (str:starts-with $name "CETTA_KERNEL_")
                               (ct:member $name ("LEAN_PATH" "LEAN_SRC_PATH" "LEAN_SYSROOT")))))))
          ($env (union-atom (("CETTA_KERNEL_REPORT" "1") ("CETTA_KERNEL_COMPARE" "1")
                             ("CETTA_KERNEL_REFEREE" "1")) $before))
          (($out $err) (ct:run-options ($lean $name) ((cwd "tests/lean/frontend") (env $env)) $status))
          ($text (str:concat $out $err))
          ($_ran (ct:require (and (ct:contains $text "kernel: asked ") (not (ct:contains $text "kernel: asked 0,")))
                             (NoJudgments $text)))
          ($_agree (ct:require (ct:contains $text "only this one refuses 0, only Lean's refuses 0")
                               (Disagreement $text))))
     (ct:require (if (== $status 0) (ct:contains $text "refused 0, undecided 0")
                  (and (ct:contains $text "refused 1, undecided 0") (ct:contains $text "Wrong.lean:10:")))
                 (Verdict $text))))

(= (lh:suite)
   (let* (($tc (fs:canonical-path (str:concat (system:arg 1) "")))
          ($dir (fs:canonical-path (str:concat (system:arg 2) "")))
          ($lean (str:concat $dir "/toolchain/bin/lean"))
          ($_gen (ct:run ((ct:cesta) "protocol" "export" (ct:source "protocols/ScopedCall.module")
                          "Protocols" "-o" (ct:file "scoped_call.h")) 0))
          ($refused (foldl-atom ("gcc" "clang") 0 $n $cc (+ $n (lh:check $tc $cc))))
          ($runs (foldl-atom ("gcc" "clang") 0 $n $cc
                   (+ $n (size-atom (map-atom ("-Dce_scoped_call_CHECKED=0" "-Dce_scoped_call_CHECKED=1")
                              $mode (lh:runtime $tc $cc $mode))))))
          ($_workers (lh:worker $tc $dir))
          ($_good (lh:frontend $lean "Accepted.lean" 0))
          ($_bad (lh:frontend $lean "Wrong.lean" 1))
          ($_count (ct:require (== ($refused $runs) (20 4)) IncompleteLeanHostTests)))
     (Passed "Lean host passed 20 interface refusals, four native runs, 20 invalid lifetimes, three worker paths and both declaration files.")))
!(ct:check (collapse (lh:suite)))
