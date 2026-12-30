; Exercise the exported resource protocols and challenge their obligations.
; This suite checks the native plans, independently of kernel admission.
!(import! &self "protocol_test.metta")
!(ct:begin "bound-resources")

(= (bound:source) (pt:source "BoundCurrent"))
(= (bound:host) (ct:source "tests/protocol_bound_resources/host.c"))

(= (bound:runtime ($cc $checked) $san)
   (let* (($exe (ct:file "exercise"))
          ($flags (append (pt:flags) ("-O2" (str:concat "-DCHECKED=" $checked) "-I" (ct:work))))
          ($extra (if $san ("-fsanitize=address,undefined" "-fno-sanitize-recover=all" "-fno-pie" "-no-pie") ()))
          ($argv (cons-atom $cc (append $flags (append $extra ((bound:host) "-o" $exe)))))
          ($_build (ct:run $argv 0))
          ($_run (ct:run-options ($exe) ((cwd (ct:work))) 0))
          ($_remove (ct:require (== (fs:remove $exe) ()) (RemoveExecutable $exe))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "checked" (str:string->number $checked))
                  (JsonPair "sanitized" $san) (JsonPair "scenarios" 34)))))

; Read every equation and reconstruct the source side of each plan. An
; emitted plan that forgot a Writes, Own or Depends would change this list.
(= (bound:authored)
   (let* (($tail (car-atom (reverse (str:split "{" (ct:read (bound:source))))))
          ($parts (str:split ";" $tail)))
     (map-atom (list:take (- (size-atom $parts) 1) $parts) $eq
       (let* ((($head $body) (str:split "==" $eq))
              (($name) (sread (str:trim $head))))
         ($name (sread (str:trim $body)))))))
(= (bound:recover $plan)
   (let* (($_version (ct:require (== (car-atom $plan) cesta-protocol-plan/2) UnknownProtocolPlan))
          ($name (index-atom $plan 1))
          ($base (list:take 5 (list:drop 2 $plan)))
          ($metadata (filter-atom (list:drop 9 $plan) $row
                       (ct:member (car-atom $row) (Instances Dependencies ExitRequires))))
          (($tag $checks $_target) (index-atom $plan 8))
          ($_section (ct:require (== $tag Instrumentation) (MissingChecks $name)))
          ($data (append (Protocol "cesta-protocol/2") (append $base (append $metadata ($checks))))))
     ($name $data)))
(= (bound:plans $path)
   (let* (($records (sread (str:join "" ("(" (ct:read $path) ")"))))
          ($sources (map-atom $records $record (bound:recover $record)))
          ($_count (ct:require (== (size-atom $sources) 3) MissingPlan))
          ($_same (ct:require (== $sources (bound:authored)) ChangedProtocolData)))
      $sources))

(= (bound:skip-refresh $p)
   (let* (($path (6 1 2 2))
          ((Call refresh $yes $_no) (pt:get $p $path)))
      (pt:set $p $path $yes)))
(= (bound:refusals $name $p)
   (let* (($_reads (ct:require (== (pt:get $p (3 1 7 0)) Reads) MissingReads))
          ($checks (pt:get $p (10)))
          ($facts (filter-atom (cdr-atom $checks) $row (not (== (car-atom $row) Own))))
          ($dependencies (pt:get $p (8)))
          ($controls
            (("stale" (bound:skip-refresh $p) "unestablished")
             ("unknown-instance" (pt:add $p (3 1 7) absent) "undeclared resource instance")
             ("missing-owner-check" (pt:set $p (10) (cons-atom Checks $facts)) "BoundOwner")
             ("duplicate-dependency" (pt:add $p (8) (index-atom $dependencies 1)) "duplicate dependency"))))
     (foldl-atom $controls 0 $n $entry
       (let* ((($label $bad $needle) $entry)
              ($_refusal (ct:refuse (pt:mutant $name $label $p $bad) $needle)))
         (+ $n 1)))))

; A deliberately false absence of writes hides a stale read from the
; static checker. The checked runtime must stop at the currentness guard
; before the host's own assertion in bound_publish.
(= (bound:dishonest $name $p)
   (let* (($hook (pt:get $p (3 2)))
          ($_check (ct:require (and (== (index-atom $hook 1) mutate) (== (index-atom $hook 7) (Writes store)))
                               MissingMutation))
          ($bad (bound:skip-refresh (pt:set $p (3 2) (list:take 7 $hook))))
          ($path (pt:write "dishonest" $name $bad))
          ($_export (pt:export $path (ct:file "dishonest.h")))
          ($host (ct:replace-once (ct:read (bound:host)) "#include \"bound.h\"" "#include \"dishonest.h\""))
          ($without-claim (ct:replace-once $host " if(bound_claim_run(&claim)!=bound_claim_run_done||claim.owned)return 5;" ""))
          ($single (ct:replace-once $without-claim " if(bound_resume_run(&claim)!=bound_resume_run_done||claim.owned)return 6;" ""))
          ($src (ct:file "dishonest.c")) ($exe (ct:file "dishonest"))
          ($_write (ct:write $src $single))
          ($_build (ct:run ("gcc" "-std=c11" "-O2" "-DCHECKED=1" "-I" (ct:work) $src "-o" $exe) 0))
          ($reply (proc:run ($exe) ((cwd (ct:work))))))
     (case $reply
       (((proc:result (proc:signaled $signal) proc:normal $_out $err
           (proc:capture $oc $oc $ec $ec proc:eof proc:eof (proc:input 0 0)))
          (ct:require (and (== $signal (proc:abort-signal)) (ct:contains $err "fact current must be true"))
                      (ExpectedCurrentnessGuard $reply)))
        ($_ (ct:fail (MissingAbort $reply)))))))

(= (bound:test)
   (let* (($plan (ct:file "bound.plan"))
          ($_export (ct:run ((ct:cesta) "protocol" "export" (bound:source) "Protocols"
                           "-o" (ct:file "bound.h") "--plan" $plan) 0))
          ($sources (bound:plans $plan))
          (($id $p) (car-atom $sources)) ($name (str:symbol->string $id))
          ($refused (bound:refusals $name $p))
          ($_bad (bound:dishonest $name $p))
          ($rows (foldl-atom (pt:modes) () $runs $mode
                   (append $runs (map-atom (false true) $san (bound:runtime $mode $san)))))
          ($_count (ct:require (== ($refused (size-atom $rows)) (4 8)) IncompleteBoundTests))
          ($_save (ct:summary "protocol-bound-resources/native.json"
                     (JsonObject ((JsonPair "runtime" (JsonArray $rows)) (JsonPair "plans" (size-atom $sources))
                                  (JsonPair "static_refusals" $refused) (JsonPair "dishonest_controls" 1)
                                  (JsonPair "compiler_sha256" (ct:sha256 (ct:cesta)))
                                  (JsonPair "plan_sha256" (ct:sha256 $plan)))))))
     (Passed "Bound protocols preserved 3 source equations and passed 272 scenarios, 4 static refusals and a checked stale-read refusal.")))
!(ct:check (collapse (bound:test)))
