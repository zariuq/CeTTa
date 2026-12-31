; Exercise the four real shared-reader schedules in host.c, including
; wake registration, repeated readers and an intentionally dishonest hook.
!(import! &self "protocol_test.metta")
!(ct:begin "call-once")

(= (once:exercise $mode $san)
   (let* ((($cc $checked) $mode)
          ($exe (ct:file "call-once"))
          ($_build (pt:build $cc $checked $san (ct:source "tests/protocol_call_once/host.c") $exe))
          ($opts ((cwd (ct:work))))
          ($_honest (ct:run-options ($exe) $opts 0))
          ($_dishonest (ct:run-options ($exe "dishonest") $opts (if (== $checked "1") 83 0))))
     512))

(= (once:controls $name $source)
   (let* (($perform (pt:get $source (6 1 3 2)))
          ($_call (ct:require (== (list:take 2 $perform) (Call perform)) $perform))
          ($park (pt:get $source (6 1 3 3 3)))
          ($_park (ct:require (== (list:take 2 $park) (Call park)) $park))
          ($stale (pt:add $source (3 5) (Invalidates wake_registered)))
          ($again (Call perform (Return answered) (Return resource_failure)))
          ($repeat (Call park (Return suspended) (Return suspended)))
          ($cases (("no-wake" (pt:set $source (6 1) (Return suspended)))
                   ("no-result" (pt:set $source (6 1) (Return answered)))
                   ("repeated-effect-2" (pt:set $source (6 1 3 2 2) $again))
                   ("repeated-effect-3" (pt:set $source (6 1 3 2 3) $again))
                   ("invalidated-wake" (pt:set $stale (6 1 3 3 3 2) $repeat)))))
     (foldl-atom $cases 0 $n $entry
       (let* ((($label $bad) $entry)
              ($_refusal (ct:refuse (pt:mutant $name $label $source $bad) "unestablished")))
         (+ $n 1)))))

(= (once:test)
   (let* ((($name $source) (pt:declaration "CallOnce"))
          ($_export (pt:export (pt:source "CallOnce") (ct:file "once.h")))
          ($count (foldl-atom (pt:modes) 0 $n $mode
                     (+ $n (+ (once:exercise $mode false) (once:exercise $mode true)))))
          ($refused (once:controls $name $source))
          ($_total (ct:require (== ($count $refused) (4096 5)) (Coverage $count $refused)))
          ($_record (ct:summary "protocol-call-once-summary.json"
             (JsonObject ((JsonPair "scenarios" $count) (JsonPair "refusals" $refused)
                          (JsonPair "dishonest_hook_controls" 8))))))
     (Passed "CallOnce passed 4096 shared-reader scenarios, 5 refusals and 8 dishonest-hook checks.")))
!(ct:check (collapse (once:test)))
