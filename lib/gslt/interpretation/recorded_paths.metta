; Histories of a step-one path request. Keep the whole typed query and
; its HO continuations. A single extra atom records the firings. Two
; rules reaching identical values therefore still yield two histories.
; The reader consumes a supplied word without consulting its reported
; result. Only the receiver's own answer can complete the replay.

(= (history:clause $prefix $index $form)
   (let* (($fields (image:fields $form))
          (($name $body) (decons-atom $fields))
          ($line (str:join " " (map-atom $body $part (image:raw $part))))
          ($label (image:raw $name))
          ($word (gslt:format "${}word" $prefix))
          ($skip (gslt:format "${}skip" $prefix))
          ($log (str:concat $prefix "log"))
          ($event (gslt:format "(fired {} {} {})" $index $label $word))
          ($write (gslt:format "(transform {} {} (take ({} {} {})) (make ({} {} {})))"
                    $label $line $log $word $skip $log $event $skip))
          ($read (gslt:format "(transform {} {} (take ({} {})) (make ({} {})))"
                    $label $line $log $event $log $word)))
     (Moves $write $read)))

(= (history:clauses $prefix $i LNil) (Texts LNil LNil))
(= (history:clauses $prefix $i (LCons $form $more))
   (let* (($rule (== (image:head $form) transform))
          ($next (if $rule (+ $i 1) $i))
          ((Texts $writers $readers) (history:clauses $prefix $next $more))
          ((Moves $write $read) (if $rule (history:clause $prefix $i $form)
                                  (let $raw (image:raw $form) (Moves $raw $raw)))))
     (Texts (LCons $write $writers) (LCons $read $readers))))

; A blocked history contains both its events and its visited vertices.
; A failed search is conclusive only if the underlying graph is exhausted.
(= (history:compile $program)
   (let* (($prefix (image:unused $program "history_"))
          ($tag (str:concat $prefix "var_"))
          ($forms (gslt:tuple-list (image:read $program $tag)))
          ((Texts $writing $reading) (history:clauses $prefix 0 $forms))
          ($log (str:concat $prefix "log"))
          ($ask (str:concat $prefix "candidate"))
          ($store (gslt:format "(transform \"{}emit\" (take (answer $x) ({} $w $s)) (make ({} (history $w $x) $s)))" $prefix $log $ask))
          ($skip (gslt:format "(transform \"{}skip\" (take ({} $x (except $p $ps))) (check (/= $x $p)) (make ({} $x $ps)))" $prefix $ask $ask))
          ($end (gslt:format "(transform \"{}done\" (take ({} $x nil)) (make (answer $x)))" $prefix $ask))
          ($close (gslt:format "(transform \"{}checked\" (take (answer $x) ({} nil)) (make (answer $x)))" $prefix $log))
          ($writes (str:join "\n" (gslt:list-to-tuple $writing)))
          ($reads (str:join "\n" (gslt:list-to-tuple $reading)))
          ($write (gslt:format "{}\n{}\n{}\n{}\n" $writes $store $skip $end))
          ($read (gslt:format "{}\n{}\n" $reads $close)))
     (Histories $log (image:replace $write $tag "$") (image:replace $read $tag "$"))))

(= (history:discover (Histories $log $write $_) $excluded)
   (gslt:format "{}({} nil {})\n" $write $log $excluded))
(= (history:verify (Histories $log $_ $read) $forward)
   (gslt:format "{}({} {})\n" $read $log $forward))
