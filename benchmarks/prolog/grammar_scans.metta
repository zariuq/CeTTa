; A resident grammar call returns the original suffix. Each process
; warms the predicate before measuring CPU time and checks every call.
!(import! &self proc)
!(import! &self str)
!(import! &self system)

(= (scan:fail $problem)
   (let $message (system:write stderr (str:concat (repr $problem) "\n"))
     (system:exit 1)))

(= (scan:query $width $count)
   (let* (($size (repr $width))
          ($loops (repr $count)))
     (str:join ""
       ("use_module(library(dcg/basics)),Tail=[90,88],findall(32,between(1," $size
        ",_),Text,Tail),forall(between(1,768,_),(blanks(Text,T),T==Tail)),"
        "garbage_collect,statistics(cputime,A),forall(between(1," $loops
        ",_),(blanks(Text,T),T==Tail)),statistics(cputime,B),C is B-A,"
        "writeln(ok),writeln(C),halt."))))

(= (scan:measure $binary $engine ($width $count))
   (let* (($query (scan:query $width $count))
          ($command (if (== $engine swi)
                       ("swipl" "-q" "-f" "none" "-g" $query)
                       ($binary "--lang" "prolog" "--profile" "swi" "--query" $query))))
     (case (proc:run $command ())
       (((proc:result (proc:exited 0) proc:normal $result ""
            (proc:capture $bytes $bytes 0 0 proc:eof proc:eof (proc:input 0 0)))
          (case (str:split-whitespace $result)
            ((("ok" $text)
               (let* (($seconds (str:string->number $text))
                      ($row (scan-cpu-s $engine $width $count $seconds)))
                 (if (>= $seconds 0)
                   (system:write stdout (str:concat (repr $row) "\n"))
                   (scan:fail (bad-clock $text)))))
             ($other (scan:fail (bad-suffix $engine $other))))))
        ($other (scan:fail (run-failed $engine $other)))))))

(= (scan:series $binary $size)
   (foldl-atom (swi native native swi swi native) () $previous $engine
     (scan:measure $binary $engine $size)))

!(if (== (system:argc) 1)
   (let $binary (str:symbol->string (system:arg 0))
     (foldl-atom ((0 50000) (1 40000) (8 25000) (64 10000) (1024 1500))
       () $previous $size (scan:series $binary $size)))
   (scan:fail (usage native-binary)))
