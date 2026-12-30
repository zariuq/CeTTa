; A project generator with two outputs. The run counter is independent
; of both outputs so that a cache hit can be distinguished from a rebuild.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self proc)
!(import! &self (library list))

(= (emit:has $flag)
   (not (== (collapse (member $flag (system:args))) ())))

(= (emit:write $path $data)
   (case (fs:write $path $data)
     ((() true)
      ($_ (system:exit 2)))))

(= (emit:count $path)
   (if (== $path "") true
       (let $old (if (fs:exists $path) (str:string->number (fs:read-text $path)) 0)
         (emit:write $path (repr (+ $old 1))))))

(= (emit:main)
   (let* (($local (emit:has --local))
          ($_race (if (emit:has --slow) (proc:run ("sleep" "0.15") ()) true))
          ($counter (if $local "runs" (system:getenv-or-default "CESTA_TEST_COUNTER" "")))
          ($_run (emit:count $counter))
          ($value (str:trim (fs:read-text "value.txt")))
          ($_header (emit:write "gen/value.h" (format-args "#define VALUE {}\n" ($value)))))
     (if (emit:has --fail) (system:exit 1)
         (emit:write "gen/value.c"
           (str:concat "#include \"value.h\"\n"
             (if $local
               "#ifndef SPECIAL\n#error source flags missing\n#endif\nint value(void){return VALUE+SPECIAL;}\n"
               "int value(void){return VALUE+3;}\n"))))))
!(emit:main)
