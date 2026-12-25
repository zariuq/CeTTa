; Runs a command that checks files, for the tests of these commands. A test gets two arguments, the
; compiled definition and the cetta that runs the command.
;   (command TOOL ARGUMENTS)     (STATUS LINES): the exit status of TOOL and what it prints. The word
;                                PROGRAM in ARGUMENTS stands for the compiled definition
;   (statuses TOOL TABLE)        (N WRONG): N rows of a table came out as they say, and those that did
;                                not. A row is (WHAT STATUS ARGUMENTS)
;   (command-on TOOL FILE TEXT ARGUMENTS)   the status, where FILE in ARGUMENTS is a file with this text
!(import! &self fs)
!(import! &self str)
!(import! &self proc)
!(import! &self system)
!(bind! &commands:program (new-state none))
!(bind! &commands:cetta (new-state none))
!(let* (((cons $first (cons $second ())) (system:args)) ($program (str:concat $first "")) ($cetta (str:concat $second ""))
        ($_program (change-state! &commands:program $program)))
   (change-state! &commands:cetta $cetta))
(= (command $tool $arguments)
   (let* (($program (get-state &commands:program)) ($cetta (get-state &commands:cetta))
          ($given (map-atom $arguments $x (if (== $x PROGRAM) $program $x)))
          ($path (str:join "/" ((system:runtime-root) "tools" $tool)))
          ($all (append ($cetta "--no-results" "--lang" "petta" $path) $given))
          ((proc:result (proc:exited $status) $_cause $printed $_errors $_capture) (proc:run $all ()))
          ($lines (str:split "\n" $printed)))
     ($status $lines)))
(= (statuses $tool $table)
   (let* (($wrong (collapse (let* ((($what $status $arguments) (superpose $table)) (($is $_lines) (command $tool $arguments)))
                              (if (== $is $status) (empty) ($what $is)))))
          ($n (- (size-atom $table) (size-atom $wrong))))
     ($n $wrong)))
(= (command-on $tool $name $text $arguments)
   (let* (($file (str:join "/" ((system:runtime-root) "runtime" $name))) ($_written (fs:write $file $text))
          ($given (map-atom $arguments $x (if (== $x FILE) $file $x))) (($status $_lines) (command $tool $given))
          ($_removed (fs:remove $file)))
     $status))
