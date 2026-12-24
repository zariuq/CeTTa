; Checks Dedukti files by a compiled definition of Dedukti's logic:
;
;   cetta --no-results --lang petta tools/check_dedukti.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/dedukti/DeduktiComputation.module as a program of
; Transform. For each FILE there is one line with the verdict (lib/dk_session.metta says what its
; parts mean). The exit status is that of the worst line:
;   0   all entries of the files are right
;   1   an entry is refused, by the reader or by the program
;   2   a question met a limit, or a file has something that is not read here: nothing is known
;   3   there is no verdict: PROGRAM is no such program, or the arguments are wrong
; The options are
;   --folder DIR   where the modules are that a file requires, beside its own folder
;   --budget N     a question may take as much work as N says
!(import! &self system)
!(import! &self str)
!(import! &self "../lib/dk_session.metta")
(= (check-dk:main $arguments)
   (case $arguments
     (((cons --folder (cons $folder $more))
       (let* (($text (check-dk:text $folder)) ($path (if (str:ends-with $text "/") $text (str:concat $text "/")))
              ($folders (get-state &dk-session:folders)) ($all (append $folders ($path)))
              ($_kept (change-state! &dk-session:folders $all)))
         (check-dk:main $more)))
      ((cons --budget (cons $n $more))
       (case (str:string->number (check-dk:text $n))
         (((Error $_call $_why) (check-dk:usage))
          ($budget (let $_kept (change-state! &dk-session:budget $budget) (check-dk:main $more))))))
      ((cons $program (cons $file $more)) (check-dk:files (check-dk:text $program) (cons $file $more) 0))
      ($_ (check-dk:usage)))))
(= (check-dk:usage) (let $_said (println! "arguments: [--folder DIR] [--budget N] PROGRAM FILE...") 3))
(= (check-dk:files $program $files $status)
   (case $files
     ((() $status)
      ((cons $file $more)
       (let* (($path (check-dk:text $file)) ($checked (dk-session:check $program $path))
              ($_said (println! ($path $checked)))
              ((Checked $verdict $_asked) $checked) ($this (check-dk:status $verdict))
              ($worst (if (> $this $status) $this $status)))
         (check-dk:files $program $more $worst))))))
(= (check-dk:status $verdict)
   (case $verdict
     (((Accepted $_n) 0) ((Refused $_m $_i $_why) 1) ((Limit $_m $_i $_name) 2) ((NotRead $_m $_i $_what) 2) ($_ 3))))
; An argument is a symbol.
(= (check-dk:text $argument) (str:concat $argument ""))
!(let $status (check-dk:main (system:args)) (system:exit $status))
!(system:exit 3)
