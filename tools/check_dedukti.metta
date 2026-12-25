; Checks Dedukti files by a compiled definition of Dedukti's logic:
;
;   cetta --no-results --lang petta tools/check_dedukti.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/dedukti/DeduktiComputation.module as a program of
; Transform. For each FILE there is one line with the verdict (lib/dk_session.metta says what its
; parts mean). The exit status is that of the worst line:
;   0   all entries of the files are right
;   1   an entry is wrong: it is refused, by the reader or by the program
;   2   nothing is known: a question was left undecided or met a limit, or a file has something that is
;       not read here, or a module that is not found
;   3   there is no verdict: PROGRAM is no such program, a FILE cannot be read, or the arguments are wrong
; The options are
;   --folder DIR   where the modules are that a file requires, beside its own folder
;   --budget N     a question may take as much work as N says
!(import! &self "../lib/dk_session.metta")
(= (checker:option "--folder" $folder)
   (let* (($path (if (str:ends-with $folder "/") $folder (str:concat $folder "/")))
          ($folders (get-state &dk-session:folders)) ($all (append $folders ($path)))
          ($_kept (change-state! &dk-session:folders $all)))
     true))
!(checker:run "arguments: [--folder DIR] [--budget N] PROGRAM FILE..." dk-session:check)
