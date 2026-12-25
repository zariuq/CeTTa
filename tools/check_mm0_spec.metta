; Checks that proof files of Metamath Zero (.mmu) prove what specification files (.mm0) say, by a compiled definition of
; MM0's logic:
;
;   cetta --no-results --lang petta tools/check_mm0_spec.metta [--budget N] PROGRAM [SPECIFICATION PROOFS]...
;
; PROGRAM is the compiled definition, langdef/mm0/MM0Logic.module (theory MM0) as a program of Transform. For each pair
; of files there is one line with the verdict (lib/mm0_spec_session.metta says what its parts mean). The exit status is
; that of the worst line:
;   0   the proof file proves the specification
;   1   something is wrong: in the specification, in the proof file, or they do not agree
;   2   nothing is known: a proof was left undecided or met a limit, or something was not read here
;   3   there is no verdict: PROGRAM is not MM0's logic, a file cannot be read, or the arguments are wrong
; With --budget N a proof or operation may take as much work as N says.
!(import! &self "../lib/mm0_spec_session.metta")
(= (check-mm0-spec:main $arguments)
   (case $arguments
     (((cons "--budget" (cons $n $more))
       (if (checker:option "--budget" $n) (check-mm0-spec:main $more) (check-mm0-spec:usage)))
      ((cons $program (cons $specification (cons $proofs $more)))
       (if (== (% (size-atom $more) 2) 0) (check-mm0-spec:pairs $program (cdr-atom $arguments) 0) (check-mm0-spec:usage)))
      ($_ (check-mm0-spec:usage)))))
(= (check-mm0-spec:usage) (checker:usage "arguments: [--budget N] PROGRAM [SPECIFICATION PROOFS]..."))
(= (check-mm0-spec:pairs $program $files $worst)
   (case $files
     ((() $worst)
      ((cons $specification (cons $proofs $more))
       (let* (($checked (checker:check-by (mm0-spec:check $program) $specification $proofs))
              ($status (checker:status $checked))
              ($line (checker:line (($specification $proofs) $checked))) ($_said (system:write stdout (str:concat $line "\n"))))
         (check-mm0-spec:pairs $program $more (if (> $status $worst) $status $worst)))))))
!(let $arguments (map-atom (system:args) $a (checker:text $a))
   (case (collapse (catch (check-mm0-spec:main $arguments)))
     (((cons $status ()) (system:exit $status)) ($_ (system:exit 3)))))
