; Checks that proof files of Metamath Zero (.mmu) prove what specification files (.mm0) say, by a compiled definition of
; MM0's logic:
;
;   cetta --no-results --lang petta tools/check_mm0_spec.metta [OPTION...] PROGRAM SPECIFICATION PROOFS [SPECIFICATION PROOFS]...
;
; PROGRAM is the compiled definition, langdef/mm0/MM0Logic.module (theory MM0) as a program of Transform. For each pair
; of files there is one line with the verdict (lib/mm0_spec_session.metta says what its parts mean). The exit status is
; that of the worst line. For an accepted pair, output string directives
; add (output-bytes ((BYTE ...) ...)) to the verdict in declaration order.
;   0   the proof file proves the specification
;   1   something is wrong: in the specification, in the proof file, or they do not agree
;   2   nothing is known: a proof was left undecided or met a limit, or something was not read here
;   3   there is no verdict: PROGRAM is not MM0's logic, a file cannot be read, or the arguments are wrong
; The options are
;   --budget N     a proof or operation may take as much work as N says
;   --retry-budget N  cap a second search for all answers, within the question budget (0 disables it)
;   --reader NAME  what reads the files: transform, two programs of the calculus that are made from their grammars, or
;                  parser, two parsers that are made from them. Without this option it is transform
!(import! &self "../lib/mm0_spec_session.metta")
(= (checker:option "--reader" $name) (checker:use-reader $name))
!(checker:use-reader "transform")
!(checker:options)
(= (check-mm0-spec:main $arguments)
   (case $arguments
     (((cons $program (cons $specification (cons $proofs $more)))
       (if (== (% (size-atom $more) 2) 0) (check-mm0-spec:pairs $program (cdr-atom $arguments) 0) (check-mm0-spec:usage)))
      ($_ (check-mm0-spec:usage)))))
(= (check-mm0-spec:usage) (checker:usage "arguments: [--budget N] [--retry-budget N] [--reader NAME] PROGRAM SPECIFICATION PROOFS [SPECIFICATION PROOFS]..."))
(= (check-mm0-spec:pairs $program $files $worst)
   (case $files
     ((() $worst)
      ((cons $specification (cons $proofs $more))
       (let* (($checked (checker:check-by (mm0-spec:check $program) $specification $proofs))
              ($status (checker:status $checked))
              ($line (checker:line (($specification $proofs) $checked))) ($_said (system:write stdout (str:concat $line "\n"))))
         (check-mm0-spec:pairs $program $more (if (> $status $worst) $status $worst)))))))
!(case (collapse (catch (check-mm0-spec:main (get-state &checker:arguments))))
   (((cons $status ()) (system:exit $status)) ($_ (system:exit 3))))
