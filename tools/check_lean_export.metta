; Checks a Lean 4.36–4.38 export, by a compiled definition of Lean's logic:
;
;   cetta --no-results --lang petta tools/check_lean_export.metta [OPTION...] PROGRAM FILE [NAME...]
;
; PROGRAM is the compiled definition. The verdict stands on one line (lean_session.metta says what
; its parts mean), and it is the exit status too:
;   0   all that the file declares is admitted
;   1   a declaration is refused, by the reader of the file or by the program
;   2   the policy declines an axiom, or a question is not decided: it met a limit, or its search ended without a proof and does not
;       show that there is none. Nothing is known about the file
;   3   there is no verdict: the file cannot be read to its end, or PROGRAM is no such program
; If the file is admitted, there is one more line for each NAME, with the axioms on which this
; constant rests. The options are
;   --progress   say which question comes next, by its number and the line of the file
;   --compact-input   index an immutable regular file before reading it
;                and release unused expression entries between declarations
;   --portable-core   additionally read pure dependent functions under a
;                well-formed unrecognized format label. No constants, axioms,
;                literals, inductives or release-specific rules in this fragment
;   --budget N   a question may take as much work as N says, before it has met the limit budget
;   --retry-budget N  cap a second search for all answers, within the question budget (0 disables it)
;                      also bounds the first admission attempt before a costly diagnostic
;   --policy NAME   open (default), standard or sealed. Each accepted axiom is listed.
;   --reader NAME   what reads the lines of the file, which are JSON texts: transform, a program of
;                the calculus that is made from their grammar, or parser, a parser that is made from it,
;                or json, the JSON library of cetta, which is the fastest. All of them find the same in a
;                file. Without this option it is transform
!(import! &self system)
!(import! &self str)
!(import! &self "../lib/lean_session.metta")
!(import! &self "../lib/lean_axioms.metta")
; The arguments behind the options, or wrong. The option --reader loads a library, which serves only
; the directives behind this one.
!(bind! &check-lean:arguments (new-state wrong))
!(bind! &check-lean:policy-set (new-state false))
(= (check-lean:options $arguments)
   (case $arguments
     (((cons --progress $more)
       (let $_shows (change-state! &lean-session:shows true) (check-lean:options $more)))
      ((cons --compact-input $more)
       (let $_index (change-state! &statement:index-input true) (check-lean:options $more)))
      ((cons --portable-core $more)
       (let $_core (change-state! &statement:portable-core true) (check-lean:options $more)))
      ((cons --budget (cons $n $more))
       (if (checker:option "--budget" (check-lean:text $n)) (check-lean:options $more) true))
      ((cons --retry-budget (cons $n $more))
       (if (checker:option "--retry-budget" (check-lean:text $n)) (check-lean:options $more) true))
      ((cons --policy (cons $profile $more))
       (if (get-state &check-lean:policy-set) true
           (if (lean-session:use-policy (check-lean:text $profile))
               (let $_chosen (change-state! &check-lean:policy-set true) (check-lean:options $more)) true)))
      ((cons --reader (cons $name $more))
       (if (lean-session:use-reader (check-lean:text $name)) (check-lean:options $more) true))
      ($_ (change-state! &check-lean:arguments $arguments)))))
(= (check-lean:main $arguments)
   (case $arguments
     (((cons $program (cons $file $names))
       (let* (($receiver (if (== $names ()) Session (Axioms Session)))
              ($definition (check-lean:text $program)) ($export (check-lean:text $file))
              ($checked (lean-session:check $receiver $definition $export))
              ($_said (check-lean:say $checked))
              ((Checked $verdict $_asked $_computed $_axioms $_aside) $checked)
              ($_rests (case $verdict (((Stated $_n) (check-lean:axioms $names)) ($_ true)))))
         (check-lean:status $verdict)))
      ($_ (check-lean:usage)))))
(= (check-lean:usage)
   (let $_said (system:write stderr
                 "arguments: [--progress] [--compact-input] [--portable-core] [--budget N] [--retry-budget N] [--reader NAME] [--policy NAME] PROGRAM FILE [NAME...]\n")
     3))
(= (check-lean:status $verdict)
   (case $verdict
     (((Stated $_n) 0)
      ((Refused $_n $_line $_why) 1)
      ((Undecided $_n $_line (NoAnswer $_sentence $_why)) 3)
      ((Undecided $_n $_line (NoProgram $_why)) 3)
      ((Undecided $_n $_line (NoFile $_file $_why)) 3)
      ((Undecided $_n $_line $_why) 2)
      ((Declined $_n $_line (AxiomPolicy $_name)) 2)
      ($_ 3))))
(= (check-lean:axioms $names)
   (case $names
     ((() true)
      ((cons $name $more)
       (let* (($text (check-lean:text $name)) ($rests (axioms:of $text)) ($_said (check-lean:say $rests)))
         (check-lean:axioms $more))))))
; What is said takes one line, whatever the names of the file are.
(= (check-lean:say $atom)
   (let $line (checker:line $atom) (system:write stdout (str:concat $line "\n"))))
; An argument is a symbol.
(= (check-lean:text $argument) (str:concat $argument ""))
!(lean-session:use-reader "transform")
!(check-lean:options (system:args))
!(let $status (check-lean:main (get-state &check-lean:arguments)) (system:exit $status))
!(system:exit 3)
