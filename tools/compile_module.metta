; Compiles a theory of a module to a program of the Transform calculus:
;
;   cetta --no-results --lang petta tools/compile_module.metta PROGRAM MODULE THEORY [STRATEGY|--inferences|--proofs]
;   cetta --no-results --lang petta tools/compile_module.metta PROGRAM MODULE THEORY --strategy-from BASE OWNER STRATEGY
;   cetta --no-results --lang petta tools/compile_module.metta PROGRAM MODULE THEORY --outcomes INITIAL [WORKERS]
;
; The default target consumes goals and their quoted continuations. Use
; --inferences for the declarations read by the judgment and proof services.
; --proofs makes a firing program that reconstructs statements from proof terms.
; With a STRATEGY, the name of a block of the theory, the judgments
; are asked as this block says, and a premise is answered by what the module computes for it. An inference
; with a premise that nothing computes is then left out, and named.
; --outcomes reads a closed initial bag in the module's term syntax. It asks
; Transform for final outcomes with a checked schedule and writes the same
; runnable program. The search report shows whether exploration finished.
; The exit status is 0 if PROGRAM is written, 1 if the module is refused, 2 if PROGRAM cannot be written,
; and 3 for other arguments than these.
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self "../lib/tcalc_gslt_computed.metta")
(= (compile-module:main $arguments)
   (case $arguments
     (((cons $program (cons $module (cons $theory ())))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-firings (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons --proofs ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-with-proofs (compile-module:text $module) (compile-module:text $theory) LNil Firings)))
      ((cons $program (cons $module (cons $theory (cons --inferences ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-transform (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons --outcomes $rest))))
       (case $rest
         (((cons $initial ()) (compile-module:run $program $module $theory $initial 1))
          ((cons $initial (cons $workers ()))
           (let $digits (compile-module:text $workers)
             (if (and (not (== $digits "")) (str:is-all-in digit $digits))
                 (let $n (str:string->number $digits)
                   (if (and (> $n 0) (<= $n 4294967295))
                       (compile-module:run $program $module $theory $initial $n)
                       (compile-module:usage)))
                 (compile-module:usage))))
          ($_ (compile-module:usage)))))
      ((cons $program (cons $module (cons $theory (cons --strategy-from (cons $base (cons $owner (cons $strategy ())))))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-using (compile-module:text $module) (compile-module:text $theory) LNil
           (compile-module:text $base) (compile-module:text $owner) (compile-module:text $strategy))))
      ((cons $program (cons $module (cons $theory (cons $strategy ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-computing (compile-module:text $module) (compile-module:text $theory) LNil
           (compile-module:text $strategy))))
      ($_ (compile-module:usage)))))
(= (compile-module:usage)
   (let $_said (println! "PROGRAM MODULE THEORY [STRATEGY | --strategy-from BASE OWNER STRATEGY | --inferences | --proofs | --outcomes INITIAL [WORKERS]]") 3))
(= (compile-module:run $program $module $theory $initial $workers)
   (case (fs:read-text (compile-module:text $initial))
     (((Error $_call $why) (let $_said (println! (Error $initial $why)) 1))
      ($seed
       (case (gslt:compile-outcomes (compile-module:text $module) (compile-module:text $theory) LNil $seed)
         (((Compiled $rules $frames $text)
           (case (tcalc:planned-outcomes $text "" $workers)
             (((Error $_request $why) (let $_said (println! (Error $module $why)) 1))
              ($answers
               (let $status (compile-module:write (compile-module:text $program) (Compiled $rules $frames $text))
                 (if (== $status 0) (let $_said (println! $answers) 0) $status))))))
          ($bad (let $_said (println! $bad) 1))))))))
(= (compile-module:write $program $compiled)
   (case $compiled
     (((Compiled $_rules $_frames $text) (compile-module:written $program (fs:write $program $text)))
      ((Compiled $_rules $_frames $text $left)
       (let $_said (compile-module:name-left $left)
         (compile-module:written $program (fs:write $program $text))))
      ($refused (let $_said (println! $refused) 1)))))
(= (compile-module:written $program $done)
   (case $done
     (((Error $_call $why) (let $_said (println! (Error $program $why)) 2))
      ($_ 0))))
(= (compile-module:name-left $left)
   (case $left
     (((LCons ($name $_why) $more)
       (let $_said (println! ($name is left out: nothing computes one of its premises))
         (compile-module:name-left $more)))
      (LNil true))))
; An argument is a symbol.
(= (compile-module:text $argument) (str:concat $argument ""))
!(let $status (compile-module:main (system:args)) (system:exit $status))
!(system:exit 3)
