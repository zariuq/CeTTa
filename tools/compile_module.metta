; Compiles a theory of a module to a program of the Transform calculus:
;
;   cetta --no-results --lang petta tools/compile_module.metta [--signature TABLE] [--session LAYER] PROGRAM MODULE THEORY [STRATEGY | --inferences [STRATEGY] | --strategy-from BASE OWNER STRATEGY | --checked | --proofs | --recording | --outcomes INITIAL [WORKERS]]
;
; PROGRAM is the file that is written. With a STRATEGY, the name of a block of the theory, the judgments
; are asked as this block says, and a premise is answered by what the module computes for it.
; With --signature, the reader gets separate constructor and judgment ports.
; A strategy exposes computation. Without one the program checks supplied
; proofs. A session layer extends its argument using the same module reader.
; --inferences emits query and proof declarations with an optional answer strategy.
; In either interface, --strategy-from BASE OWNER STRATEGY can stand
; in place of STRATEGY to read the strategy of a theory being extended.
; --checked validates request ports. --proofs checks supplied derivations and
; --recording produces them. --outcomes schedules a closed initial bag.
; An open request or invalid declaration writes no program.
; The exit status is 0 if PROGRAM is written, 1 if no program was derived, 2 if PROGRAM cannot be written,
; and 3 for other arguments than these.
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self "../lib/tcalc_gslt_articles.metta")
(= (compile-module:main $arguments)
   (case $arguments
     (((cons --signature (cons $table (cons --session (cons $layer (cons $program (cons $module (cons $theory $rest)))))))
       (compile-module:typed $table $program $module $theory (some (compile-module:text $layer)) $rest))
      ((cons --signature (cons $table (cons $program (cons $module (cons $theory $rest)))))
       (compile-module:typed $table $program $module $theory none $rest))
      ((cons --session (cons $layer (cons $program (cons $module (cons $theory (cons --inferences $args))))))
       (compile-module:inferences $program $module $theory (some (compile-module:text $layer)) $args))
      ((cons --session $_bad) (compile-module:usage))
      ((cons --signature $_missing) (compile-module:usage))
      ((cons $program (cons $module (cons $theory ())))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-transform (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons --inferences $args))))
       (compile-module:inferences $program $module $theory none $args))
      ((cons $program (cons $module (cons $theory (cons --checked ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-checked (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons --proofs ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-with-proofs (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons --recording ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-recording (compile-module:text $module) (compile-module:text $theory) LNil)))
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
      ((cons $program (cons $module (cons $theory $rest)))
       (case (compile-module:strategy none $rest)
         (((some $strategy)
           (compile-module:write (compile-module:text $program)
             (gslt:compile-computing (compile-module:text $module) (compile-module:text $theory) LNil $strategy)))
          ($bad (compile-module:usage)))))
      ($_ (compile-module:usage)))))

(= (compile-module:strategy $layer $args)
   (case $args
     ((() (if (== $layer none) none invalid))
      ((cons --strategy-from (cons $base (cons $owner (cons $strategy ()))))
       (compile-module:with-layer $layer
         (StrategyFrom (compile-module:text $base) (compile-module:text $owner) LNil (compile-module:text $strategy))))
      ((cons $strategy ())
       (let $name (compile-module:text $strategy)
         (if (str:starts-with $name "--") invalid (compile-module:with-layer $layer $name))))
      ($other invalid))))
(= (compile-module:with-layer none $strategy) (some $strategy))
(= (compile-module:with-layer (some $layer) $strategy) (Session $layer $strategy))

(= (compile-module:inferences $file $source $name $layer $args)
   (let* (($program (compile-module:text $file))
          ($module (compile-module:text $source))
          ($theory (compile-module:text $name)))
     (case (compile-module:strategy $layer $args)
       ((none (compile-module:write $program (gslt:compile-inferences $module $theory LNil)))
        ((some $strategy)
         (compile-module:write $program (gslt:compile-inference-answers $module $theory LNil $strategy)))
        ((Session $extra $strategy)
         (compile-module:write $program (signature:session declarations $module $theory $extra $strategy)))
        ($other (compile-module:usage))))))

(= (compile-module:typed $table $program $module $theory $layer $args)
   (case (compile-module:strategy $layer $args)
     ((invalid (compile-module:usage))
      ($strategy (compile-module:checked $table $program $module $theory $strategy)))))
(= (compile-module:usage)
   (let $_said (println! "arguments: [--signature TABLE] [--session LAYER] PROGRAM MODULE THEORY [STRATEGY | --inferences [STRATEGY] | --strategy-from BASE OWNER STRATEGY | --checked | --proofs | --recording | --outcomes INITIAL [WORKERS]]") 3))
(= (compile-module:checked $table $program $module $theory $strategy)
   (let* (($file (compile-module:text $program)) ($types (compile-module:text $table)))
     (if (== $file $types) (compile-module:usage)
         (case (signature:compile (compile-module:text $module) (compile-module:text $theory) $strategy)
           (((Typed $text $signature)
             (case (compile-module:written $types (fs:write $types $signature))
               ((0 (compile-module:written $file (fs:write $file $text))) ($failed $failed))))
            ($other (let $_said (println! $other) 1)))))))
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
      ($other (let $_said (println! $other) 1)))))
(= (compile-module:written $program $done)
   (case $done
     ((() 0)
      ((Error $_call $why) (let $_said (println! (Error $program $why)) 2))
      ($other (let $_said (println! (Error $program $other)) 2)))))
; An argument is a symbol.
(= (compile-module:text $argument) (str:concat $argument ""))
!(let $status (compile-module:main (system:args)) (system:exit $status))
!(system:exit 3)
