; Compiles a theory of a module to a program of the Transform calculus:
;
;   cetta --no-results --lang petta tools/compile_module.metta [--signature TABLE [--session LAYER]] PROGRAM MODULE THEORY [STRATEGY]
;
; PROGRAM is the file that is written. With a STRATEGY, the name of a block of the theory, the judgments
; are asked as this block says, and a premise is answered by what the module computes for it.
; With --signature, the reader gets separate constructor and judgment ports.
; A strategy exposes computation. Without one the program checks supplied
; proofs. A session layer extends its argument using the same module reader.
; An open request or invalid declaration writes no program.
; The exit status is 0 if PROGRAM is written, 1 if no program was derived, 2 if PROGRAM cannot be written,
; and 3 for other arguments than these.
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self "../lib/tcalc_gslt_articles.metta")
(= (compile-module:main $arguments)
   (case $arguments
     (((cons $program (cons $module (cons $theory ())))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-transform (compile-module:text $module) (compile-module:text $theory) LNil)))
      ((cons $program (cons $module (cons $theory (cons $strategy ()))))
       (compile-module:write (compile-module:text $program)
         (gslt:compile-computing (compile-module:text $module) (compile-module:text $theory) LNil
           (compile-module:text $strategy))))
      ((cons --signature (cons $table (cons --session (cons $layer (cons $program (cons $module (cons $theory (cons $strategy ()))))))))
       (compile-module:checked $table $program $module $theory
          (Session (compile-module:text $layer) (compile-module:text $strategy))))
      ((cons --signature (cons $table (cons $program (cons $module (cons $theory $rest)))))
       (case $rest
         ((() (compile-module:checked $table $program $module $theory none))
          ((cons $strategy ()) (compile-module:checked $table $program $module $theory (some (compile-module:text $strategy))))
          ($other (compile-module:usage)))))
      ($_ (compile-module:usage)))))
(= (compile-module:usage)
   (let $_said (println! "arguments: [--signature TABLE [--session LAYER]] PROGRAM MODULE THEORY [STRATEGY]") 3))
(= (compile-module:checked $table $program $module $theory $strategy)
   (let* (($file (compile-module:text $program)) ($types (compile-module:text $table)))
     (if (== $file $types) (compile-module:usage)
         (case (signature:compile (compile-module:text $module) (compile-module:text $theory) $strategy)
           (((Typed $text $signature)
             (case (compile-module:written $types (fs:write $types $signature))
               ((0 (compile-module:written $file (fs:write $file $text))) ($failed $failed))))
            ($other (let $_said (println! $other) 1)))))))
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
