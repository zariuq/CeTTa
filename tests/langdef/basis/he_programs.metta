; HE programs by the definition langdef/basis/HE.module, for the tests beside this file.
;
;   (program (quote (A B ...)))    another program begins, with these atoms in its space
;   (asks (quote A) ("..." ...))   the atom A has these values, in any order
;   (says A B)                     the run says B to its own question A
;   (asked N)                      there were N questions of the first kind, so none was passed over
!(import! &self (library gslt_petta))
!(import! &self system)
!(gslt:define &self (gslt:to-metta "language" petta "langdef/basis/HE.module" "HE" LNil))
!(import! &self "../../../lib/gslt/petta/outside_he.metta")
!(outside:use (gslt:definition-of "langdef/basis/HE.module" "HE" LNil))

!(bind! &questions (new-state 0))

(= (program $atoms) (let $_ (outside:reset) (program-more $atoms)))
(= (program-more $atoms)
   (if (== $atoms ()) True
       (let* ((($a $rest) (decons-atom $atoms)) ($_ (outside:atom $a))) (program-more $rest))))
(= (asks $question $expected)
   (let* (($got (msort (outside:answers $question))) ($wanted (msort $expected)))
     (if (== $got $wanted)
         (let $_ (change-state! &questions (+ (get-state &questions) 1)) True)
         (let $_ (println! (FAIL $question got $got expected $wanted)) (system:exit 1)))))
(= (says $got $wanted)
   (if (== $got $wanted) True (let $_ (println! (FAIL got $got expected $wanted)) (system:exit 1))))
(= (asked $n)
   (let $count (get-state &questions)
     (if (== $count $n) (println! (PASSED $n questions))
         (let $_ (println! (FAIL $count questions of $n)) (system:exit 1)))))
