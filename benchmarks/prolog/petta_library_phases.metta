; CPU seconds in the same PeTTa program on two Prolog engines.
; Give the absolute phase2/bc directory as the first argument after
; this file, then --silent. Run from a fresh process for each sample.
; A completed import of the comparison corpus ends with (rules 2517).

(= (bench:cpu)
   (let $_ (callPredicate (Predicate (statistics cputime $seconds)))
     $seconds))

(= (bench:file $where $name)
   (let $_ (callPredicate (Predicate (directory_file_path (argv 1) $name $path)))
     (import! $where (repr $path))))

(= (bench:fail $problem)
   (let $_ (println! (benchmark-error $problem))
     (callPredicate (Predicate (halt 1)))))

(= (bench:import $where $name)
   (let $start (bench:cpu)
     (case (bench:file $where $name)
       ((True (let $stop (bench:cpu)
                (println! (seconds $name (- $stop $start)))))
        (Empty (bench:fail (missing $name)))
        ($other (bench:fail (import $name $other)))))))

!(bind! &lib (new-space))
!(bind! &kb (new-space))
!(bench:import &self "bc.metta")
!(bench:import &self "levels.metta")
!(bench:import &lib "lib_0.metta")
!(bench:import &lib "lib_1.metta")
!(bench:import &lib "lib_2.metta")
!(bench:import &lib "lib_3.metta")
!(bench:import &lib "lib_4.metta")
!(bench:import &lib "lib_5.metta")
!(bench:import &lib "lib_6.metta")
!(bench:import &lib "lib_7.metta")
!(bench:import &lib "lib_order.metta")

!(let* (($start (bench:cpu))
        ($n (bc:load &lib))
        ($stop (bench:cpu))
        ($_ (println! (seconds build-rules (- $stop $start)))))
   (if (== $n 2517) (println! (rules $n)) (bench:fail (unexpected-count $n))))
