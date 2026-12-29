; Read the same bound graph repeatedly. Check the exact identity and
; first-occurrence order of the free variables after every read.
!(import! &self lib_prolog)
!(import! &self system)
!(import! &self str)

(= (vars:fail $what)
   (let $written (system:write stderr (str:concat (repr $what) "\n"))
     (system:exit 1)))

(= (vars:run $n $kind)
   (let* (($db (prolog:open swi))
          ($end (prolog:assertz $db (quote (fill ([]) $v))))
          ($step (prolog:assertz $db
             (quote (:- (fill ([|] $v $rest) $v) (fill $rest $v)))))
          ($open (prolog:assertz $db
             (quote (:- (prepare open $xs $marker $want)
                        (append $xs ([|] $marker ([])) $want)))))
          ($same (prolog:assertz $db
             (quote (:- (prepare alias $xs $marker ([|] $v ([|] $marker ([]))))
                        (fill $xs $v)))))
          ($closed (prolog:assertz $db
             (quote (:- (prepare closed $xs $marker ([|] $marker ([])))
                        (fill $xs a)))))
          ($run (prolog:assertz $db
             (quote (:- (read_names $term $expected)
                        (, (term_variables $term $seen) (== $seen $expected))))))
          ($rows (prolog:query $db
             (quote
               (, (length $list $n)
               (, (= $term (box $list $last $list))
               (, (prepare $kind $list $last $wanted)
               (, (length $wanted $count)
               (, (read_names $term $wanted)
               (, (statistics cputime $start)
               (, (forall (between 1 32 $i) (read_names $term $wanted))
               (, (statistics cputime $stop)
                  (is $elapsed (- $stop $start)))))))))))
             (quote (sample $kind $n $count $elapsed))))
          ($done (prolog:close $db)))
      (case $rows
        ((((sample $mode $size $count $time))
          (let $out (sample $mode $size $count $time)
            (system:write stdout (str:concat (repr $out) "\n"))))
         ($other (vars:fail (unexpected $other)))))))

(= (vars:main $input $kind)
   (if (and (str:is-all-in digit $input) (> (str:byte-length $input) 0))
     (let $n (str:string->number $input)
       (if (> $n 0) (vars:run $n $kind) (vars:fail (invalid-size $input))))
     (vars:fail (invalid-size $input))))

!(if (== (system:argc) 2)
   (let $arg (system:arg 0) (vars:main (repr $arg) (system:arg 1)))
   (vars:fail (usage positive-size open-or-alias-or-closed)))
