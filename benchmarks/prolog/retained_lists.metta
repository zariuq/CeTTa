; Run the native Prolog collector from MeTTa with a size and a workload.
; Results contain stack bytes before, during retention, on return and
; after collection, then CPU seconds for construction and verification.
; The stored case samples a copied global before its first read.
; The range case has no intermediate sample and reports zero there.
; The bytes case cycles through 256 values. The check recomputes each
; expected value independently after a full collection.
; Only the measurements cross the language boundary.
!(import! &self lib_prolog)
!(import! &self system)
!(import! &self str)

(= (lists:fail $what)
   (let $written (system:write stderr (str:concat (repr $what) "\n"))
     (system:exit 1)))

(= (lists:run $n $kind)
   (let* (($db (prolog:open swi))
          ($mark (prolog:assertz $db
             (quote (:- capture-size
                       (, (statistics stack $bytes)
                       (, (nb_setval captured $bytes) fail))))))
          ($numbers (prolog:assertz $db
             (quote (:- (generate answers $size $list)
                       (findall $i (| (between 1 $size $i) capture-size) $list)))))
          ($bytes-case (prolog:assertz $db
             (quote (:- (generate bytes $size $list)
                       (findall $byte (| (, (between 1 $size $i)
                                           (is $byte (mod $i 256))) capture-size) $list)))))
          ($symbols (prolog:assertz $db
             (quote (:- (generate symbols $size $list)
                       (findall ok (| (between 1 $size $i) capture-size) $list)))))
          ($range (prolog:assertz $db
             (quote (:- (generate range $size $list) (numlist 1 $size $list)))))
          ($stash (prolog:assertz $db
             (quote (:- (store $size)
                       (, (numlist 1 $size $list) (nb_setval saved $list))))))
          ($stored (prolog:assertz $db
             (quote (:- (generate stored $size $list)
                       (, (store $size)
                       (, garbage_collect
                       (, (statistics stack $bytes)
                       (, (nb_setval captured $bytes)
                       (, (nb_getval saved $list) (nb_delete saved))))))))))
          ($end (prolog:assertz $db
             (quote (checked $mode ([]) $stop $stop))))
          ($more (prolog:assertz $db
             (quote (:- (checked $mode ([|] $item $rest) $index $stop)
                       (, (expected $mode $index $item)
                       (, (is $next (+ $index 1))
                          (checked $mode $rest $next $stop)))))))
          ($number (prolog:assertz $db (quote (expected answers $i $i))))
          ($byte-value (prolog:assertz $db
             (quote (:- (expected bytes $i $byte) (is $byte (/\ $i 255))))))
          ($symbol (prolog:assertz $db (quote (expected symbols $i ok))))
          ($index (prolog:assertz $db (quote (expected range $i $i))))
          ($stored-index (prolog:assertz $db (quote (expected stored $i $i))))
          ($rows (prolog:query $db
             (quote
               (, (nb_setval captured 0)
               (, garbage_collect
               (, (statistics stack $before)
               (, (statistics cputime $t0)
               (, (generate $kind $n $made)
               (, (statistics cputime $t1)
               (, (statistics stack $built)
               (, (nb_getval captured $during)
               (, garbage_collect
               (, (statistics stack $kept)
               (, (statistics cputime $t2)
               (, (is $limit (+ $n 1))
               (, (checked $kind $made 1 $limit)
               (, (statistics cputime $t3)
               (, (is $build (- $t1 $t0))
                  (is $read (- $t3 $t2))))))))))))))))))
             (quote (sample $kind $n $before $during $built $kept $build $read))))
          ($done (prolog:close $db)))
      (case $rows
        ((((sample $mode $size $before $during $built $kept $build $read))
          (let $out (sample $mode $size $before $during $built $kept $build $read)
            (system:write stdout (str:concat (repr $out) "\n"))))
         ($other (lists:fail (unexpected $other)))))))

(= (lists:main $input $kind)
   (if (and (str:is-all-in digit $input) (> (str:byte-length $input) 0))
     (let $n (str:string->number $input)
       (if (> $n 0) (lists:run $n $kind) (lists:fail (invalid-size $input))))
     (lists:fail (invalid-size $input))))

!(if (<= (system:argc) 2)
   (lists:main (if (> (system:argc) 0) (let $arg (system:arg 0) (repr $arg)) "100000")
               (if (> (system:argc) 1) (system:arg 1) answers))
   (lists:fail (usage positive-size answers-or-bytes-or-symbols-or-range-or-stored)))
