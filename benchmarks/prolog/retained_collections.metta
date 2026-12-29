; Collect an unread stored list repeatedly, then check every element.
; The timed interval excludes creation, first observation and deletion.
!(import! &self lib_prolog)
!(import! &self system)
!(import! &self str)

(= (hold:stop $why)
   (let $message (system:write stderr (str:concat (repr $why) "\n"))
     (system:exit 1)))

(= (hold:check $x)
   (if (and (str:is-all-in digit $x) (> (str:byte-length $x) 0))
     (let $n (str:string->number $x)
       (if (> $n 0) $n (hold:stop (invalid-count $x))))
     (hold:stop (invalid-count $x))))

(= (hold:run $n $loops)
   (let* (($db (prolog:open swi))
          ($store (prolog:assertz $db
             (quote (:- (store $count)
                       (, (numlist 1 $count $xs) (nb_setval saved $xs))))))
          ($read (prolog:assertz $db
             (quote (:- (consume $count)
                       (, (nb_getval saved $xs)
                       (, (numlist 1 $count $xs)
                       (, (nb_getval saved $ys)
                       (, (same_term $xs $ys) (nb_delete saved)))))))))
          ($rows (prolog:query $db
             (quote
               (, (store $n)
               (, garbage_collect
               (, (statistics stack $before)
               (, (statistics cputime $t0)
               (, (forall (between 1 $loops $i) garbage_collect)
               (, (statistics cputime $t1)
               (, (statistics stack $after)
               (, (is $elapsed (- $t1 $t0))
               (, (consume $n)
               (, garbage_collect (statistics stack $released))))))))))))
             (quote (held $n $loops $before $after $released $elapsed))))
          ($close (prolog:close $db)))
     (case $rows
        ((((held $size $runs $start $end $free $seconds))
          (let $row (held $size $runs $start $end $free $seconds)
            (system:write stdout (str:concat (repr $row) "\n"))))
         ($other (hold:stop (unexpected $other)))))))

!(if (== (system:argc) 2)
   (let* (($size (system:arg 0)) ($runs (system:arg 1)))
     (hold:run (hold:check (repr $size)) (hold:check (repr $runs))))
   (hold:stop (usage size collections)))
