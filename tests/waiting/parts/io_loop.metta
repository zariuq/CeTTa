; Exercises I/O turns while imported under the world lock.
(= (spin-io $n)
   (if (<= $n 0) done
       (let (io:pending $tid) (__cetta_lib_io_submit (timer:after 60000))
         (let $_ (__cetta_lib_io_cancel $tid)
           (spin-io (- $n 1))))))
!(spin-io 200)
