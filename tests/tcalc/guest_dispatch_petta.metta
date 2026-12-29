; Isolate one boundary at a time in the two-answer workload from guest_bench.
; --lang petta --no-results tests/tcalc/guest_dispatch_petta.metta METHOD GATE ACK
; GATE and ACK are perf stat control FIFOs. The controls deliberately bypass
; parts of the evaluator and do not count as guest conformance.
!(import! &self "../../langdef/definitions/ho/MeTTa.backend.metta")
!(import! &self "../../lib/petta/list.metta")
!(import! &self fs)
!(import! &self system)

(= (dispatch:install $kind $s $host)
   (case $kind
     ((plain true)
      (entry true)
      (external (add-atom $s (= (- $a $b) (eval (- $a $b) $host))))
      (il (add-atom $s (= (- $a $b)
               (let (MilValV1 $value) (eval (mil:arith:eval petta - ($a $b)) $host) $value))))
      (adapter (add-atom $s (= (- $a $b)
               (eval (guest:number petta - ($a $b)) $host))))
      (bound (guest:bind-number $s $host - petta -))
      (combined (add-atom $s (= (- $a $b)
               (eval (guest:number petta - ($a $b)) $host)))))))

(= (dispatch:loop $n $enter $s $g $query)
   (if (== $n 0) 0
       (let* (($bag (if $enter (collapse (guest:enter $g $query)) (collapse (eval $query $s))))
              ($k (size-atom $bag)))
         (if (or (== $bag (5 6)) (== $bag (6 5)))
             (+ $k (dispatch:loop (- $n 1) $enter $s $g $query))
             (let $_ (println! (FAIL unexpected $bag)) (system:exit 1))))))

(= (dispatch:ctl $control $reader $text)
   (let* (($_write (fs:write $control $text))
          ((fs:record $msg $offset) (fs:read-line $reader 64)))
     ok))

!(let* ((($kind $gate $ack) (system:args))
        ($control (str:symbol->string $gate))
        ($reader (fs:open-read (str:symbol->string $ack)))
        ($s (new-space))
        ($g (GuestSpace petta $s (new-space) 1))
        ($enter (or (== $kind entry) (or (== $kind bound) (== $kind combined))))
        (true (dispatch:install $kind $s &self))
        ($_noise (map-atom (list:range 0 256) $i (add-atom $s (unrelated $i))))
        ($_source (guest:source $g "(edge a 8) (edge a 9) (= (answer) (match &self (edge a $x) (- $x 3)))"))
        ($q (parse "(answer)"))
        (2 (dispatch:loop 1 $enter $s $g $q))
        ($_begin (dispatch:ctl $control $reader "enable\n"))
        ($count (dispatch:loop 100 $enter $s $g $q))
        ($_end (dispatch:ctl $control $reader "disable\n"))
        ($_close (fs:close $reader)))
   (if (== $count 200) (println! (PASS $kind $count)) (system:exit 1)))
