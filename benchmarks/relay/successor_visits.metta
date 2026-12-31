; One station supplies numbers, another supplies the same range.
; Exactly one pair sums to zero. A receiver must finish checking the other
; pairs before it knows there is a unique offer.
!(import! &self port)
!(import! &self system)
!(import! &self str)

(= (station $width)
   (let* (($is (range-atom 0 $width))
          ($left (map-atom $is $i (Left $i)))
          ($right (map-atom $is $i (Right $i)))
          ($handler (quote (whenever (x. (y. (clauses
             (take (Left x) (Right y)) (check (< (+ x y) 1)) (make (Pair x y)))))))))
     (world:new (cons-atom $handler (union-atom $left $right)))))

(= (finish $job $fuel $n)
   (case (take $job 1 $fuel)
      (((Page () paused) (finish $job $fuel (+ 1 $n)))
       ($end (Answer $end (Visits (+ 1 $n)) (work:view $job))))))

(= (pairing $width $fuel)
   (let* (($where (station $width))
          ($g (world:grant $where (quote (Transform ((step one)) (observe Pair)))))
          ($job (work:live (port:await $where $g)))
          ($start (system:monotonic-ns))
          ($answer (finish $job $fuel 0))
          ($elapsed (- (system:monotonic-ns) $start))
          ($_ (work:cancel $job)))
      (Run $answer (Remaining (size-atom (world:facts $where))) (ElapsedNs $elapsed))))

!(case (system:args)
   ((($n $k)
     (let* (($width (str:string->number (str:concat $n "")))
            ($fuel (str:string->number (str:concat $k ""))))
       (if (and (> $width 0) (> $fuel 0)) (pairing $width $fuel) (Usage width fuel))))
    ($other (Usage width fuel))))
