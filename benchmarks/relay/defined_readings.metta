; Use --relay-text source langdef/definitions/Relay.module and a positive repeat count.
!(import! &self guest)
!(import! &self system)
!(import! &self str)
!(import! &self theory)
!(import-as! &self numerals nat)

(temperature north 8)
(temperature south 5)
(temperature east 8)
(= (warmer $n) (+ 1 $n))

(= (verify (Report ((Delivered $xs)) $unproved (Withheld 0) (Waiting 0)))
   (let $ys (map-atom $xs (seen $site ("Answer" $v ("Start")))
               (nat:read (theory:read-result $v)))
     (== (sort-atom $ys) (6 9 9))))

; Reuse the compiled text and the exported request. Each observation
; starts the machine with a new Space and includes reading both documents.
(= (repeat-reading $image $job $n)
   (if (== $n 0) Checked
     (if (verify (guest:readings $image $job 600000))
       (repeat-reading $image $job (- $n 1)) (Mismatch $n))))

(= (measure $n)
   (let* (($text (document:text &source))
          ($start (system:monotonic-ns))
          ((Book $select) (guest:book $text))
          ($read (system:monotonic-ns))
          ((Compiled $rules $frames $image) ($select (Firings "Ordinary")))
          ($compiled (system:monotonic-ns))
          ((Projection $fn $job) (guest:project (Space &self (warmer))
             (quote (transform &self (temperature $place $value) (warmer $value))) 22))
          ($ready (system:monotonic-ns))
          ($result (repeat-reading $image $job $n))
          ($end (system:monotonic-ns)))
     (Timing (Rules $rules) (Bytes (str:byte-length $image)) (Repeats $n)
       (ElapsedNs (Read (- $read $start)) (Compile (- $compiled $read))
                  (Project (- $ready $compiled)) (Run (- $end $ready)))
       $result (ZeroWork (guest:readings $image $job 0)))))

!(case (system:args)
   ((() (measure 1))
    (($arg) (let $s (str:concat $arg "")
      (if (and (> (str:char-length $s) 0) (str:is-all-in digit $s))
        (let $n (str:string->number $s)
          (if (> $n 0) (measure $n) ExpectedPositiveCount))
        ExpectedPositiveCount)))
    ($other (Usage repeats))))
