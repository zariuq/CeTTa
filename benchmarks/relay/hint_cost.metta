; A row is a request, its expected answer, and the number of bytes
; in the argument or evidence being compared. Use emit for whole-process
; counters. The ordinary run times a loop after checking the examples.
!(import! &self json)
!(import! &self image)
!(import! &self system)
!(import! &self str)

(= (hint:text $x)
   (if (== (get-metatype $x) Grounded) (json:stringify $x)
     (str:trim (source:write sexpr (quote (Source (Record $x)))))))
(= (hint:size $x) (str:byte-length (hint:text $x)))
(= (hint:ask $q)
   (let $doc (quote (Source (Ask $q)))
     (case (source:write sexpr $doc)
       (((Unreadable $why) (source:write sexpr (image:named $doc)))
        ($text $text)))))

(= (hint:repeat $n $q $answer)
   (if (== $n 0) Checked
     (let* (($trial (copy_term $q)) ($got (run $trial)))
       (if (== $got $answer) (hint:repeat (- $n 1) $q $answer)
         (Unexpected $got)))))

(= (hint:time $n (Sample $name $size $q $answer))
   (let* (($start (system:monotonic-ns))
          ($verdict (hint:repeat $n $q $answer))
          ($stop (system:monotonic-ns)))
     (ElapsedNs $name $size $n (- $stop $start) $verdict)))

(= (hint:report $case $samples)
   (case (system:args)
     (((emit)
       (json:stringify (JsonArray (cons-atom $case
          (map-atom $samples (Sample $name $size $q $answer)
            (JsonArray ($name $size (hint:ask $q) (hint:text $answer))))))))
      (() (hint:batch $case $samples 10))
      (($arg)
       (let $digits (str:concat $arg "")
         (if (and (> (str:char-length $digits) 0) (str:is-all-in digit $digits))
           (hint:batch $case $samples (str:string->number $digits))
           ExpectedPositiveCount)))
      ($other (Usage count)))))

(= (hint:batch $case $samples $n)
   (if (> $n 0) (Measured $case (map-atom $samples $row (hint:time $n $row)))
     ExpectedPositiveCount))
