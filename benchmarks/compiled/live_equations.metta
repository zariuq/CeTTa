; A table changes while a program runs. Each round replaces one value,
; reads it back and defines a different function before reading a key
; that has never changed. The results are 2048 and 73920.
(= (fill $n)
   (if (== $n 0) 0
       (let $_ (add-atom &self (= (lookup $n) (entry $n)))
          (fill (- $n 1)))))
(= (value (entry $x)) $x)
(= (replace-entry $key $new)
   (let $_ (remove-atom &self (= (lookup $key) (entry $key)))
     (let $_ (add-atom &self (= (lookup $key) (entry $new)))
       (lookup $key))))
(= (change $n $sum)
   (if (== $n 0) $sum
       (let $fresh (replace-entry $n (+ $n 1))
         (let $_ (add-atom &self (= (other $n) (entry $n)))
           (let $stable (lookup 512)
             (change (- $n 1)
                     (+ $sum (+ (value $stable) (value $fresh)))))))))
!(let $_ (fill 2048) (value (lookup 2048)))
!(change 128 0)
