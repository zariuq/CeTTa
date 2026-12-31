; A relation starts with a thousand entries. Each update adds a new
; destination twice, then asks for all destinations of the new key.
; The two equal answers must both survive. HE and PeTTa give 1 and 256.
(= (populate $n)
   (if (== $n 0) 0
       (let $_ (add-atom &self (= (destination (old $n)) (shelf $n)))
          (populate (- $n 1)))))
(= (deliver $n $total)
   (if (== $n 0) $total
       (let $_ (add-atom &self (= (destination (new $n)) (shelf $n)))
         (let $_ (add-atom &self (= (destination (new $n)) (shelf $n)))
           (let $all (collapse (destination (new $n)))
             (deliver (- $n 1) (+ $total (size-atom $all))))))))
!(let $_ (populate 1000) (let $hits (collapse (destination (old 7))) (size-atom $hits)))
!(deliver 128 0)
