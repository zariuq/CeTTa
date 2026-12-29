; Run with --relay-text source langdef/definitions/Relay.module.
!(import! &self guest)
!(import! &self theory)
!(import-as! &self numerals nat)

(temperature north 8)
(temperature south 5)
(temperature east 8)
(= (warmer $n) (+ 1 $n))

; Read the definition once. Compile its rules and the query separately.
!(bind! &rules (guest:compile-checked (document:text &source) "Ordinary"))
!(bind! &query (quote (transform &self (temperature $place $value) (warmer $value))))
!(bind! &request (guest:project (Space &self (warmer)) &query 22))

(= (deliver (Compiled $n $frames $image) (Projection $fn $job) $budget)
   (case (guest:readings $image $job $budget)
     (((Report ((Delivered $xs)) $unproved (Withheld 0) (Waiting 0))
       (let $ys (map-atom $xs (seen $site ("Answer" $v ("Start")))
                    (nat:read (theory:read-result $v)))
         (Readings (sort-atom $ys))))
      ($other $other))))

!(deliver &rules &request 0)
!(deliver &rules &request 600000)
