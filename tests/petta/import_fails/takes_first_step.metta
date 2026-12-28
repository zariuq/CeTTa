; A zero net change of the ticket count can still change its place.
!(transaction (let* (($_ (remove-atom &self (= (offer) cheap)))
                     ($n (once (transform &self (take (ticket $x)) $x)))
                     ($_ (add-atom &self (ticket $n))))
                (println! (put-back $n))))
!(/ 1 0)
