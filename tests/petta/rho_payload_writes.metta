; A deferred payload writes a copy of its own: each write is seen by what the
; payload does next, however many came before, and by nothing outside it.
!(import! &self rhometta)

!(bind! &stock (new-space))
!(add-atom &stock (item apple 3))
!(add-atom &stock (item apple 3))
!(add-atom &stock (item pear 4))
!(add-atom &stock (item kiwi 7))
!(add-atom &stock (price pear 20))
!(add-atom &stock (price kiwi 5))
!(bind! &shelf (new-space))
!(let $box (new-space) (let $done (add-atom $box (held 7)) (add-atom &shelf (box $box))))

; One removal after the other: two of them, and three.
!(println! (two-removed (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $first (remove-atom &stock (item pear 4))
                  (let $second (remove-atom &stock (item kiwi 7))
                     (left (collapse (match &stock (item $kind $n) $kind)))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (three-removed (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $first (remove-atom &stock (item apple 3))
                  (let $second (remove-atom &stock (item pear 4))
                     (let $third (remove-atom &stock (item kiwi 7))
                        (left (collapse (match &stock (item $kind $n) $kind))))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; An answer for each atom, and one answer with all of them.
!(println! (one-by-one (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (match &stock (price $kind $each) $kind)))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (all-at-once (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (collapse (match &stock (price $kind $each) $kind))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; A write, and the same write in a transaction.
!(println! (written (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &stock (price fig 9)) (collapse (match &stock (price $kind $each) $kind)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (written-in-a-transaction (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (transaction (add-atom &stock (price fig 9)))
                  (collapse (match &stock (price $kind $each) $kind)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; A match of two patterns answers for the space as it stood when it began,
; also while its answers remove what the second pattern reads.
!(println! (joined (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (collapse (match &stock (, (item $kind $n) (price $kind $each)) (cost $kind (* $n $each))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (joined-and-removed (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (collapse (match &stock (, (item $kind $n) (price $kind $each))
                  (let $done (remove-atom &stock (price $kind $each)) (cost $kind (* $n $each)))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

; A space that the payload finds in another one, read and written.
!(println! (found (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &shelf (box $box) (collapse (match $box (held $x) $x)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (found-and-written (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &shelf (box $box)
                  (let $done (add-atom $box (held 8)) (collapse (match $box (held $x) $x))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))
!(println! (found-and-filled (collapse (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (match &shelf (box $box)
                  (let $done (collapse (match &stock (price $kind $each) (add-atom $box (held $each))))
                     (collapse (match $box (held $x) $x))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))))

!(println! (unchanged (collapse (match &stock (item $kind $n) $kind)) (collapse (match &stock (price $kind $each) $kind))
                      (match &shelf (box $box) (collapse (match $box (held $x) $x)))))
