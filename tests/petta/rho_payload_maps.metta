; A map space keeps one atom for each key in a payload as it does outside: an
; atom that the payload adds meets those that the map held before.
!(import! &self rhometta)

!(bind! &prices (new-space map replace))
!(add-atom &prices (pear 20))
!(add-atom &prices (kiwi 5))
!(add-atom &prices (fig 9))

; A key that is held takes the new value in its place.  Another key comes last.
!(println! (held-key (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &prices (pear 30))
                  (collapse (match &prices ($kind $price) ($kind $price))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))
!(println! (another-key (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &prices (plum 7))
                  (collapse (match &prices ($kind $price) ($kind $price))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))
!(println! (same-atom (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &prices (kiwi 5))
                  (collapse (match &prices ($kind $price) ($kind $price))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))

; One write after the other, and a key that the payload has removed.
!(println! (one-after-the-other (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $first (add-atom &prices (kiwi 6))
                  (let $second (add-atom &prices (pear 30))
                     (let $third (add-atom &prices (kiwi 7))
                        (collapse (match &prices ($kind $price) ($kind $price))))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))
!(println! (removed-before (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $gone (remove-atom &prices (pear 20))
                  (let $done (add-atom &prices (pear 30))
                     (collapse (match &prices ($kind $price) ($kind $price)))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))

; A payload that fails after its write leaves the old value.
!(println! (failed (case (catch (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (add-atom &prices (pear 30)) (/ 6 0))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
   (((Error $what $where) error) ($answer $answer)))))
!(println! (unchanged (collapse (match &prices ($kind $price) ($kind $price)))))

; A map that refuses a second value refuses it in a payload.
!(bind! &fixed (new-space map refuse))
!(add-atom &fixed (pear 20))
!(println! (refused (case (rhometta:run
   (rho:par (rho:send (rho:quote rho:nil)
               (rhometta:eval (let $done (catch (add-atom &fixed (pear 30)))
                  (collapse (match &fixed ($kind $price) ($kind $price))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))
   (((rho:val (Error $call $why)) $why) ((rho:val $atoms) $atoms)))))

; The same writes outside a payload.
!(println! (held-key-outside (let $done (add-atom &prices (pear 30))
   (collapse (match &prices ($kind $price) ($kind $price))))))
!(println! (another-key-outside (let $done (add-atom &prices (plum 7))
   (collapse (match &prices ($kind $price) ($kind $price))))))

; The kinds of space that have an order keep it: a payload moves one atom of a
; space that holds more than are read in turn, and a payload of a payload reads
; what its own has left.
!(bind! &line (new-space queue))
!(bind! &pile (new-space stack))
!(bind! &ranks (new-space priority))
(= (fill $space)
   (collapse (let $i (superpose (0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19)) (add-atom $space (n $i)))))
(= (moved $space)
   (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil)
                  (rhometta:eval (let $gone (remove-atom $space (n 3))
                     (let $back (add-atom $space (n 3))
                        (collapse (match $space (n $i) $i))))))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
(= (held $space $i)
   (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (collapse (match $space (n $i) here))))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
(= (held-without $space $gone $i)
   (rhometta:run
      (rho:par (rho:send (rho:quote rho:nil)
                  (rhometta:eval (let $done (remove-atom $space (n $gone)) (held $space $i))))
               (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))))
!(let $done (collapse (let $space (superpose (&line &pile &ranks)) (fill $space))) (println! (filled (size-atom $done))))
!(println! (queue (moved &line)))
!(println! (stack (moved &pile)))
!(println! (priority (moved &ranks)))
!(println! (payload-of-a-payload (held-without &line 3 3) (held-without &pile 3 4) (held-without &ranks 3 3) (held-without &ranks 4 3)))
!(println! (kinds-unchanged (collapse (match &line (n 3) here)) (collapse (match &pile (n $i) $i))))
