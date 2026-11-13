; Messages read from a second space reach a helper whose parameter is Atom
; and which returns them where a value is wanted: does a message run?
!(bind! &inbox (new-space))
; The inbox stands for a space another party wrote.
!(add-atom &inbox (msg 1 (greet world)))
!(add-atom &inbox (msg 2 (erase-all)))
!(add-atom &inbox (msg 3 (let $reply (println! "OPEN MESSAGE RAN") opened)))
(= (erase-all) (let $u (println! "ERASED") done))
(: payload (-> Atom %Undefined%))
(= (payload $m) $m)
!(match &inbox (msg 1 $b) (payload $b))
!(match &inbox (msg 2 $b) (payload $b))
!(let $b (match &inbox (msg 2 $m) $m) (payload $b))
!(match &inbox (msg 3 $b) (payload $b))
!(payload (erase-all))
