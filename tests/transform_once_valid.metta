; If a firing is valid, once finds one, wherever it stands among the
; candidates.  The two takes of a candidate share a key.  Most candidates
; would take one item twice and are declined; a firing is valid where a second
; item has the key.  The instance names the two items taken, so no case says
; which firing once has to choose: the items left and the two taken are the
; items there were, and a second space filled alike still holds those.  The
; first space is not read before the once, since a read may change how it is
; read next.  Every key is tried, under several names, for a space may read
; its items in any order; and past sixteen items, where it may use an index.
!(import! &self (library lib_transform))

(= (pairs) ((x0 y0) (x1 y1) (x2 y2) (x3 y3) (x4 y4) (x5 y5) (x6 y6) (x7 y7)
            (x8 y8) (x9 y9) (x10 y10) (x11 y11) (x12 y12) (x13 y13) (x14 y14) (x15 y15)
            (x16 y16) (x17 y17) (x18 y18) (x19 y19) (x20 y20) (x21 y21) (x22 y22) (x23 y23)))
(= (fill $s $name $key $other)
   (let* (($u (add-atom $s (item $name (f q) $key)))
          ($v (if (== $key $other) one (add-atom $s (item $name (f r) $other))))
          ($all (pairs))
          ($added (collapse (let ($x $y) (superpose $all) (add-atom $s (item mine (f $x) $y))))))
     filled))
(= (items $s)
   (let $items (collapse (match $s (item $a $b $c) (item $a $b $c))) (sort-atom $items)))
(= (taken $made) (case $made ((((took $a $b)) ($a $b)) ($_ ()))))

(= (try $into $name $key $other)
   (let* (($s (new-space)) ($d (if (== $into itself) $s (new-space))) ($alike (new-space))
          ($f (fill $s $name $key $other)) ($g (fill $alike $name $key $other))
          ($answer (collapse (once (transform $s
             (, (take (item mine $x $k)) (take (item $b (f $z) $k)))
             (took (item mine $x $k) (item $b (f $z) $k)) $d))))
          ($made (collapse (match $d (took $a $b) (took $a $b))))
          ($before (items $alike)) ($left (items $s)) ($taken (taken $made))
          ($together (union-atom $left $taken)) ($after (sort-atom $together))
          ($firings (size-atom $made)))
     (if (== ($answer $firings $after) ((1) 1 $before)) right
         (wrong $name $key $other (answer $answer) (made $made) (left (size-atom $left))))))

(= (same $y) $y)
(= (another $y) (case $y ((y5 y14) ($_ y5))))
(= (report $label $into $pick)
   (let* (($cases (collapse (let* (($name (superpose (a x and))) ($all (pairs))
                                   (($x $y) (superpose $all)) ($other ($pick $y)))
                              (try $into $name $y $other))))
          ($n (size-atom $cases)) ($outcomes (unique-atom $cases)))
     (println! ($label (cases $n) $outcomes))))
!(report one-valid-firing another-space same)
!(report one-valid-firing-into-the-source itself same)
!(report two-valid-firings another-space another)
