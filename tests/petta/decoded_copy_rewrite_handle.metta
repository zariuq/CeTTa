; An atom that holds a space rewritten (argv 1) times, in a space whose match
; index files every atom that is added, and beside it a plain atom.  An atom
; that holds a space has no record: the index reads the atom itself.  It
; keeps the atom's place under its keys, never the atom, so an atom that was
; removed is freed, and the program's live data stays the same whatever the
; number of rewrites.
!(bind! &st (new-space))
!(let $i (superpose (1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16))
   (add-atom &st (S (key $i) $i)))
(= (st-set $k $v)
   (let $_ (collapse (match &st (S $k $old) (remove-atom &st (S $k $old))))
     (add-atom &st (S $k $v))))
(= (tick $n $owner)
   (once (let* (($_ (st-set "rpc" (R $n $owner "input" () 0)))
                ($_ (st-set "count" (C $n "of" "the" "rounds" () 0))))
           (if (<= $n 0) True False))))
(= (loop $n $owner) (if (tick $n $owner) done (loop (- $n 1) $owner)))
!(loop (argv 1) (new-space))
!(match &st (S "rpc" (R $n $_ $input $queue $until)) ($n $input $queue $until))
!(match &st (S "count" $count) $count)
