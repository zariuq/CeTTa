; The transform library written in MeTTa makes a firing's atoms into a space one
; write at a time (tf:make-all), asking the host first what each write does there
; (tf:makes): in a set or a map a make may add nothing, the space holding it already,
; and under a map's replace it may put its atom in the place of another.  A make the
; host refuses when asked is refused with nothing written.  A write refused after
; that takes back exactly what the writes before it did (tf:make-each): an atom added
; is removed, one held already stays, and a displaced atom comes back in its place.
(= (store $s) (collapse (get-atoms $s)))

!(bind! &s (new-space set))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(set-makes (tf:makes &s ((p b) (q 2))))
!(bind! &r (new-space map replace))
!(add-atom &r (k 0))
!(add-atom &r (j 5))
!(replace-makes (tf:makes &r ((k 9) (j 5) (n 1))))
!(bind! &a (new-space))
!(add-atom &a (x 1))
!(atoms-makes (tf:makes &a ((x 1) (x 2))))

!(bind! &m (new-space map))
!(add-atom &m (k 0))
!(add-atom &m (j 5))
!(case (tf:make-all &m ((j 5) (n 1) (k 9)) () ())
   (((Error $write $why) (refuse-refused $why)) ($n (refuse-made $n))))
!(refuse-after (store &m))

; Written in turn with what each does, the third refused at its write: (n 1) is
; removed again and (j 5), which the map held already, stays.
!(case (tf:make-each &m ((j 5) (n 1) (k 9)) (holds adds adds) () ())
   (((Error $write $why) (written-refused $why)) ($n (written-made $n))))
!(written-after (store &m))

; A make that displaced (k 0) is taken back by putting (k 0) back in its place.
!(add-atom &r (k 9))
!(displaced (store &r))
!(unmade (tf:unmake-each &r (((k 9) (displaces (k 0))))))
!(displaced-after (store &r))
