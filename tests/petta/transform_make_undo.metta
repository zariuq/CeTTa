; The transform libraries written in MeTTa make a firing's atoms into a space one
; write at a time (tf:make-all), asking the host first what each write does there: in
; a set or a map a make may add nothing, the space holding it already, and under a
; map's replace it may put its atom in the place of another.  A write refused after
; that, here by a sealed head, which the question does not ask about, takes back
; exactly what the writes before it did: an atom added is removed, one held already
; stays, and a displaced atom comes back in its place.  A make the host refuses when
; asked is refused with nothing written.
!(import! &self (library lib_transform_swi))
!(import! &self seal)
(= (store $s) (collapse (get-atoms $s)))

!(bind! &s (new-space set))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(let $w (seal:seal-head &s vault vault-brand) (bind! &w (new-state $w)))
!(set-before (store &s))
!(case (catch (tf:make-all &s ((p b) (q 2) (vault 1)) () ()))
   (((Error $write $why) (set-refused $why)) ($r (made $r))))
!(set-after (store &s))

!(bind! &r (new-space map replace))
!(add-atom &r (k 0))
!(add-atom &r (j 5))
!(let $w (seal:seal-head &r vault vault-brand) (bind! &w2 (new-state $w)))
!(replace-before (store &r))
!(case (catch (tf:make-all &r ((k 9) (j 5) (vault 1)) () ()))
   (((Error $write $why) (replace-refused $why)) ($r (made $r))))
!(replace-after (store &r))

!(bind! &m (new-space map))
!(add-atom &m (k 0))
!(add-atom &m (j 5))
!(refuse-before (store &m))
!(case (catch (tf:make-all &m ((j 5) (n 1) (k 9)) () ()))
   (((Error ($write $space $atom) $why) (refuse-refused $write $atom $why)) ($r (made $r))))
!(refuse-after (store &m))

; Control: makes nothing refuses.
!(case (catch (tf:make-all &r ((n 1) (k 7)) () ()))
   (((Error $write $why) (control-refused $why)) ($r (made $r))))
!(control-after (store &r))
