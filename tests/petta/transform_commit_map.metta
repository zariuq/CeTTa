; A firing into a map space (the extended profile's: one atom for each key).
!(import! &self (library lib_transform))
(= (store $s) (collapse (get-atoms $s)))
(= (first-coin $s) (collapse (transform $s (once (read (coin $x))) (picked $x))))

; A map space holds one atom for each key: a make whose key another atom
; holds is refused before anything is taken, with the atoms the firing takes
; from the map gone and the atoms it makes before it there, so the refused
; firing changes nothing and the next `once` chooses as before.
!(bind! &c (new-space))
!(add-atom &c (coin 1))
!(add-atom &c (coin 2))
!(bind! &m (new-space map))
!(add-atom &m (k 0))
!(add-atom &m (other 5))
!(map-before (store &c) (store &m) (first-coin &c))
; The refusal is named by its write, its atom and its reason: the libraries
; written in MeTTa hold the destination as the space it names, which prints
; apart from the name the call gave it.
!(case (catch (collapse (transform &c (once (take (coin $x))) (k $x) &m)))
   (((Error ($write $space $atom) $why) (map-refused $write $atom $why)) ($r (committed $r))))
!(map-after (store &c) (store &m) (first-coin &c))
; Two makes of one key: the second is refused by the first.
!(case (catch (collapse (transform &c (once (take (coin $x))) (, (j $x) (j 9)) &m)))
   (((Error ($write $space $atom) $why) (map-refused-twice $write $atom $why)) ($r (committed $r))))
!(map-after-twice (store &c) (store &m))
; Controls: a take from the map frees its key for the make; the atom that
; holds its key already adds nothing; under replace the make takes the
; holder's place.
!(map-update (collapse (transform &m (take (k $v)) (k 9) &m)))
!(map-after-update (store &m))
!(map-same (collapse (transform &c (once (read (coin $x))) (other 5) &m)))
!(map-after-same (store &m))
!(bind! &r (new-space map replace))
!(add-atom &r (k 0))
!(map-replace (collapse (transform &c (once (take (coin $x))) (k $x) &r)))
!(map-after-replace (store &c) (store &r))
