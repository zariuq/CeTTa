; A firing that edits parts of atoms (the module part) in a map or a set space
; (the extended profile's) is undone, where a write is refused, by what each
; write did: a version a set or a map held already stays, an atom a map's
; replace displaced comes back in its place, and the atom each occurrence held
; comes back.  The store then holds what it held.
!(import! &self (library lib_transform))
!(import! &self part)
(= (store $s) (collapse (get-atoms $s)))

; Under replace, (k 1) edited to (j 9) puts it in the place of (j 2), the
; atom the firing edits next, which the space then no longer holds: that
; write is refused, (j 2) comes back in its place, and (k 1) comes back.
!(bind! &r (new-space map replace))
!(add-atom &r (k 1))
!(add-atom &r (j 2))
!(add-atom &r (m 3))
!(swap-before (store &r))
!(case (catch (collapse (transform &r (, (take (part:match (k 1))) (take (part:match (j 2)))) (, (j 9) (k 8)))))
   (((Error $t $why) (swap-refused $why)) ($r (committed $r))))
!(swap-after (store &r))

; A set: (p a) edited to (p b), which the set holds already, so that the
; occurrence only leaves, then (p b) edited to (p c) where it stands; the
; refused write in the map undoes both: (p b) back in the occurrence edited,
; nothing taken for the version the set held already, and (p a) back.
!(bind! &s (new-space set))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(bind! &t (new-space map replace))
!(add-atom &t (k 1))
!(add-atom &t (j 2))
!(set-before (store &s) (store &t))
!(case (catch (collapse (transform &s (, (take (part:match a)) (take (part:match b)) (take &t (part:match (k 1))) (take &t (part:match (j 2)))) (, b c (j 9) (k 8)))))
   (((Error $t $why) (set-refused $why)) ($r (committed $r))))
!(set-after (store &s) (store &t))

; Under refuse, an edit whose version has the key another atom holds is
; refused before anything is written, as the make of that version is.
!(bind! &m (new-space map))
!(add-atom &m (k 1))
!(add-atom &m (j 2))
!(case (catch (collapse (transform &m (take (part:match (k 1))) (j 9))))
   (((Error ($write $space $atom) $why) (refuse-refused $write $atom $why)) ($r (committed $r))))
!(refuse-after (store &m))

; Control: the edits nothing refuses commit.
!(collapse (transform &r (take (part:match (m 3))) (m 4)))
!(control-after (store &r))
