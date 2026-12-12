; Firings into a map and a set space (the extended profile's) that commit
; when nothing refuses.  tests/support/check_transform_write_faults.py
; refuses each of their writes in turn (CETTA_DIAG_SPACE_WRITE_REFUSE_AT), on
; every route: wherever a write is refused, the firing answers the refusal
; and every space holds the atoms it held.  Makes into a replace map put an
; atom in the place of another, add nothing for an atom the map holds and
; add a new one; makes into a set add nothing for an atom it holds; part
; edits in a set stand where they are, or leave an occurrence whose version
; the set holds already; one in a replace map puts its version in the place
; of another atom.  Each line is (fault NAME BEFORE OUTCOME AFTER).  The
; setup's writes are collapsed, so that one refused changes only the setup
; (HE stops at a top-level error), and a firing's answers are read
; unevaluated: a refusal is a firing's one answer, and the part edits'
; firings answer their instances.
!(import! &self part)
(= (store $s) (collapse (get-atoms $s)))
(: outcome (-> Atom %Undefined%))
(= (outcome ()) none)
(= (outcome ($answer)) (if-error $answer refused committed))
(= (outcome ($first $second)) committed)
(= (outcome ($first $second $third)) committed)

!(bind! &m (new-space map replace))
!(collapse (add-atom &m (a 1)))
!(collapse (add-atom &m (b 2)))
!(collapse (add-atom &m (k 0)))
!(let $before (store &m)
   (let $answers (collapse (transform &m (take (a 1)) (, (k 9) (b 2) (m 5)) &m))
     (fault map-makes $before (outcome $answers) (store &m))))

!(bind! &s (new-space set))
!(collapse (add-atom &s (a 1)))
!(collapse (add-atom &s (b 2)))
!(let $before (store &s)
   (let $answers (collapse (transform &s (take (a 1)) (, (c 3) (b 2) (d 4)) &s))
     (fault set-makes $before (outcome $answers) (store &s))))

!(bind! &e (new-space set))
!(collapse (add-atom &e (n a)))
!(collapse (add-atom &e (n h)))
!(collapse (add-atom &e (n c)))
!(collapse (add-atom &e (n y)))
!(let $before (store &e)
   (let $answers (collapse (transform &e (, (take (part:match h)) (take (part:match a)) (take (part:match c))) (, y x a)))
     (fault set-edits $before (outcome $answers) (store &e))))

!(bind! &r (new-space map replace))
!(collapse (add-atom &r (k 1)))
!(collapse (add-atom &r (j 2)))
!(collapse (add-atom &r (m 3)))
!(let $before (store &r)
   (let $answers (collapse (transform &r (, (take (part:match (k 1))) (take (part:match (m 3)))) (, (j 9) (m 4))))
     (fault map-edits $before (outcome $answers) (store &r))))
