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
; setup's writes are caught, so that one refused changes only the setup.
!(import! &self (library lib_transform))
!(import! &self part)
(= (store $s) (collapse (get-atoms $s)))
(= (outcome $answer)
   (case $answer (((Error $t $why) (refused $why)) ($r committed))))

!(bind! &m (new-space map replace))
!(catch (add-atom &m (a 1)))
!(catch (add-atom &m (b 2)))
!(catch (add-atom &m (k 0)))
!(let $before (store &m)
   (let $answer (catch (collapse (transform &m (take (a 1)) (, (k 9) (b 2) (m 5)) &m)))
     (fault map-makes $before (outcome $answer) (store &m))))

!(bind! &s (new-space set))
!(catch (add-atom &s (a 1)))
!(catch (add-atom &s (b 2)))
!(let $before (store &s)
   (let $answer (catch (collapse (transform &s (take (a 1)) (, (c 3) (b 2) (d 4)) &s)))
     (fault set-makes $before (outcome $answer) (store &s))))

!(bind! &e (new-space set))
!(catch (add-atom &e (n a)))
!(catch (add-atom &e (n h)))
!(catch (add-atom &e (n c)))
!(catch (add-atom &e (n y)))
!(let $before (store &e)
   (let $answer (catch (collapse (transform &e (, (take (part:match h)) (take (part:match a)) (take (part:match c))) (, y x a))))
     (fault set-edits $before (outcome $answer) (store &e))))

!(bind! &r (new-space map replace))
!(catch (add-atom &r (k 1)))
!(catch (add-atom &r (j 2)))
!(catch (add-atom &r (m 3)))
!(let $before (store &r)
   (let $answer (catch (collapse (transform &r (, (take (part:match (k 1))) (take (part:match (m 3)))) (, (j 9) (m 4)))))
     (fault map-edits $before (outcome $answer) (store &r))))

; A refused take must also keep the open fact that matches the ground one.
(= (row-values $s) (sort-atom (collapse (match $s $r (if (=alpha $r (s $x)) open $r)))))
!(bind! &rows (new-space))
!(catch (add-atom &rows (s b)))
!(catch (add-atom &rows (s $x)))
!(let $before (row-values &rows)
   (let $answer (catch (collapse (transform &rows (once (, (take (s $v)) (let True (== $v b)))) won &rows)))
     (fault open-take $before (outcome $answer) (row-values &rows))))
