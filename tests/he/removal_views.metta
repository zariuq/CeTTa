; Transactional read-view payload removals via rhometta:eval follow the same
; HE variable-identity and profile rules as direct remove-atom:
; strict HE profiles (he, he-compat, he-dtt) require matching variable names
; and call-frame identity even on a sole variant; extended accepts a sole
; alpha-equivalent variant, and neither removes when two or more variants exist
; without an exact name-and-frame match.
!(import! &self rhometta)
(= (count-of $space) (let $all (collapse (get-atoms $space)) (size-atom $all)))
(: payload-answer (-> Atom %Undefined%))
(= (payload-answer $query)
   (let ($v)
     (rhometta:values
       (rhometta:run (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval $query))
                              (rho:recv (rho:quote rho:nil) $answer (rho:drop $answer)))))
     $v))

; 1. Overlay base: sole variant with differently-named variables.
!(bind! &t1 (new-space))
!(add-atom &t1 (twin $a $a))
!(payload-answer (let $u (remove-atom &t1 (twin $c $c)) (count-of &t1)))
!(count-of &t1)

; 2. Overlay base: two alpha-equivalent variants, exact-named removal leaves
;    the other variant intact; a second removal of the removed name sees only
;    the remaining sole variant.
!(bind! &t2 (new-space))
!(add-atom &t2 (twin $a $a))
!(add-atom &t2 (twin $b $b))
!(payload-answer
   (let* (($u1 (remove-atom &t2 (twin $b $b)))
          ($n1 (count-of &t2))
          ($m1 (collapse (match &t2 (twin $one $one) left)))
          ($u2 (remove-atom &t2 (twin $b $b)))
          ($n2 (count-of &t2))
          ($u3 (remove-atom &t2 (twin $a $a)))
          ($n3 (count-of &t2)))
     ($n1 $m1 $n2 $n3)))
!(count-of &t2)

; 3. Overlay base: two alpha-equivalent variants, differently-named removal
;    (negative control: neither strict nor extended removes).
!(bind! &t3 (new-space))
!(add-atom &t3 (twin $a $a))
!(add-atom &t3 (twin $b $b))
!(payload-answer (let $u (remove-atom &t3 (twin $c $c)) (count-of &t3)))

; 4. Overlay base: two identical variants, exact-named removal removes one copy
;    at a time.
!(bind! &t4 (new-space))
!(add-atom &t4 (twin $a $a))
!(add-atom &t4 (twin $a $a))
!(payload-answer
   (let* (($u1 (remove-atom &t4 (twin $a $a)))
          ($n1 (count-of &t4))
          ($u2 (remove-atom &t4 (twin $a $a)))
          ($n2 (count-of &t4)))
     ($n1 $n2)))

; 5. Overlay base + overlay local mixed inside the same payload.
!(bind! &t5 (new-space))
!(add-atom &t5 (twin $a $a))
!(payload-answer
   (let* (($u0 (add-atom &t5 (twin $b $b)))
          ($u1 (remove-atom &t5 (twin $c $c)))
          ($n1 (count-of &t5))
          ($u2 (remove-atom &t5 (twin $a $a)))
          ($n2 (count-of &t5))
          ($u3 (remove-atom &t5 (twin $a $a)))
          ($n3 (count-of &t5))
          ($u4 (remove-atom &t5 (twin $b $b)))
          ($n4 (count-of &t5)))
     ($n1 $n2 $n3 $n4)))
!(count-of &t5)

; 6. Private-frame same-call and cross-call controls across overlay and
;    payload-local spaces.
(= (put-private $sp) (add-atom $sp (row $x $y)))
(= (rm-private $sp) (remove-atom $sp (row $x $y)))
(= (same-frame-self $sp)
   (let* (($u1 (add-atom $sp (row $x $y)))
          ($u2 (remove-atom $sp (row $x $y))))
     (count-of $sp)))
(= (same-frame-renamed $sp)
   (let* (($u1 (add-atom $sp (row $x $y)))
          ($u2 (remove-atom $sp (row $c $d))))
     (count-of $sp)))
(= (same-frame-two $sp)
   (let* (($u1 (add-atom $sp (row $x $y)))
          ($u2 (add-atom $sp (row $a $b)))
          ($u3 (remove-atom $sp (row $c $d)))
          ($n1 (count-of $sp))
          ($u4 (remove-atom $sp (row $x $y)))
          ($n2 (count-of $sp))
          ($u5 (remove-atom $sp (row $x $y)))
          ($n3 (count-of $sp))
          ($u6 (remove-atom $sp (row $a $b)))
          ($n4 (count-of $sp)))
     ($n1 $n2 $n3 $n4)))
(= (same-frame-dup $sp)
   (let* (($u1 (add-atom $sp (row $x $y)))
          ($u2 (add-atom $sp (row $x $y)))
          ($u3 (remove-atom $sp (row $x $y)))
          ($n1 (count-of $sp))
          ($u4 (remove-atom $sp (row $x $y)))
          ($n2 (count-of $sp)))
     ($n1 $n2)))

!(bind! &p_ov1 (new-space))
!(put-private &p_ov1)
!(payload-answer (let $u (remove-atom &p_ov1 (row $x $y)) (count-of &p_ov1)))
!(payload-answer (let $u (rm-private &p_ov1) (count-of &p_ov1)))

!(bind! &p_ov2 (new-space))
!(put-private &p_ov2)
!(put-private &p_ov2)
!(payload-answer
   (let* (($u1 (rm-private &p_ov2))
          ($n1 (count-of &p_ov2))
          ($u2 (remove-atom &p_ov2 (row $x $y)))
          ($n2 (count-of &p_ov2)))
     ($n1 $n2)))

!(bind! &p_ov_same (new-space))
!(payload-answer (same-frame-self &p_ov_same))
!(payload-answer (same-frame-renamed &p_ov_same))
!(payload-answer (same-frame-two &p_ov_same))
!(payload-answer (same-frame-dup &p_ov_same))
!(count-of &p_ov_same)

; 7. Payload-local new-space (non-overlay read-view removal path).
!(payload-answer
   (let* (($sp (new-space))
          ($u1 (add-atom $sp (twin $a $a)))
          ($u2 (remove-atom $sp (twin $c $c))))
     (count-of $sp)))
!(payload-answer (let $sp (new-space) (same-frame-self $sp)))
!(payload-answer (let $sp (new-space) (same-frame-renamed $sp)))
!(payload-answer (let $sp (new-space) (same-frame-two $sp)))
!(payload-answer (let $sp (new-space) (same-frame-dup $sp)))
!(payload-answer
   (let* (($sp (new-space))
          ($u1 (put-private $sp))
          ($u2 (rm-private $sp)))
     (count-of $sp)))
!(payload-answer
   (let* (($sp (new-space))
          ($u1 (put-private $sp))
          ($u2 (remove-atom $sp (row $x $y))))
     (count-of $sp)))
!(payload-answer
   (let* (($sp (new-space))
          ($u1 (put-private $sp))
          ($u2 (put-private $sp))
          ($u3 (rm-private $sp))
          ($n1 (count-of $sp))
          ($u4 (remove-atom $sp (row $x $y)))
          ($n2 (count-of $sp)))
     ($n1 $n2)))

; 8. Warmed ground equation removed inside a private rhometta:eval payload:
;    observe both the removed-equation match and the unevaluated call directly
;    via raw rhometta:run (without passing the unevaluated expression back
;    through outer let re-evaluation), and verify the outer definition stays
;    intact.
(= (warm-ground 5) 15)
!(warm-ground 5)
!(rhometta:run
   (rho:par
     (rho:send (rho:quote rho:nil)
       (rhometta:eval
         (let* (($u (remove-atom &self (= (warm-ground 5) 15)))
                ($m (collapse (match &self (= (warm-ground 5) $v) $v)))
                ($r (warm-ground 5)))
           ($m (show (get-metatype $r) (== $r 15)) $r))))
     (rho:recv (rho:quote rho:nil) $answer (rho:drop $answer))))
!(warm-ground 5)
