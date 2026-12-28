; Unified MAM lexical place controls in HE:
; frame-index BindingsIterator structural bindings, unassessed Atom-returning
; producer, free-variable preservation, nested let/case/if, non-shadowing,
; and dynamic let*/case syntax materialization.

(= (g-place-1) (let* ((($h $t) (decons-atom (2 7))) ($raw $h)) $raw))
!(g-place-1)
(: f-place-2 (-> Atom Bool))
(= (f-place-2 $v) (=alpha $v ()))
(= (g-place-2) (let (cs $raw) (cs ()) (f-place-2 $raw)))
!(g-place-2)
!(let $a 1 (pair $a $free))
(: raw-place (-> Atom))
(= (raw-place) (+ 1 2))
!(let $x (raw-place) (pair $x))
!(let $x 1 (let $y (+ $x 1) (case (+ $y 1) ((no bad) ($z (+ $x (+ $y $z)))))))
!(collapse (let $x 1 (let $x 2 $x)))
!(let $x 1 (let $x 1 $x))
!(let $branches ((1 ok) ($u bad)) (case 1 $branches))
!(let $b (($x 1) ($y (+ $x 2))) (let* $b $y))
!(let $c True (if $c 42 99))
(: MpNil (MpList $t))
(: MpCons (-> $t (MpList $t) (MpList $t)))
!(collapse (let $x 1 (if (MpCons $x MpNil) (+ $x 1) b)))
(: mp-beside (-> $a $b (MpBeside $a $b)))
(: mp-want-ns (-> (MpBeside (MpList Number) (MpList String)) Number))
(= (mp-want-ns $p) 1)
!(let $c (MpCons 1 MpNil) (collapse (mp-want-ns (mp-beside $c $c))))
