; Mermin's family: two unrecorded histories reproduce a table that no global assignment explains.
; Three parties measure X or Y; outcomes are plus and minus. The contexts are XXX, XYY, YXY, YYX.

(= (gadd (G $a $b) (G $c $d)) (G (+ $a $c) (+ $b $d)))
(= (gmul (G $a $b) (G $c $d)) (G (- (* $a $c) (* $b $d)) (+ (* $a $d) (* $b $c))))
(= (born (G $a $b)) (+ (* $a $a) (* $b $b)))

; The history |111> gives an outcome <o|1>: X has |0> +- |1>, giving +-1; Y has |0> +- i|1>,
; giving -+i. The history |000> gives every outcome the amplitude 1.
(= (factor X plus) (G 1 0))
(= (factor X minus) (G -1 0))
(= (factor Y plus) (G 0 -1))
(= (factor Y minus) (G 0 1))
(= (second-history (ctx $s1 $s2 $s3) (out $o1 $o2 $o3))
   (gmul (gmul (factor $s1 $o1) (factor $s2 $o2)) (factor $s3 $o3)))

; Coherent: the two histories add. Recorded: their Born weights add.
(= (coherent-weight $c $o) (born (gadd (G 1 0) (second-history $c $o))))
(= (recorded-weight $c $o) (+ (born (G 1 0)) (born (second-history $c $o))))

(= (sign) (superpose (plus minus)))
(= (context) (superpose ((ctx X X X) (ctx X Y Y) (ctx Y X Y) (ctx Y Y X))))
(= (outcome) (let* (($a (sign)) ($b (sign)) ($c (sign))) (out $a $b $c)))

; Coherent weights: 4 on the allowed outcomes of each context, 0 on the forbidden ones.
!(coherent-weight (ctx X X X) (out plus plus plus))
!(coherent-weight (ctx X X X) (out plus plus minus))
!(coherent-weight (ctx X Y Y) (out plus plus plus))
!(coherent-weight (ctx X Y Y) (out plus plus minus))
; Every context has total weight 16 and exactly four allowed outcomes.
(= (total $c) (let $weights (collapse (coherent-weight $c (outcome)))
  (foldl-atom $weights 0 $acc $w (+ $acc $w))))
!(collapse (let $c (context) (context-total $c (total $c))))
!(collapse (let $c (context) (allowed-count $c
   (size-atom (collapse (let $o (outcome) (if (> (coherent-weight $c $o) 0) $o (empty))))))))

; Recorded, every outcome has weight 2: the uniform table.
!(size-atom (collapse (let* (($c (context)) ($o (outcome)))
   (if (== (recorded-weight $c $o) 2) ok (empty)))))

; A global assignment gives each party an outcome for X and for Y.
(= (pick (party $x $y) X) $x)
(= (pick (party $x $y) Y) $y)
(= (restrict (ctx $s1 $s2 $s3) (global $p1 $p2 $p3))
   (out (pick $p1 $s1) (pick $p2 $s2) (pick $p3 $s3)))
(= (global-assignment)
   (let* (($x1 (sign)) ($y1 (sign)) ($x2 (sign)) ($y2 (sign)) ($x3 (sign)) ($y3 (sign)))
     (global (party $x1 $y1) (party $x2 $y2) (party $x3 $y3))))
(= (consistent $g $weight)
   (and (and (> ($weight (ctx X X X) (restrict (ctx X X X) $g)) 0)
             (> ($weight (ctx X Y Y) (restrict (ctx X Y Y) $g)) 0))
        (and (> ($weight (ctx Y X Y) (restrict (ctx Y X Y) $g)) 0)
             (> ($weight (ctx Y Y X) (restrict (ctx Y Y X) $g)) 0))))

; Of the 64 global assignments, none is consistent with the coherent table: no global section.
!(size-atom (collapse (global-assignment)))
!(size-atom (collapse (let $g (global-assignment) (if (consistent $g coherent-weight) $g (empty)))))
; Recorded, all 64 are consistent with the uniform table, and the uniform distribution on them
; is a global section.
!(size-atom (collapse (let $g (global-assignment) (if (consistent $g recorded-weight) $g (empty)))))
