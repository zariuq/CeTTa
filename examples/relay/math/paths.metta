; A relation on {0,1} is the four entries of its adjacency matrix.
; Run with --relay-text laws langdef/relay/math/Algebra.module
!(import! &self algebra)
!(bind! &module (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &rig (algebra:instance-theory &module "StdRig"))

(= (either $x $y) (- (+ $x $y) (* $x $y)))
(= (union (R $a $b $c $d) (R $e $f $g $h))
   (R (either $a $e) (either $b $f) (either $c $g) (either $d $h)))
(= (path $a $b $c $d) (either (* $a $c) (* $b $d)))
(= (then (R $a $b $c $d) (R $e $f $g $h))
   (R (path $a $b $e $g) (path $a $b $f $h)
      (path $c $d $e $g) (path $c $d $f $h)))

!(bind! &edges (map-atom (range-atom 0 16) $i
   (R (// $i 8) (% (// $i 4) 2) (% (// $i 2) 2) (% $i 2))))
!(bind! &model (Carrier "Relations" &self
   (quote (("Zero" (R 0 0 0 0)) ("One" (R 1 0 0 1))
           ("Plus" union) ("Mult" then)))))

; There and back begins at 0. Back and there begins at 1.
!(let* (((CheckedFiniteModel $theory $table $stats)
          (algebra:check-finite-model &rig &model &edges))
        ($there (R 0 1 0 0)) ($back (R 0 0 1 0))
        ($a (algebra:apply $table "Mult" ($there $back)))
        ($b (algebra:apply $table "Mult" ($back $there))))
   (Paths $stats $a $b (algebra:apply $table "Plus" ($a $b))))
