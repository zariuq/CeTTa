; STAMP 1279_203. The named goal stays separated, but both terms of
; the second observation have value 9 in the eleven-element image.
!(import! &self relay_model_reading)
!(bind! &sig (quote (Signature ((a 0) (m 2)) ())))
!(bind! &t (quote (m (m a (m a a)) a)))
!(bind! &u (quote (m (m a a) (m a a))))
!(bind! &roots (quote (((Pos (eq $x (m $y (m (m (m $x $x) $y) $y)))))
                       ((Neg (eq a (m (m a (m a a)) a)))))))
!(bind! &laws (quote (
  ((Pos (eq (m (m (m (m $x $x) (m $y $y)) (m $y $y)) (m $x (m (m (m $x $x) (m $y $y)) (m $y $y)))) $y)))
  ((Pos (eq (m $y (m (m (m $x $x) $y) $y)) $x)))
  ((Pos (eq (m (m (m (m (m $x $x) (m $x $x)) (m $x $x)) (m $x $x)) (m $x $x)) $x))))))
!(bind! &op (map-atom (range-atom 0 121) $i (% (+ (floor-math (/ $i 11)) (* 7 (% $i 11))) 11)))
!(bind! &table (Model 11 ((a (1)) (m &op)) ()))
!(bind! &goal (reading:ask stamp &sig &roots &laws (In &table) (Pos (eq a &t))))
!(bind! &probe (reading:ask stamp &sig &roots &laws (In &table) (Pos (eq &u &t))))
!(reading:replay &goal (reading:start &goal 0 0) 0)
!(reading:replay &probe (reading:start &probe 0 0) 0)
!(reading:replay &probe (reading:start &goal 0 0) 0)
