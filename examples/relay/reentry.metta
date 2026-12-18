!(import! &self relay_history)
!(bind! &cell (world:recorded (quote ((Cross lit dark) (Cross dark lit) (Face lit)))))
!(bind! &negate (world:grant &cell
   (quote (Rule (, (take (Face $x)) (read (Cross $x $y))) (Face $y)))))
(= (turn) (commit &negate (propose &negate)))
!(history:past (world:history &cell) 1)
!(turn)
!(history:past (world:history &cell) 4)
!(turn)
!(world:facts &cell)
!(world:history &cell)
!(history:past (world:history &cell) 6)
; A silent observation makes no new event. By contrast, a productive
; confirmation of the same visible face has a strictly larger past.
!(world:facts &cell)
!(bind! &confirm (world:grant &cell (quote (Rule (take (Face $v)) (Face $v)))))
!(commit &confirm (propose &confirm))
!(history:past (world:history &cell) 9)
!(history:past (quote (History (Event 1 (1) circle))) 1)
