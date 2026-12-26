; An intention says what to do about each thing one may see. It runs by
; itself. What it has no answer for comes back to whoever had it.
!(import! &self reach)

; (LAND PLACE DIRECTION) is the next place. No line, no way.
(= (garden (1 1) up) (1 2))
(= (garden (1 2) up) (1 3))
(= (garden (1 3) right) (2 3))
(= (garden (2 3) up) (2 4))
; The same garden so far, but the path goes on.
(= (park (1 1) up) (1 2))
(= (park (1 2) up) (1 3))
(= (park (1 3) up) (1 4))
; And one without a way out.
(= (yard (1 1) up) (1 2))
(= (yard (1 2) up) (1 3))
(= (sign garden (2 4)) Exit)
(= (sign park (1 4)) Exit)

; Up while the path is open, right at a wall.
(= (climb Clear) (Go up))
(= (climb Wall) (Go right))

; One step: do what the intention says, and look.
(= (step $plan $land (At $here $seen))
   (case ($plan $seen)
     (((Go $way)
       (case ($land $here $way)
         ((($land $here $way) (At $here Wall))
          ($there (case (sign $land $there)
            (((sign $land $there) (At $there Clear))
             ($thing (At $there $thing))))))))
      ($question (Back $here $question)))))

; Carry it out until a question comes back.
(= (carry-out $plan $land $now)
   (case (step $plan $land $now)
     (((At $there $seen) (carry-out $plan $land (At $there $seen)))
      ($back $back))))
!(carry-out climb garden (At (1 1) Clear))
!(carry-out climb park (At (1 1) Clear))

; Look ahead: the same steps, read as a map that is explored.
(= (ahead $plan $land $now)
   (case $now
     (((Back $here $question) (back))
      (back ())
      ($state (let $next (step $plan $land $state) ($next))))))
(= (forecast $plan $land $now)
   (reach:explore (Asked (fn s (ahead $plan $land s))) $now back 100))
(= (returns? $plan $land $now)
   (reach:check (Asked (fn s (ahead $plan $land s))) $now back (forecast $plan $land $now)))
!(forecast climb garden (At (1 1) Clear))
!(returns? climb garden (At (1 1) Clear))
; In the yard it would walk into the same wall for ever.
!(forecast climb yard (At (1 1) Clear))
!(returns? climb yard (At (1 1) Clear))

; Somebody puts a key on the way. Nothing was said about keys, so the
; question comes back, with the place.
!(add-atom &self (= (sign garden (1 3)) Key))
!(carry-out climb garden (At (1 1) Clear))
; One more line, and it goes on from there.
!(add-atom &self (= (climb Key) (Go right)))
!(carry-out climb garden (At (1 3) Key))
