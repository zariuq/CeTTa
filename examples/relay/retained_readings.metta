; Finish yesterday's north readings and let the next question see
; today's south reading. A new north reading would change our past.
(reading north warm)
(reading north warm)
(reading south cold)
!(bind! &job (search (amb
   (match &self (reading north $x) (seen north $x))
   (match &self (reading south $x) (seen south $x)))))
!(work:schedule &job dfs)
!(take &job 1)
!(bind! &frontier (work:view &job))
!(bind! &ticket (let (InFlight $id $next) (car-atom (work:choices &job)) $id))
!(add-atom &self (reading south wet))
!(take &job 1)
!(work:revalidate &job)
!(== &frontier (work:view &job))
!(work:select &job &ticket)
!(take &job 6)

; A negative answer is also a read. Revision requires reconsidering it.
!(bind! &later (search (amb
   (count (reify (match &self (reading west $x) $x)))
   next)))
!(work:schedule &later dfs)
!(take &later 1)
!(add-atom &self (reading west dry))
!(work:revalidate &later)
!(take &later 1)
!(work:cancel &later)

; Beside a library too. Neither the weather nor a road out of a town that
; we have not reached changes what we have seen, so we walk on to the sea.
!(import! &self relay)
(road here mill)
(road here lake)
(road mill town)
(= (reach $x) (amb $x (let $y (match &self (road $x $y) $y) (reach $y))))
!(bind! &walk (search (reach here)))
!(work:schedule &walk dfs)
!(take &walk 3)
!(add-atom &self (saw (rain (at noon)) lake))
!(add-atom &self (road town sea))
!(work:revalidate &walk)
!(take &walk 9)
